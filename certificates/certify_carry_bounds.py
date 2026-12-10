#!/usr/bin/env python3
"""Exact rational carry-operator bounds and finite CRT checks.

Python standard library only. All asserted inequalities use Fraction.
The fixed weights are data, and every row bound is verified from those
weights; no eigenvalue calculation or numerical optimizer is used here.
The CRT checks support the additive-shift extensions in the paper.
The additional carry-operator bounds are supplementary calculations;
the paper does not claim their sharp block-rate consequences.
"""
from fractions import Fraction as F
from math import factorial,isqrt
import json,pathlib
D=10**18

def down(x):return F(x.numerator*D//x.denominator,D)
def up(x):return F(-(-x.numerator*D//x.denominator),D)
def exp_interval(x):
 # e^-x, 0<=x<=1
 assert 0<=x<=1
 s=sum(((-x)**k/F(factorial(k)) for k in range(46)),F())
 return down(s),up(s+x**46/F(factorial(46)))
def epos_upper(x):
 s=sum((x**k/F(factorial(k)) for k in range(30)),F())
 return up(s+x**30/F(factorial(30))/(1-x/31))
def primes(N):
 sieve=bytearray(b'\1')*(N+1);sieve[:2]=b'\0\0'
 for p in range(2,isqrt(N)+1):
  if sieve[p]:sieve[p*p:N+1:p]=b'\0'*((N-p*p)//p+1)
 return [p for p in range(2,N+1) if sieve[p]]
def odd(v):return v//(v&-v)
ps=primes(20000)
tail=up(sum((F(1,p*p) for p in ps if p>600),F())+F(1,20000))
mu=F(1);m2=F(1);marks={1:F(1)}
for p in ps:
 if p>600:break
 x=F(1,p)
 l1=1/(1-x)**2-sum(((v+1-odd(v+1))*x**v for v in range(64)),F())
 l2=(1+x)/(1-x)**3-sum((((v+1)**2-odd(v+1)**2)*x**v for v in range(64)),F())
 mu=up(mu*up((1-x)*l1));m2=up(m2*up((1-x)*l2))
 local={}
 for v in range(100):
  u=odd(v+1)
  if u<=120:local[u]=local.get(u,F())+down((1-x)*x**v)
 out={}
 for u,a in marks.items():
  for v,b in local.items():
   if u*v<=120:out[u*v]=out.get(u*v,F())+a*b
 marks={u:down(a) for u,a in out.items() if a>=F(1,D)}
mu=up(mu*epos_upper(2*tail/(1-F(1,601))))
m2=up(m2*epos_upper(8*tail/(1-F(1,601))**2))
marks={u:down(a*(1-tail)) for u,a in marks.items()}
lam=sum(marks.values());m1m=sum(u*a for u,a in marks.items());m2mark=sum(u*u*a for u,a in marks.items());m2m=m1m*m1m+m2mark
lr=1-lam;r1=mu-m1m;r2=r1*r1+(m2-m2mark)
lo0,hi0=exp_interval(lam);lo=[lo0];hi=[hi0]
for k in range(1,140):
 lo.append(down(sum((u*a*lo[k-u] for u,a in marks.items() if u<=k),F())/k))
 hi.append(up(sum((u*a*hi[k-u] for u,a in marks.items() if u<=k),F())/k))
pt=1-sum(lo);mt1=m1m-sum(k*a for k,a in enumerate(lo));mt2=m2m-sum(k*k*a for k,a in enumerate(lo))

alpha=F(1,90);Bp=F(27,20);theta=F(99,200)
extra=[]
for c in range(30):
 tailb=Bp*pt+alpha/4*(mt2+2*c*mt1+c*c*pt)
 remb=Bp*lr+alpha/4*(m2m*lr+2*m1m*r1+r2+2*c*(m1m*lr+r1)+c*c*lr)
 extra.append(tailb+remb)

weights = [F(n,1000) for n in [6000, 1000, 1259, 1096, 1457, 1068, 1364, 1195, 1595, 1046, 1350, 1183, 1573, 1151, 1466, 1268, 1701, 1041, 1337, 1184, 1571, 1159, 1477, 1295, 1725, 1130, 1455, 1271, 1687, 1227]]
assert all(1 <= x <= 2 for x in weights[1:])
assert all(weights[c] <= Bp + alpha*c*c for c in range(1,30))
assert all(weights[c] <= alpha*c*c for c in range(15,30))
def weight(m):
 return weights[m] if m<30 else alpha*m*m
# The following coarse rational bounds are the ones printed in the paper.
assert mu <= F(2077,1000) and m2 <= F(12302,1000)
assert lr <= F(293,10**6) and r1 <= F(5,1000) and r2 <= F(64,100)
assert pt <= F(22,10**9) and mt1 <= F(332,10**8) and mt2 <= F(509,10**6)
mu0=F(2077,1000);v0=F(16616,1000)
lr0=F(293,10**6);r10=F(5,1000);r20=F(64,100)
p0=F(22,10**9);t1=F(332,10**8);t2=F(509,10**6)
rows=[]
for c in range(30):
 tailb=Bp*p0+alpha/4*(t2+2*c*t1+c*c*p0)
 remb=Bp*lr0+alpha/4*(v0*lr0+2*mu0*r10+r20+2*c*(mu0*lr0+r10)+c*c*lr0)
 row=(tailb+remb+sum((pk*weight((k+c)//2) for k,pk in enumerate(hi) if (k+c)%2==0),F()))/weights[c]
 rows.append(row)
 assert row<=F(491,1000),(c,row)
large=F(1,4)+mu0/60+v0/3600
assert large < F(3,10) < theta

def series_upper(x,residue=0,modulus=1,last=18):
 total=sum((x**k/F(factorial(k)) for k in range(last+1) if k%modulus==residue),F())
 tail=x**(last+1)/F(factorial(last+1))/(1-x/F(last+2))
 return total+tail
v=F(13,10)
f3=max(v**(-2*c)*series_upper(v,(-c)%3,3) for c in range(1,4))
f2=max(series_upper(F(26,25),1,2)/v,series_upper(F(26,25),0,2)/v**2)
assert f3 <= F(11,20)
assert f2 <= F(24,25)
assert exp_interval(F(4,5))[1] < F(9,20)
v=F(6,5);ee=exp_interval(F(1))[1]
cosh=series_upper(v,0,2);sinh=series_upper(v,1,2)
qrows=[ee*(1+(cosh-1)/4),ee*sinh/v,ee*cosh/v**2,ee*sinh/v**3]
assert all(x<=F(463,1000) for x in qrows)
# CRT counterexample in the third sharpness remark.
qs=[2,3,5,7];cs=[11025,34300,15876,27000]
assert all(a%(q*q)==int(i==j) for i,a in enumerate(cs) for j,q in enumerate(qs))
assert F(457,1225)>F(60,163)

def decimal_up(x,digits=9):
 scale=10**digits;n=-(-x.numerator*scale//x.denominator)
 return str(n//scale)+'.'+str(n%scale).zfill(digits)
if __name__=='__main__':
 print(json.dumps({
  'E2_row_upper':decimal_up(max(rows)),
  'E2_large_row_upper':decimal_up(large),
  'Q2_row_upper':decimal_up(max(qrows)),
  'Poisson_B3_factor_upper':decimal_up(f3),
  'Poisson_B2_factor_upper':decimal_up(f2),
  'all_exact_assertions_passed':True,
  'weights_numerators_over_1000': [6000, 1000, 1259, 1096, 1457, 1068, 1364, 1195, 1595, 1046, 1350, 1183, 1573, 1151, 1466, 1268, 1701, 1041, 1337, 1184, 1571, 1159, 1477, 1295, 1725, 1130, 1455, 1271, 1687, 1227]
 },indent=2))
