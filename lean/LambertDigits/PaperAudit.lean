import LambertDigits.Paper

/-! # Public statement types and transitive axiom audit

The commands print all 67 public statement types and their transitive axioms.
The final nested pair refers to every entry, so its axiom report audits the
whole public interface as one declaration.
-/

set_option pp.fullNames true

#check @LambertDigits.Paper.mainBinary
#print axioms LambertDigits.Paper.mainBinary

#check @LambertDigits.Paper.mainMissing
#print axioms LambertDigits.Paper.mainMissing

#check @LambertDigits.Paper.mainMultiplicative
#print axioms LambertDigits.Paper.mainMultiplicative

#check @LambertDigits.Paper.mainPisot
#print axioms LambertDigits.Paper.mainPisot

#check @LambertDigits.Paper.mainProfile
#print axioms LambertDigits.Paper.mainProfile

#check @LambertDigits.Paper.arithInterface
#print axioms LambertDigits.Paper.arithInterface

#check @LambertDigits.Paper.resCollisionUpper
#print axioms LambertDigits.Paper.resCollisionUpper

#check @LambertDigits.Paper.resDigits
#print axioms LambertDigits.Paper.resDigits

#check @LambertDigits.Paper.resFullSupport
#print axioms LambertDigits.Paper.resFullSupport

#check @LambertDigits.Paper.binhit
#print axioms LambertDigits.Paper.binhit

#check @LambertDigits.Paper.bindigits
#print axioms LambertDigits.Paper.bindigits

#check @LambertDigits.Paper.resNaturalConditional
#print axioms LambertDigits.Paper.resNaturalConditional

#check @LambertDigits.Paper.resGeneral
#print axioms LambertDigits.Paper.resGeneral

#check @LambertDigits.Paper.resGeneralNaturalConditional
#print axioms LambertDigits.Paper.resGeneralNaturalConditional

#check @LambertDigits.Paper.resPhaseDiagram
#print axioms LambertDigits.Paper.resPhaseDiagram

#check @LambertDigits.Paper.resOmegaPowers
#print axioms LambertDigits.Paper.resOmegaPowers

#check @LambertDigits.Paper.resPlusLambert
#print axioms LambertDigits.Paper.resPlusLambert

#check @LambertDigits.Paper.pisotLambertComplete
#print axioms LambertDigits.Paper.pisotLambertComplete

#check @LambertDigits.Paper.baileyCrandall
#print axioms LambertDigits.Paper.baileyCrandall

#check @LambertDigits.Paper.resPartial
#print axioms LambertDigits.Paper.resPartial

#check @LambertDigits.Paper.additiveShift
#print axioms LambertDigits.Paper.additiveShift

#check @LambertDigits.Paper.additiveShiftPairs
#print axioms LambertDigits.Paper.additiveShiftPairs

#check @LambertDigits.Paper.additiveShiftExtensions
#print axioms LambertDigits.Paper.additiveShiftExtensions

#check @LambertDigits.Paper.epsAlmostAll
#print axioms LambertDigits.Paper.epsAlmostAll

#check @LambertDigits.Paper.singleGap
#print axioms LambertDigits.Paper.singleGap

#check @LambertDigits.Paper.integerIndependent
#print axioms LambertDigits.Paper.integerIndependent

#check @LambertDigits.Paper.zero
#print axioms LambertDigits.Paper.zero

#check @LambertDigits.Paper.dichotomy
#print axioms LambertDigits.Paper.dichotomy

#check @LambertDigits.Paper.multiplicativePisot
#print axioms LambertDigits.Paper.multiplicativePisot

#check @LambertDigits.Paper.pisotLambert
#print axioms LambertDigits.Paper.pisotLambert

#check @LambertDigits.Paper.addpisot
#print axioms LambertDigits.Paper.addpisot

#check @LambertDigits.Paper.thin
#print axioms LambertDigits.Paper.thin

#check @LambertDigits.Paper.addpisotTwist
#print axioms LambertDigits.Paper.addpisotTwist

#check @LambertDigits.Paper.integerProfile
#print axioms LambertDigits.Paper.integerProfile

#check @LambertDigits.Paper.sqrt
#print axioms LambertDigits.Paper.sqrt

#check @LambertDigits.Paper.EB
#print axioms LambertDigits.Paper.EB

#check @LambertDigits.Paper.qlogDichotomy
#print axioms LambertDigits.Paper.qlogDichotomy

#check @LambertDigits.Paper.binarySupport
#print axioms LambertDigits.Paper.binarySupport

#check @LambertDigits.Paper.badic
#print axioms LambertDigits.Paper.badic

#check @LambertDigits.Paper.cothin
#print axioms LambertDigits.Paper.cothin

#check @LambertDigits.Paper.galois
#print axioms LambertDigits.Paper.galois

#check @LambertDigits.Paper.gaussian
#print axioms LambertDigits.Paper.gaussian

#check @LambertDigits.Paper.quadraticReciprocals
#print axioms LambertDigits.Paper.quadraticReciprocals

#check @LambertDigits.Paper.golden
#print axioms LambertDigits.Paper.golden

#check @LambertDigits.Paper.primeIndex
#print axioms LambertDigits.Paper.primeIndex

#check @LambertDigits.Paper.galoisBinaryDegreeOne
#print axioms LambertDigits.Paper.galoisBinaryDegreeOne

#check @LambertDigits.Paper.galoisBinary
#print axioms LambertDigits.Paper.galoisBinary

#check @LambertDigits.Paper.galoisTernary
#print axioms LambertDigits.Paper.galoisTernary

#check @LambertDigits.Paper.galoisPureResonance
#print axioms LambertDigits.Paper.galoisPureResonance

#check @LambertDigits.Paper.fields
#print axioms LambertDigits.Paper.fields

#check @LambertDigits.Paper.fieldsSpectrum
#print axioms LambertDigits.Paper.fieldsSpectrum

#check @LambertDigits.Paper.fieldsSplitSign
#print axioms LambertDigits.Paper.fieldsSplitSign

#check @LambertDigits.Paper.fieldsDistance
#print axioms LambertDigits.Paper.fieldsDistance

#check @LambertDigits.Paper.fieldsBinary
#print axioms LambertDigits.Paper.fieldsBinary

#check @LambertDigits.Paper.divisorEffective
#print axioms LambertDigits.Paper.divisorEffective

#check @LambertDigits.Paper.rate
#print axioms LambertDigits.Paper.rate

#check @LambertDigits.Paper.rateLoglog
#print axioms LambertDigits.Paper.rateLoglog

#check @LambertDigits.Paper.pisotLargeDivisors
#print axioms LambertDigits.Paper.pisotLargeDivisors

#check @LambertDigits.Paper.pisotPrimeShifts
#print axioms LambertDigits.Paper.pisotPrimeShifts

#check @LambertDigits.Paper.rateToMoment
#print axioms LambertDigits.Paper.rateToMoment

#check @LambertDigits.Paper.ew
#print axioms LambertDigits.Paper.ew

#check @LambertDigits.Paper.shiftedOmega
#print axioms LambertDigits.Paper.shiftedOmega

#check @LambertDigits.Paper.ratePisot
#print axioms LambertDigits.Paper.ratePisot

#check @LambertDigits.Paper.itineraryDigits
#print axioms LambertDigits.Paper.itineraryDigits

#check @LambertDigits.Paper.parryMixing
#print axioms LambertDigits.Paper.parryMixing

#check @LambertDigits.Paper.latticeProfile
#print axioms LambertDigits.Paper.latticeProfile

#check @LambertDigits.Paper.latticeLambert
#print axioms LambertDigits.Paper.latticeLambert

noncomputable def LambertDigits.PaperAudit :=
  PProd.mk (@LambertDigits.Paper.mainBinary) (PProd.mk (@LambertDigits.Paper.mainMissing) (PProd.mk (@LambertDigits.Paper.mainMultiplicative) (PProd.mk (@LambertDigits.Paper.mainPisot) (PProd.mk (@LambertDigits.Paper.mainProfile) (PProd.mk (@LambertDigits.Paper.arithInterface) (PProd.mk (@LambertDigits.Paper.resCollisionUpper) (PProd.mk (@LambertDigits.Paper.resDigits) (PProd.mk (@LambertDigits.Paper.resFullSupport) (PProd.mk (@LambertDigits.Paper.binhit) (PProd.mk (@LambertDigits.Paper.bindigits) (PProd.mk (@LambertDigits.Paper.resNaturalConditional) (PProd.mk (@LambertDigits.Paper.resGeneral) (PProd.mk (@LambertDigits.Paper.resGeneralNaturalConditional) (PProd.mk (@LambertDigits.Paper.resPhaseDiagram) (PProd.mk (@LambertDigits.Paper.resOmegaPowers) (PProd.mk (@LambertDigits.Paper.resPlusLambert) (PProd.mk (@LambertDigits.Paper.pisotLambertComplete) (PProd.mk (@LambertDigits.Paper.baileyCrandall) (PProd.mk (@LambertDigits.Paper.resPartial) (PProd.mk (@LambertDigits.Paper.additiveShift) (PProd.mk (@LambertDigits.Paper.additiveShiftPairs) (PProd.mk (@LambertDigits.Paper.additiveShiftExtensions) (PProd.mk (@LambertDigits.Paper.epsAlmostAll) (PProd.mk (@LambertDigits.Paper.singleGap) (PProd.mk (@LambertDigits.Paper.integerIndependent) (PProd.mk (@LambertDigits.Paper.zero) (PProd.mk (@LambertDigits.Paper.dichotomy) (PProd.mk (@LambertDigits.Paper.multiplicativePisot) (PProd.mk (@LambertDigits.Paper.pisotLambert) (PProd.mk (@LambertDigits.Paper.addpisot) (PProd.mk (@LambertDigits.Paper.thin) (PProd.mk (@LambertDigits.Paper.addpisotTwist) (PProd.mk (@LambertDigits.Paper.integerProfile) (PProd.mk (@LambertDigits.Paper.sqrt) (PProd.mk (@LambertDigits.Paper.EB) (PProd.mk (@LambertDigits.Paper.qlogDichotomy) (PProd.mk (@LambertDigits.Paper.binarySupport) (PProd.mk (@LambertDigits.Paper.badic) (PProd.mk (@LambertDigits.Paper.cothin) (PProd.mk (@LambertDigits.Paper.galois) (PProd.mk (@LambertDigits.Paper.gaussian) (PProd.mk (@LambertDigits.Paper.quadraticReciprocals) (PProd.mk (@LambertDigits.Paper.golden) (PProd.mk (@LambertDigits.Paper.primeIndex) (PProd.mk (@LambertDigits.Paper.galoisBinaryDegreeOne) (PProd.mk (@LambertDigits.Paper.galoisBinary) (PProd.mk (@LambertDigits.Paper.galoisTernary) (PProd.mk (@LambertDigits.Paper.galoisPureResonance) (PProd.mk (@LambertDigits.Paper.fields) (PProd.mk (@LambertDigits.Paper.fieldsSpectrum) (PProd.mk (@LambertDigits.Paper.fieldsSplitSign) (PProd.mk (@LambertDigits.Paper.fieldsDistance) (PProd.mk (@LambertDigits.Paper.fieldsBinary) (PProd.mk (@LambertDigits.Paper.divisorEffective) (PProd.mk (@LambertDigits.Paper.rate) (PProd.mk (@LambertDigits.Paper.rateLoglog) (PProd.mk (@LambertDigits.Paper.pisotLargeDivisors) (PProd.mk (@LambertDigits.Paper.pisotPrimeShifts) (PProd.mk (@LambertDigits.Paper.rateToMoment) (PProd.mk (@LambertDigits.Paper.ew) (PProd.mk (@LambertDigits.Paper.shiftedOmega) (PProd.mk (@LambertDigits.Paper.ratePisot) (PProd.mk (@LambertDigits.Paper.itineraryDigits) (PProd.mk (@LambertDigits.Paper.parryMixing) (PProd.mk (@LambertDigits.Paper.latticeProfile) (PProd.mk (@LambertDigits.Paper.latticeLambert) (PProd.mk LambertDigits.Pisot.Rates.Effective.witnesses (PUnit.unit))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms LambertDigits.PaperAudit
