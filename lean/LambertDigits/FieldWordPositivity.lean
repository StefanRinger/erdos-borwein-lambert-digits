import LambertDigits.NumberFields.Words

/-! # Positive binary word laws for non-Galois number fields -/

namespace LambertDigits

/-- Paper  thm:fields-binary. The actual field series has the original
circle laws with full support, positive phase-conditioned and overall natural
word frequencies, and nonnormality in every positive power of base two.
-/
alias number_field_binary_positive_word_laws :=
  LambertDigits.NumberFields.Words.binary_field_positive_word_laws

end LambertDigits

#print axioms LambertDigits.number_field_binary_positive_word_laws
