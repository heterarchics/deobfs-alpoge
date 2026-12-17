import Mathlib
import Proofs.differential_field_tower
import Proofs.valuation_reduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial E291425
noncomputable section

theorem prime_not_divides_product {a b p : ℕ} (h : ¬ p ∣ a * b) : ¬ p ∣ a ∧ ¬ p ∣ b :=
  ⟨fun hd => h (dvd_mul_of_dvd_left hd b), fun hd => h (dvd_mul_of_dvd_right hd a)⟩

end
end reduction_valuation_roth
