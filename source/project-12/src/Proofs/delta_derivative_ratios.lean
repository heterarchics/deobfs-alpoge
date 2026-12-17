import Proofs.valuation_frame_bounds

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.delta_derivative_ratios
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

section defs
variable (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
def pair_sup (i : Fin 4) : F := δ (a i) / a i
def frobenius_lift_quotient_rule (i : Fin 4) : F := D (a i) / a i
def common_energy_set_of_element (i j k l : Fin 4) : F :=
  (pair_sup δ a i - pair_sup δ a j) * (frobenius_lift_quotient_rule D a k - frobenius_lift_quotient_rule D a l) - (pair_sup δ a k - pair_sup δ a l) * (frobenius_lift_quotient_rule D a i - frobenius_lift_quotient_rule D a j)
def scaled_cross_difference (i : Fin 4) : F := a 0 * a 1 * a 2 * a 3 *
  (4 * ![common_energy_set_of_element D δ a 2 3 1 3, common_energy_set_of_element D δ a 2 3 0 3, common_energy_set_of_element D δ a 0 1 1 3, common_energy_set_of_element D δ a 0 2 1 2] i)
def specific_cross_term : F := 4 * (a 0 ^ 8 * pair_sup δ a 0 + a 3 ^ 8 * pair_sup δ a 3 - a 1 ^ 8 * pair_sup δ a 1 - a 2 ^ 8 * pair_sup δ a 2)
end defs

end bounded_height_framework.valuation_derivation_core.delta_derivative_ratios
