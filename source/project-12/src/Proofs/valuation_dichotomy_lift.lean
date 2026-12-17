import Proofs.valuation_search_tree
import Proofs.valuation_tree_structure

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {F : Type} [Field F] (t : F) (A B C : F → F)
def cone_module_product_expansion (w : Valuation F Γ) : Prop := ∀ g, w (A g ^ 2) ≤ w g ∧ w (t * B g ^ 2) ≤ w g ∧ w (C g) ≤ w g
def lift (δ : F → F) (g : F) : F := A g ^ 2 * t * B g ^ 2 +
  ((δ g - 2 * A g * δ (A g) - 2 * t * B g * δ (B g) - B g ^ 2 * δ t) / 2 - C g - δ (C g)) ^ 2
end

def prime_two_valuation_decomposition : Prop := Over fun p _ F _ _ D => p = 2 → ∀ z c η Φ (H : valuation_family_structure D z c), minimal_polynomial_condition_valuation_derivation_framework z c η Φ → H.tendsto_cubic_bound η →
  valuation_algebraic_dependence_2 z c η → ∀ a, stabilized_up_to_n c a ∨ a = 0 → ∃ A B C : F → F,
    (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
    (∀ ρ, good_sequence_properties c a ρ → cone_module_product_expansion (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
    (stabilized_up_to_n c a → cone_module_product_expansion (z - algebraMap _ F a) A B C (H.u a)) ∧
    ∀ b g, stabilized_up_to_n c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1
def commutes_with_binary_op : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F) (t : F) (A B C : F → F), w 2 < 1 → approximation_sequence 2 w δ → Odd (valuation_int_part (w t)) →
  (∀ g, g = A g ^ 2 + t * B g ^ 2 + 2 * C g) → cone_module_product_expansion t A B C w → q_add_mul_structure w δ (lift t A B C δ)
def derivation_valuation_transfer_valuation_dichotomy_main : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : full_covering_structure l D), A.approximation_conditions_one_point_action_gl_transform → derivation_kernel_condition D → search_tree_exists D

def main_implication_chain_valuation_dichotomy_main : Prop := existence_of_tree → prime_two_valuation_decomposition → commutes_with_binary_op → derivation_valuation_transfer_valuation_dichotomy_main
def secondary_implication_chain_valuation_dichotomy_main : Prop := padic_logarithm_existence_derivation_valuation_complex_2 → auxiliary_structure_system_frame → cubic_discriminant_nonzero_implies_property → norm_le_one_case → norm_gt_one_case → derivation_valuation_transfer_valuation_dichotomy_main → main_conjunction_prop_valuation_dichotomy_main

end bounded_height_framework.valuation_dichotomy_main
