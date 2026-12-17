import Proofs.uniform_boundedness_valuation
import Proofs.valuation_cluster_pairs

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

section

variable {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type)

def special_element_set_scheme_height_bounds_3 : Set F := {η | η ∈ X.R 2 0 ∧ frame_sup_norm_reduced_basis_valuation X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ a ∈ M.computable_with_exp_bound β, ∃ a' ∈ M.computable_with_exp_bound β,
  η * M.gen X β ^ 2 = M.par β * a + M.par (S.H_dominates_image β) * a'}

structure good_model_structure_scheme_height_bounds : Prop where
  model : full_reduction_structure_axioms X b M
  sub : P ⊆ S.count_in_N
  gen : ∀ β : S.dependent_pair_type, ∃ s ∈ X.R 3 0, frame_sup_norm_reduced_basis_valuation X 3 b s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0
  free : ∀ β ∈ P, ∃ η ∈ X.R 2 0, frame_sup_norm_reduced_basis_valuation X 2 b η ≤ 1 ∧
    ∀ β' ∈ P, β'.2.val (M.red β'.1 (η * M.gen X β' ^ 2)) = if β' = β then 1 else 0

end

variable (L) in
def diophantine_approximation_main_results {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type),
  good_model_structure_scheme_height_bounds X b M P ∧ (2 * genus_2 Ω F - 2) * drop (norm_closure b (special_element_set_scheme_height_bounds_3 X b M P))
    (norm_closure b (special_element_set_scheme_height_bounds_3 X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.edge_length β ≤ y + ε

def valuation_data_structure_transcendence_setup : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → good_element_condition_growth_sequence_moments d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → frame_deriv_sum C.X a η = 0) →
    ∀ φ : ring_hom_data L t → ℝ, finite_dg_structure φ → (∀ b, diophantine_approximation_main_results L C.X b.1 ξ (φ b)) → C.scaled_la_minus_delta ≤ step_mean φ

end bounded_height_framework.scheme_height_bounds
