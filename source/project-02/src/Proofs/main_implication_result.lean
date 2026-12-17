import Proofs.bounded_height_approximation
import Proofs.ramification_boundedness

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.matrix_step_function_data_structure.field_setup
open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem main_result_45 : two_hypothesis_implication_chain_p := by
  intro T
  refine ⟨fun g => ⌈(2 * g - 2 : ℝ) * (4 * ((2 * 2 - 1) * (g - 1)) + 5 : ℕ)⌉₊, by fun_prop, fun g => ?_⟩
  have hA := Loc.solution_encoding_type.ramification_bound_7_17 T g
  obtain ⟨A, eA⟩ : ∃ A, A = (2 * g - 2 : ℝ) * (4 * dim g 2 + 5 : ℕ) := ⟨_, rfl⟩
  dsimp only
  rw [← eA] at hA ⊢
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, h_g3_fixed, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.nu_le_dim κ.kappa_m_positive_kappa_component_bounds
    κ.kappa_alpha_nonneg κ.kappa_alpha_le_one hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, h_g3_fixed, h4.trans ?_⟩
  rw [has_int_sieve_bilinear_intersection_axioms_2.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

end bounded_height_framework.algebraic_independence_bounding
