import Proofs.fiber_degree_bound_chain_3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace canonical_bound_property

variable {p : ℕ} [Fact p.Prime]

theorem matrix_construction_preserves_property {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : witt_vector_over_Zp p) {M : Matrix σ A (witt_vector_over_Zp p)} (hM : matrix_submodule_retraction M) :
    matrix_submodule_retraction (matrix_sum_elim_construction top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold matrix_submodule_retraction at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrix_sum_elim_construction, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def matrix_row_update_by_finset {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : witt_vector_over_Zp p) (w : Matrix σ A (witt_vector_over_Zp p))
    (S : Finset B) : Matrix σ A (witt_vector_over_Zp p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem matrix_row_update_eq_subtype_version {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : witt_vector_over_Zp p) (w : Matrix σ A (witt_vector_over_Zp p))
    (S : Finset B) : matrix_row_update_by_finset top bot t w S = matrix_sum_elim_construction (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrix_row_update_by_finset, matrix_sum_elim_construction]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem matrix_row_update_preserves_property {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : witt_vector_over_Zp p) {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w)
    (S : Finset B) : matrix_submodule_retraction (matrix_row_update_by_finset top bot t w S) := by
  rw [matrix_row_update_eq_subtype_version]
  refine matrix_construction_preserves_property ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) = Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem matrix_row_update_insert_step {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : witt_vector_over_Zp p) (w : Matrix σ A (witt_vector_over_Zp p)) {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrix_row_update_by_finset top bot t w (insert β S) =
      (matrix_row_update_by_finset top bot t w S).updateRow (top β)
        (matrix_row_update_by_finset top bot t w S (top β) + ((p : witt_vector_over_Zp p) ^ 0 * t) • matrix_row_update_by_finset top bot t w S (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrix_row_update_by_finset, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem row_update_preserves_partition_function [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ξ : encoding_function_type W n}
    {κ : ℝ} {ζ : greedy_basis_inductive W n} (hR : encoding_properties ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (top bot : B → σ) (t : witt_vector_over_Zp p)
    (b : σ × Fin n → ℝ≥0) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (hw : matrix_submodule_retraction w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (matrix_sum_elim_construction top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (matrix_row_update_by_finset top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [matrix_row_update_by_finset]
    | insert β S hβ ih =>
      have kernel_nonzero : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [matrix_row_update_insert_step hinj t w hβ, hR.shear_map Z _ b (top β) (bot β) 0 t kernel_nonzero morphism_evaluation_at_points (matrix_row_update_preserves_property hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : matrix_sum_elim_construction top bot t w = matrix_row_update_by_finset top bot t w Finset.univ := by
    ext α l
    simp only [matrix_sum_elim_construction, matrix_row_update_by_finset]
  rw [hu]
  exact key _

end canonical_bound_property

theorem namespace_declaration_fiber_degree_bound_chain : canonical_bound_property := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b morphism_evaluation_at_points hw hinj hb
  have h_approx_cond_2 : ∀ t, ξ Z (matrix_sum_elim_construction top bot t w) b = ξ Z w b := fun t =>
    canonical_bound_property.row_update_preserves_partition_function hR Z w top bot t b morphism_evaluation_at_points hw hinj hb
  have hm : top_bot_entropy_difference κ top bot b = 0 := by
    unfold top_bot_entropy_difference
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨probabilistic_independence_bounds.adelic_transcendence_setup.triangle_inequality_distance_collinear_betweenness_and_frame_decomposition _, ?_, ?_, ?_⟩
  · rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift, h_approx_cond_2]
  · exact Eventually.of_forall fun t => by rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift, h_approx_cond_2]
  · simp only [h_approx_cond_2, hm, matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension_on_trivial_submodule, matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.sup_value, matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.lift_vanishing_invariant, ENNReal.toReal_zero, sub_zero, le_refl]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
