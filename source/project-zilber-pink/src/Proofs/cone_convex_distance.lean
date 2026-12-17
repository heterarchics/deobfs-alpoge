module
public import Proofs.cone_measure_decomposition
public import Proofs.pointwise_limit_ordering_2
public import Proofs.equidistribution_relabeling
public import Proofs.good_regime_eventual_bounds
public import Proofs.convex_finsum_properties
public import Proofs.uniform_random_variable_equiv

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

theorem norm_finset_sum_lower_bound {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (t : Finset σ) (f : σ → X)
    (z : X) : ∑ q ∈ t, fin_sum_inclusion (f q) z ≤ fin_sum_inclusion (span_of_finset_pairwise t f) z := by
  have key : ∀ l : List σ, (l.map fun q => fin_sum_inclusion (f q) z).sum ≤ fin_sum_inclusion ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := additive_pairing z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [hermitian_trace_form_symmetric z (f q), hermitian_trace_form_symmetric z, hermitian_trace_form_symmetric z] at h
      linarith
  have e : ∑ q ∈ t, fin_sum_inclusion (f q) z = (t.toList.map fun q => fin_sum_inclusion (f q) z).sum := by
    first
      | exact (Finset.sum_map_toList t _).symm
      | exact (Finset.finset_symm_lemma t _).symm
      | simp
  rw [e]
  exact key t.toList

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

theorem cone_membership_pair (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    measurable_wrt (one_point_linear_combo E₁ E₂ v) (pair_height_add E₁ E₂) ∧ measurable_wrt (one_point_swap_combo E₁ E₂ v) (pair_height_add E₁ E₂) := by
  constructor <;> intro ω ω' h <;> simp only [pair_height_add, Prod.mk.injEq] at h <;> cases v <;>
    simp [one_point_linear_combo, one_point_swap_combo, h.1, h.2]

private theorem sieve_value_is_bounded {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    stabilizer_of_coloring E (mollifier_function_construction S n a E) := by
  have h := (cone_level_compatibility S ha le_rfl hE).1
  refine stabilizer_of_coloring.mono h ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem cone_pair_satisfies_condition {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {E₁ E₂ : saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) : is_nonpositive_on_special_set (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) :=
  product_mmf_pairing.sum_of_eqv_elements_is_eqv (cone_construction_is_cone S ha) (cone_construction_is_cone S hc) (single_update_comb_eq hE v).1

omit [W.IsDense] in
theorem pythagorean_addition_for_independent [W.IsDense] {Γ Δ : Type} {Z₁ : saturation_set → Γ} {Z₂ : saturation_set → Δ} (hi : Indep Z₁ Z₂) {x y : W.M.F}
    (hx : is_nonpositive_on_special_set x) (hx₁ : stabilizer_of_coloring Z₁ x) (hy : stabilizer_of_coloring Z₂ y) : p_adic_norm_formula (x ⊞₂ y) ^ 2 = p_adic_norm_formula x ^ 2 + p_adic_norm_formula y ^ 2 := by
  have h := (pythagorean_indep_families hi hx convex_finset_sum_and_digit_independence.zero_is_in_cone (by rw [op_zero_right]; exact hx) hx₁ (chain_of_boxes.holds_for_zero_good_regime_eventual_bounds Z₁) hy
    (chain_of_boxes.holds_for_zero_good_regime_eventual_bounds Z₂)).1
  rw [op_zero_right] at h
  simpa [p_adic_norm_formula] using h

end additive_combinatorics_sieve.Cone.cone_integral_bounds
