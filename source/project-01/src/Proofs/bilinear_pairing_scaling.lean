module

public import Proofs.domination_pairing_product
import Proofs.measurable_independence

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
open normed_smul_metric_space probabilistic_independence_bounds renaming_stabilizer_and_projections
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def scaled_gamma_def (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem equiv_smul_nonneg {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (c : ℝ≥0) : eqv_and_measurable_structure fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.phi_satisfies_property E hE).smul c⟩

variable [W.IsDense] {x y : (product_finite_type → Γ) → W.M.F}
theorem bilinear_identity (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (c : ℝ≥0) (hx' : eqv_and_measurable_structure (closed_under W c x)) (hy' : eqv_and_measurable_structure (closed_under W c y))
    {E E' V V' : product_finite_type → Γ} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 E E') (computable_pair_computable_function_closure_5_2 V V'))) :
    proj_onto_config_range (computable_pair_computable_function_closure_5_2 E V) ((x E' ⊞₂ c • algebraic_zeros_property W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • algebraic_zeros_property W fun ω => V ω + V' ω)) =
      closed_under W c x E ⊞₂ closed_under W c y V := by
  obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  have hF : eqv_and_measurable_structure fun E : product_finite_type → Γ => c • algebraic_zeros_property W E := equiv_smul_nonneg equiv_const_map c
  have fix : ∀ {z : (product_finite_type → Γ) → W.M.F} {A A' : product_finite_type → Γ}, Eqv z → proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A A') →
      stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 A A') (z A' ⊞₂ c • algebraic_zeros_property W fun ω => A ω + A' ω) := fun hz hA =>
    ((product_mmf_equivalence_preservation hz hF.eqv).comp (equiv_preserves_independence_probabilistic_independence_bounds (scaled_gamma_def Γ).toEquiv)).holds_operator_norm_indicator_properties hA
  have of_target := conditional_expectation_commutation_independent ind (relation_left_projection E E') (relation_left_projection V V') (fix hx.eqv u) (fix hy.eqv u')
    (product_mmf_of_independent_marginals hx hF (u.indep_pair_add_translation id).swap) (equals_shift hx.eqv c u ▸ hx'.phi_satisfies_property E u.computable_fst_computable_function_closure_5)
  rw [← equals_shift hx.eqv c u, ← equals_shift hy.eqv c u', (zero_canonical_projection_iff _).1 (hy'.phi_satisfies_property V u'.computable_fst_computable_function_closure_5), norm_zero_normed_cone_structure_2, mul_zero] at of_target
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm of_target (sq_nonneg _)))

theorem le_preserved_under_scaling_product_mmf_pairing (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (c : ℝ≥0) (hx' : eqv_and_measurable_structure (closed_under W c x)) (hy' : eqv_and_measurable_structure (closed_under W c y))
    (h : Le x y) : Le (closed_under W c x) (closed_under W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := integer_module_rank_bound (Γ × Γ) hE.1
  have all : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 E fun ω => (B ω).1) (computable_pair_computable_function_closure_5_2 V fun ω => (B ω).2)) :=
    swap_pairing_independence (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, (hB :), ind.symm⟩ : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 E V) B))
  have indicator_weighted_sum_circuit_complexity_encoding : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (computable_pair_computable_function_closure_5_2 V fun ω => (B ω).2)) :=
    all.indep_pair_add_translation id
  have hF : eqv_and_measurable_structure fun E : product_finite_type → Γ => c • algebraic_zeros_property W E := equiv_smul_nonneg equiv_const_map c
  rw [← bilinear_identity hx hy c hx' hy' all, ← bilinear_identity hx hy c hx' hy' indicator_weighted_sum_circuit_complexity_encoding, marginal_shift_invariance]
  have fixed := le_reindexing_forward (scaled_gamma_def Γ) (product_mmf_monotone hx hF hy.eqv hF.eqv h (le_const_map.smul c)) _ _ all
  exact congrArg (proj_onto_config_range (computable_pair_computable_function_closure_5_2 E V)) fixed

end entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
