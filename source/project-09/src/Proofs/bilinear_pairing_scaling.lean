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
theorem scalar_mul_preserves_property_product_mmf_pairing {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (c : ℝ≥0) : eqv_and_measurable_structure fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.top_and_satisfy E hE).smul c⟩

variable [W.IsDense] {x y : (product_finite_type → Γ) → W.M.F}
theorem bilinear_identity (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (c : ℝ≥0) (hx' : eqv_and_measurable_structure (closed_under W c x)) (hy' : eqv_and_measurable_structure (closed_under W c y))
    {E E' V V' : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair (shifted_pair E E') (shifted_pair V V'))) :
    proj_onto_config_range (shifted_pair E V) ((x E' ⊞₂ c • kernel_quotient_path_construction W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • kernel_quotient_path_construction W fun ω => V ω + V' ω)) =
      closed_under W c x E ⊞₂ closed_under W c y V := by
  obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  have hF : eqv_and_measurable_structure fun E : product_finite_type → Γ => c • kernel_quotient_path_construction W E := scalar_mul_preserves_property_product_mmf_pairing equiv_const_map c
  have fix : ∀ {z : (product_finite_type → Γ) → W.M.F} {A A' : product_finite_type → Γ}, Eqv z → uniform_random_variable (shifted_pair A A') →
      stabilizer_of_fixed_point (shifted_pair A A') (z A' ⊞₂ c • kernel_quotient_path_construction W fun ω => A ω + A' ω) := fun hz hA =>
    ((product_mmf_equivalence_preservation hz hF.eqv).comp (equiv_preserves_independence_probabilistic_independence_bounds (scaled_gamma_def Γ).toEquiv)).path_independent_of_z hA
  have of_target := conditional_expectation_commutation_independent ind (relation_left_projection E E') (relation_left_projection V V') (fix hx.eqv u) (fix hy.eqv u')
    (product_mmf_of_independent_marginals hx hF (u.indep_pair_add_translation id).swap) (equals_shift hx.eqv c u ▸ hx'.top_and_satisfy E u.equivalence_pair_proj)
  rw [← equals_shift hx.eqv c u, ← equals_shift hy.eqv c u', (zero_canonical_projection_iff _).1 (hy'.top_and_satisfy V u'.equivalence_pair_proj), norm_zero_normed_cone_structure_2, mul_zero] at of_target
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm of_target (sq_nonneg _)))

theorem le_preserved_under_scaling_product_mmf_pairing (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (c : ℝ≥0) (hx' : eqv_and_measurable_structure (closed_under W c x)) (hy' : eqv_and_measurable_structure (closed_under W c y))
    (h : Le x y) : Le (closed_under W c x) (closed_under W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := exists_independent_surjective (Γ × Γ) hE.1
  have all : uniform_random_variable (shifted_pair (shifted_pair E fun ω => (B ω).1) (shifted_pair V fun ω => (B ω).2)) :=
    swap_pairing_independence (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, (hB :), ind.symm⟩ : uniform_random_variable (shifted_pair (shifted_pair E V) B))
  have indicator_weighted_sum_circuit_complexity_encoding : uniform_random_variable (shifted_pair (shifted_pair (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (shifted_pair V fun ω => (B ω).2)) :=
    all.indep_pair_add_translation id
  have hF : eqv_and_measurable_structure fun E : product_finite_type → Γ => c • kernel_quotient_path_construction W E := scalar_mul_preserves_property_product_mmf_pairing equiv_const_map c
  rw [← bilinear_identity hx hy c hx' hy' all, ← bilinear_identity hx hy c hx' hy' indicator_weighted_sum_circuit_complexity_encoding, marginal_shift_invariance]
  have fixed := le_reindexing_forward (scaled_gamma_def Γ) (product_mmf_monotone hx hF hy.eqv hF.eqv h (le_const_map.smul c)) _ _ all
  exact congrArg (proj_onto_config_range (shifted_pair E V)) fixed

end entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
