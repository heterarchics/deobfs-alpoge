module

public import Proofs.moment_recurrence_inequality
public import Proofs.lipschitz_integrability
import all Proofs.moment_recurrence_inequality

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bdd_above_on_Ico p (γ α))
  {E : σ → saturation_set → ZMod p} (hE : proper_analytic_action_data fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.convolution_decomposition_under_partition (γ α) (E α)))
include rep

private theorem centered_variable_integral_zero (j : σ) {F : ℝ → ℝ} (hF : measurable_bounded_entropy_decomposition_determinant F) :
    ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have equiv_extension_preserves_injectivity := hE.indep_family_reindex (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.combined_element_in_independent_family (fun i : {i // i ≠ j} => hγ i) equiv_extension_preserves_injectivity
  exact D.integral_product_orthogonal_zero (hγ j) (hE.one_2 j) equiv_extension_preserves_injectivity.1 fix fix
    (D.orthogonality_of_distinct_indices (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix)
    (D.orthogonality_of_distinct_indices (hγ j) hE (fun i => i.2) fix)
    (rep j) (D.difference_representable rep j) (D.difference_representable rep j) (F := fun z => F z.1)
    (hF.measurable_coe_x.comp measurable_fst)
    (hF.product_gamma_integrable (D.gaussian_rep_implies_integrable (hγ j) (hE.one_2 j) (rep j)).smooth_function_integrable
      (D.difference_independent hγ hE rep j).measurable_coe_x)
private theorem squared_centered_variable_integral (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : measurable_bounded_entropy_decomposition_determinant F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      p_adic_norm_formula (D.convolution_decomposition_under_partition (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have V := (D.difference_independent hγ hE rep j).measurable_coe_x
  refine step_function_structure_entropy_decomposition_determinant.Flat.flat_integral_factor (rep j) (D.difference_representable rep j) (fun a => ?_) hF.measurable_coe_x
    (hF.product_gamma_integrable ((D.gaussian_rep_implies_integrable (hγ j) (hE.one_2 j) (rep j)).pow 2).smooth_function_integrable V) (hF.smooth_function_integrable V)
  exact D.general_formula (fun i : {i // i ≠ j} => hγ i)
    (hE.indep_family_reindex (Equiv.optionSubtypeNe j).injective) a hp (hγ j)
private theorem stein_approximation_error_bound (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : lipschitz_deriv_bdd f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν -
        (∑ j, p_adic_norm_formula (D.convolution_decomposition_under_partition (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.convolution_decomposition_under_partition (γ j) (E j)).measure_m_equals_opaque_constant +
        p_adic_norm_formula (D.convolution_decomposition_under_partition (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.convolution_decomposition_under_partition (γ j) (E j)).measure_m_equals_opaque_constant) := by
  have key := h.sum_beta_bound (fun α => D.gaussian_rep_implies_integrable (hγ α) (hE.one_2 α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => centered_variable_integral_zero D hγ hE rep j h.bdd) (fun j => squared_centered_variable_integral D hγ hE rep hp j h.measurable_bounded_deriv)
  simpa only [fun j => step_function_structure_entropy_decomposition_determinant.Flat.integral_mul_equals_interval_integral_product (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => step_function_structure_entropy_decomposition_determinant.Flat.integral_mul_equals_interval_integral_product (rep j) (F := fun t => |t|) (by fun_prop)] using key
end Flat

private theorem flat_measure_construction {N q : ℕ} (hq : q = p ^ (2 * N)) :
    ∃ (E' : (Σ _ : σ, Fin q) → saturation_set → ZMod p)
    (_ : proper_analytic_action_data fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.convolution_decomposition_under_partition (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F →
        ∫ s, F s ∂(D.combine_integrals γ E).measure_m_equals_opaque_constant = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  obtain ⟨E', h_k_exists_3⟩ := exists_indep_zmod_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.exists_homomorphism_with_evaluation_property (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE h_k_exists_3
  obtain ⟨ν, fin, Φ, rep⟩ := D.existence_of_flat_representative h_k_exists_3 id (fun j => γ j.1) fun j => hγ j.1
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul',
      Real.sqrt_sq (by positivity)]
  have left : finite_strict_complete_distance.lift_filter_from_submodule φ hφ (span_of_finset_pairwise Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.combine_integrals γ E := by
    rw [flat_rep_sum_commutes]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (finite_strict_complete_distance.lift_filter_from_submodule ψ hψ (span_of_finset_pairwise Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [flat_rep_sum_commutes]
    refine flat_rep_sum _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.integral_invariant_under_composition (hγ α) (h_k_exists_3.one_2 _) hq, ← root]
    exact Φ.smul _ (flat_rep_sum _ fun l => rep ⟨α, l⟩)
  refine ⟨E', h_k_exists_3, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, isometry_preserves_norm_probabilistic_independence_bounds_3, ← isometry_preserves_norm_probabilistic_independence_bounds_3 ψ hψ, step_function_structure_entropy_decomposition_determinant.Flat.integral_mul_equals_interval_integral_product right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]
private theorem stein_error_scaled_by_pN (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : lipschitz_deriv_bdd f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.combine_integrals γ E).measure_m_equals_opaque_constant -
        (∑ α, p_adic_norm_formula (D.convolution_decomposition_under_partition (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.combine_integrals γ E).measure_m_equals_opaque_constant| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.convolution_decomposition_under_partition (γ α) (E α)).measure_m_equals_opaque_constant +
        p_adic_norm_formula (D.convolution_decomposition_under_partition (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.convolution_decomposition_under_partition (γ α) (E α)).measure_m_equals_opaque_constant)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', h_k_exists_3, ν, _, Φ, rep, law⟩ := flat_measure_construction D hγ hE hq
  set u : ℝ := ((p : ℝ) ^ N)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have relation_B_unique : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have f_prime_additive : ∀ j : Σ _ : σ, Fin q, (D.convolution_decomposition_under_partition (γ j.1) (E' j)).measure_m_equals_opaque_constant = (D.convolution_decomposition_under_partition (γ j.1) (E j.1)).measure_m_equals_opaque_constant :=
    fun j => D.measure_independent_of_character hγ j.1 (h_k_exists_3.one_2 j) (hE.one_2 j.1)
  have hc : ∀ j : Σ _ : σ, Fin q,
      p_adic_norm_formula (D.convolution_decomposition_under_partition (γ j.1) (E' j)) ^ 2 = p_adic_norm_formula (D.convolution_decomposition_under_partition (γ j.1) (E j.1)) ^ 2 := fun j => by
    rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, f_prime_additive]
  have main := stein_approximation_error_bound D (fun j => hγ j.1) h_k_exists_3 rep hp (h.scaling u)
  beta_reduce at main
  simp only [hc, f_prime_additive, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id.mul h.bdd.measurable_coe_x), law _ h.measurable_bounded_deriv.measurable_coe_x]
  simp only [mul_assoc, integral_const_mul, ← Finset.mul_sum, Fintype.sum_sigma] at main ⊢
  have fin : ∀ A B C R : ℝ, |A - q * (C * (u * B))| ≤ u ^ 2 * (L * (q * R)) →
      |u * A - C * B| ≤ u * (L * R) := fun A B C R hm => by
    have key : u * A - C * B = u * (A - q * (C * (u * B))) := by linear_combination (C * B) * relation_B_unique
    rw [key, abs_mul, abs_of_nonneg hu0]
    exact (mul_le_mul_of_nonneg_left hm hu0).trans_eq (by linear_combination u * L * R * relation_B_unique)
  exact fin _ _ _ _ main
theorem stein_method_limit_equality (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : lipschitz_deriv_bdd f f' L) :
    ∫ s, s * f s ∂(D.combine_integrals γ E).measure_m_equals_opaque_constant =
      (∑ α, p_adic_norm_formula (D.convolution_decomposition_under_partition (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.combine_integrals γ E).measure_m_equals_opaque_constant := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' (x := atTop) ?_ fun N =>
    stein_error_scaled_by_pN D hγ hE hp h N))
  have one : (1 : ℝ) < p := Nat.one_lt_cast.2 (by omega)
  convert (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _ using 2
  simp
end entropy_decomposition_determinant.module_map_teichmuller
