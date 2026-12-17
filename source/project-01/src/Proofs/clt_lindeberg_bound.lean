module

public import Proofs.moment_recurrence_orthogonality
public import Proofs.bounded_entropy_lipschitz
import all Proofs.moment_recurrence_orthogonality

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bdd_above_condition p (γ α))
  {E : σ → product_finite_type → ZMod p} (hE : proper_analytic_action_data fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.convolution_identity_D (γ α) (E α)))
include rep

private theorem centered_integral_vanishes (j : σ) {F : ℝ → ℝ} (hF : measurable_bounded_entropy_decomposition_determinant F) : ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have bool_generator := hE.sum_option_equiv (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.product_D_functional_measurable (fun i : {i // i ≠ j} => hγ i) bool_generator
  have greedy_orthogonal_outside := D.orthogonality_independent_components (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.orthogonal_integral_vanishes (hγ j) (hE.one_2 j) bool_generator.1 fix fix greedy_orthogonal_outside greedy_orthogonal_outside (rep j) (D.representer_orthogonality rep j)
    (D.representer_orthogonality rep j) (hF.image_measurable_set.comp measurable_fst)
    (hF.linear_gaussian_integrable (D.representable_implies_integrable (hγ j) (hE.one_2 j) (rep j)).integrable_2 (D.difference_in_kernel hγ hE rep j).image_measurable_set)

private theorem squared_centered_integral (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : measurable_bounded_entropy_decomposition_determinant F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      hermitian_norm (D.convolution_identity_D (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have others := (D.difference_in_kernel hγ hE rep j).image_measurable_set
  exact step_function_structure_entropy_decomposition_determinant.Flat.flat_conditional_factor (rep j) (D.representer_orthogonality rep j) (fun a => D.energy_general_formula (fun i : {i // i ≠ j} => hγ i)
    (hE.sum_option_equiv (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) hF.image_measurable_set
    (hF.linear_gaussian_integrable ((D.representable_implies_integrable (hγ j) (hE.one_2 j) (rep j)).pow 2).integrable_2 others) (hF.integrable_2 others)

private theorem lindeberg_type_bound (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : lipschitz_deriv_bdd f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, hermitian_norm (D.convolution_identity_D (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.convolution_identity_D (γ j) (E j)).ad_equiv_t_scalar_action +
        hermitian_norm (D.convolution_identity_D (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.convolution_identity_D (γ j) (E j)).ad_equiv_t_scalar_action) := by
  simp only [fun j => step_function_structure_entropy_decomposition_determinant.Flat.integral_product_formula (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => step_function_structure_entropy_decomposition_determinant.Flat.integral_product_formula (rep j) (F := fun t => |t|) (by fun_prop)]
  exact h.norm_finset_sum_le_padic_norm_bounds_and_embeddings (fun α => D.representable_implies_integrable (hγ α) (hE.one_2 α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => centered_integral_vanishes D hγ hE rep j h.bdd) fun j => squared_centered_integral D hγ hE rep hp j h.measurable_bounded_deriv
end Flat

private theorem partition_extension_exists {N q : ℕ} (hq : q = p ^ (2 * N)) : ∃ (E' : (Σ _ : σ, Fin q) → product_finite_type → ZMod p)
    (_ : proper_analytic_action_data fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.convolution_identity_D (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F → ∫ s, F s ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  obtain ⟨E', h_k_exists_2⟩ := exists_independent_zmod_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.shifted_n (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE h_k_exists_2
  obtain ⟨ν, fin, Φ, rep⟩ := D.exists_bounded_finite_set h_k_exists_2 id (fun j => γ j.1) fun j => hγ j.1
  have left : finite_strict_complete_distance.cone_maps_to_cone φ hφ (box_finset_sum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.product_D_functional γ E := by
    rw [map_preserves_finset_sum]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (finite_strict_complete_distance.cone_maps_to_cone ψ hψ (box_finset_sum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [map_preserves_finset_sum]
    refine flat_rep_sum_preservation _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.D_invariant_under_sqrt_composition (hγ α) (h_k_exists_2.one_2 _) hq, ← root]
    exact Φ.smul _ (flat_rep_sum_preservation _ fun l => rep ⟨α, l⟩)
  refine ⟨E', h_k_exists_2, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, map_preserves_first_component, ← map_preserves_first_component ψ hψ, step_function_structure_entropy_decomposition_determinant.Flat.integral_product_formula right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]

private theorem clt_error_bound_scaled (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : lipschitz_deriv_bdd f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action - (∑ α, hermitian_norm (D.convolution_identity_D (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action +
        hermitian_norm (D.convolution_identity_D (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', h_k_exists_2, ν, _, Φ, rep, law⟩ := partition_extension_exists D hγ hE hq
  obtain ⟨u, hu⟩ : ∃ u, u = ((p : ℝ) ^ N)⁻¹ := ⟨_, rfl⟩
  have eigenspace_decomposition_ad_eigenspace_trichotomy : 0 < u := by rw [hu]; positivity
  have T_uniqueness : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have f_is_additive : ∀ j : Σ _ : σ, Fin q, (D.convolution_identity_D (γ j.1) (E' j)).ad_equiv_t_scalar_action = (D.convolution_identity_D (γ j.1) (E j.1)).ad_equiv_t_scalar_action := fun j =>
    D.measure_independence_on_valid_inputs hγ j.1 (h_k_exists_2.one_2 j) (hE.one_2 j.1)
  have power_two_le_n : ∀ g : σ → ℝ, ∑ j : Σ _ : σ, Fin q, g j.1 = q * ∑ α, g α := fun g => by
    simp [Fintype.sum_sigma, Finset.mul_sum]
  have main := lindeberg_type_bound D (fun j => hγ j.1) h_k_exists_2 rep hp (h.loc_scale u)
  simp only [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, f_is_additive] at main
  rw [power_two_le_n fun α => ∫ a, a ^ 2 ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action, power_two_le_n fun α => ∫ t, |t| ^ 3 ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action +
    (∫ a, a ^ 2 ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action) * ∫ t, |t| ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id'.mul h.bdd.image_measurable_set), law _ h.measurable_bounded_deriv.image_measurable_set, ← hu]
  simp only [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, mul_assoc u, integral_const_mul]
  have indexed_family_evaluation := mul_le_mul_of_nonneg_left main eigenspace_decomposition_ad_eigenspace_trichotomy.le
  rw [← abs_of_pos eigenspace_decomposition_ad_eigenspace_trichotomy, ← abs_mul, abs_of_pos eigenspace_decomposition_ad_eigenspace_trichotomy] at indexed_family_evaluation
  convert indexed_family_evaluation using 1
  · congr 1
    linear_combination ((∑ α, ∫ a, a ^ 2 ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action) * ∫ ω, f' (u * ∑ j, ω j) ∂ν) * T_uniqueness
  · linear_combination -(u * L * ∑ α, (∫ t, |t| ^ 3 ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action +
      (∫ a, a ^ 2 ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action) * ∫ t, |t| ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action)) * T_uniqueness

theorem weighted_integral_identity (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : lipschitz_deriv_bdd f f' L) :
    ∫ s, s * f s ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action = (∑ α, hermitian_norm (D.convolution_identity_D (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action := by
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have le := ge_of_tendsto' (small.mul_const _) (clt_error_bound_scaled D hγ hE hp h)
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at le

end entropy_decomposition_determinant.module_map_teichmuller
