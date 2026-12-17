module

public import Proofs.quadratic_form_energy

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)
namespace dense_data_structure
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bdd_above_condition p (γ α))
  {E : σ → product_finite_type → ZMod p} (hE : proper_analytic_action_data fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.convolution_identity_D (γ α) (E α)))
include rep

omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem representer_orthogonality (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.product_D_functional (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : ∀ ω, ∑ i, X i ω - X j ω = ∑ i : {i // i ≠ j}, X i ω := fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_sub_cancel_left]
  simpa only [e, product_D_functional] using flat_rep_sum_preservation (Φ := Φ) Finset.univ fun i : {i // i ≠ j} => rep i

private theorem difference_in_kernel (j : σ) : allMomentsIntegrable ν fun ω => ∑ i, X i ω - X j ω :=
  have weighted_step_sum := fun α => D.representable_implies_integrable (hγ α) (hE.one_2 α) (rep α)
  (allMomentsIntegrable.G_sum _ fun α _ => weighted_step_sum α).sub_2 (weighted_step_sum j)

private theorem shifted_inclusion_map (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have bool_generator := hE.sum_option_equiv (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.product_D_functional_measurable (fun i : {i // i ≠ j} => hγ i) bool_generator
  have greedy_orthogonal_outside := D.orthogonality_independent_components (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.orthogonal_integral_vanishes (hγ j) (hE.one_2 j) bool_generator.1 fix fix greedy_orthogonal_outside greedy_orthogonal_outside (rep j) (D.representer_orthogonality rep j)
    (D.representer_orthogonality rep j) (F := fun q => q.1 ^ n) (by fun_prop)
    ((D.representable_implies_integrable (hγ j) (hE.one_2 j) (rep j)).mul ((D.difference_in_kernel hγ hE rep j).pow n)).integrable_2

private theorem convex_comb_distance_inequality (hp : 3 ≤ p) (j : σ) (n : ℕ) : ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    hermitian_norm (D.convolution_identity_D (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have others := (D.difference_in_kernel hγ hE rep j).pow n
  exact step_function_structure_entropy_decomposition_determinant.Flat.flat_conditional_factor (rep j) (D.representer_orthogonality rep j) (fun a => D.energy_general_formula (fun i : {i // i ≠ j} => hγ i)
    (hE.sum_option_equiv (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) (F := fun t => t ^ n) (by fun_prop)
    (((D.representable_implies_integrable (hγ j) (hE.one_2 j) (rep j)).pow 2).mul others).integrable_2 others.integrable_2

private theorem moment_recurrence_inequality_quadratic_form_energy_orthogonality_2 (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, hermitian_norm (D.convolution_identity_D (γ j) (E j)) ^ 2) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ t, t ^ (2 * m + 2) ∂(D.convolution_identity_D (γ j) (E j)).ad_equiv_t_scalar_action) := by
  simp only [fun j => step_function_structure_entropy_decomposition_determinant.Flat.integral_product_formula (rep j) (F := fun t => t ^ (2 * m + 2)) (by fun_prop)]
  exact moment_inequality_finite_family (fun α => D.representable_implies_integrable (hγ α) (hE.one_2 α) (rep α)) (fun _ => sq_nonneg _) hδ m
    (D.shifted_inclusion_map hγ hE rep) fun j => D.convex_comb_distance_inequality hγ hE rep hp j _
end Flat

theorem polynomial_integrability (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.product_D_functional γ E).ad_equiv_t_scalar_action := by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_bounded_finite_set hE id γ hγ
  exact (step_function_structure_entropy_decomposition_determinant.Flat.rep_integrability_equivalence (flat_rep_sum_preservation _ rep) (by fun_prop)).2
    ((allMomentsIntegrable.G_sum _ fun α _ => D.representable_implies_integrable (hγ α) (hE.one_2 α) (rep α)).pow n).integrable_2

theorem sum_of_squares_bound_quadratic_form_energy_orthogonality : ∑ α, hermitian_norm (D.convolution_identity_D (γ α) (E α)) ^ 2 ≤ hermitian_norm (D.product_D_functional γ E) ^ 2 := by
  rw [← dist_self_eq_norm_sq (D.product_D_functional γ E)]
  refine (Finset.sum_le_sum fun α _ => ?_).trans (pair_finsum_distrib _ _ _)
  rw [dist_symm_normed_cone_structure, ← dist_self_eq_norm_sq]
  refine le_trans ?_ (pair_finsum_distrib _ _ _)
  exact Finset.single_le_sum (f := fun β => inner_product_def (D.convolution_identity_D (γ α) (E α)) (D.convolution_identity_D (γ β) (E β))) (fun β _ =>
    nonneg_pairing_probabilistic_independence_bounds_2 (D.Z_equiv (hγ α)) (D.le (hγ α) (hγ α) fun _ _ => le_rfl) (hE.one_2 α) ((D.digit_projection_d_apply (hγ β) hE β).satisfies_loc_implies_periodic hE.1))
    (Finset.mem_univ α)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem measure_independence_on_valid_inputs (α : σ) {e e' : product_finite_type → ZMod p} (he : proper_analytic_action_data e) (coroot_commutes_with_other_e : proper_analytic_action_data e') :
    (D.convolution_identity_D (γ α) e).ad_equiv_t_scalar_action = (D.convolution_identity_D (γ α) e').ad_equiv_t_scalar_action := by
  obtain ⟨g, rfl⟩ := conj' he.1 coroot_commutes_with_other_e.1 fun c => (he.2 c).trans (coroot_commutes_with_other_e.2 c).symm
  rw [← D.eqv _ (hγ α) g e he, (group_action_preserves_moments g _).1]

theorem moment_bound_with_inverse_power (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, hermitian_norm (D.convolution_identity_D (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action) := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have tpos : 0 < t := by rw [ht]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * (2 * N)) := ⟨_, rfl⟩
  have theta_function_term_theta_series_analytic_framework : (t ^ 2) ^ 2 * q = 1 := by
    rw [ht, hq, ← pow_mul, inv_pow, ← pow_mul, Nat.cast_pow, show N * (2 * 2) = 2 * (2 * N) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = t ^ 2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, eq_inv_of_mul_eq_one_right theta_function_term_theta_series_analytic_framework, Real.sqrt_inv,
      Real.sqrt_sq (sq_nonneg t), inv_inv]
  obtain ⟨E', h_k_exists_2⟩ := exists_independent_zmod_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.shifted_n (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE h_k_exists_2
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_bounded_finite_set h_k_exists_2 id (fun j => γ j.1) fun j => hγ j.1
  have left : finite_strict_complete_distance.cone_maps_to_cone φ hφ (box_finset_sum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.product_D_functional γ E := by
    rw [map_preserves_finset_sum]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, t ^ 2 * ∑ l, ω ⟨α, l⟩)
      (finite_strict_complete_distance.cone_maps_to_cone ψ hψ (box_finset_sum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [map_preserves_finset_sum]
    refine flat_rep_sum_preservation _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.D_invariant_under_sqrt_composition (hγ α) (h_k_exists_2.one_2 _) hq, ← root]
    exact Φ.smul _ (flat_rep_sum_preservation _ fun l => rep ⟨α, l⟩)
  have moment : ∀ n : ℕ, ∫ s, s ^ n ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action = (t ^ 2) ^ n * ∫ ω, (∑ j, ω j) ^ n ∂ν := fun n => by
    rw [← left, map_preserves_first_component, ← map_preserves_first_component ψ hψ, step_function_structure_entropy_decomposition_determinant.Flat.integral_product_formula right (by fun_prop), ← integral_const_mul]
    simp only [← Finset.mul_sum, mul_pow, Fintype.sum_sigma]
  have f_is_additive : ∀ j : Σ _ : σ, Fin q, (D.convolution_identity_D (γ j.1) (E' j)).ad_equiv_t_scalar_action = (D.convolution_identity_D (γ j.1) (E j.1)).ad_equiv_t_scalar_action := fun j =>
    D.measure_independence_on_valid_inputs hγ j.1 (h_k_exists_2.one_2 j) (hE.one_2 j.1)
  have main := D.moment_recurrence_inequality_quadratic_form_energy_orthogonality_2 (fun j => hγ j.1) h_k_exists_2 rep hp tpos m
  simp only [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, f_is_additive, Fintype.sum_sigma (fun j : Σ _ : σ, Fin q => ∫ s, _ ∂(D.convolution_identity_D (γ j.1) (E j.1)).ad_equiv_t_scalar_action),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  rw [moment, moment]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_
  have split : t ^ 2 + t = t ^ 2 * (1 + t⁻¹) := by field_simp
  simp only [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, split, mul_pow (t ^ 2), pow_add (t ^ 2)]
  linear_combination (2 * m + 1) * (t ^ 2) ^ (2 * m) * ((1 + t) ^ (2 * m) *
    ((∑ α, ∫ s, s ^ 2 ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action) * ∫ ω, (∑ j, ω j) ^ (2 * m) ∂ν) +
      (1 + t⁻¹) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action) * theta_function_term_theta_series_analytic_framework

theorem simplified_moment_bound (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action ≤
    (2 * m + 1) * (hermitian_norm (D.product_D_functional γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action) := by
  set c := ∑ α, hermitian_norm (D.convolution_identity_D (γ α) (E α)) ^ 2
  set M := ∫ s, s ^ (2 * m) ∂(D.product_D_functional γ E).ad_equiv_t_scalar_action
  set R := ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.convolution_identity_D (γ α) (E α)).ad_equiv_t_scalar_action
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have cont : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * (c * M) + (t ^ 2 + t) ^ (2 * m) * R) := by
    fun_prop
  have le := ge_of_tendsto' ((cont.tendsto 0).comp small) fun N => D.moment_bound_with_inverse_power hγ hE hp m N rfl
  have hM : 0 ≤ M := integral_nonneg fun s => (even_two_mul m).pow_nonneg s
  simp only [add_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero hm), zero_mul] at le
  exact le.trans (by gcongr; exact D.sum_of_squares_bound_quadratic_form_energy_orthogonality hγ hE)

theorem property_holds_for_combined (hp : 3 ≤ p) : moment_bound_double_factorial (D.product_D_functional γ E) := fun k => by
  refine ⟨D.polynomial_integrability hγ hE _, ?_⟩
  induction k with
  | zero => simpa using ((step_function_structure_entropy_decomposition_determinant.real_univ_eq_total (D.product_D_functional γ E)).trans W.mass).le
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (D.simplified_moment_bound hγ hE hp hm).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by positivity)).trans_eq ?_)
    rw [show 2 * (n + 1 + 1) - 1 = 2 * n + 1 + 2 by omega, show 2 * n.succ - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    ring
end dense_data_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
