module

public import Proofs.quadratic_form_energy

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (subgaussian_moment_bound group_action_preserves_components)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)
namespace dense_data_structure
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bdd_above_on_Ico p (γ α))
  {E : σ → saturation_set → ZMod p} (hE : proper_analytic_action_data fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.convolution_decomposition_under_partition (γ α) (E α)))
include rep
omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem difference_representable (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.combine_integrals (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : (fun ω => ∑ i, X i ω - X j ω) = fun ω => ∑ i : {i // i ≠ j}, X i ω := funext fun ω => by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    exact Finset.sum_subtype _ (by simp) _
  rw [e]
  exact flat_rep_sum _ fun i => rep i
private theorem difference_independent (j : σ) : allMomentsIntegrable ν fun ω => ∑ i, X i ω - X j ω :=
  (allMomentsIntegrable.height_sum_le_bounded_arithmetic_instances_3 _ fun i _ => D.gaussian_rep_implies_integrable (hγ i) (hE.one_2 i) (rep i)).sub_2
    (D.gaussian_rep_implies_integrable (hγ j) (hE.one_2 j) (rep j))
private theorem cross_moment_vanishes (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have hR := hE.indep_family_reindex (τ := {i // i ≠ j}) Subtype.val_injective
  have successor_x := D.combined_element_in_independent_family (fun i : {i // i ≠ j} => hγ i) hR
  have growth_bound_member := D.orthogonality_of_distinct_indices (hγ j) hE (i := Subtype.val) (fun t => t.2) successor_x
  have r := D.difference_representable rep j
  exact D.integral_product_orthogonal_zero (hγ j) (hE.one_2 j) hR.1 successor_x successor_x growth_bound_member growth_bound_member (rep j) r r
    (F := (·.1 ^ n)) (by fun_prop)
    ((D.gaussian_rep_implies_integrable (hγ j) (hE.one_2 j) (rep j)).mul ((D.difference_independent hγ hE rep j).pow n)).smooth_function_integrable
private theorem squared_moment_factorization (hp : 3 ≤ p) (j : σ) (n : ℕ) :
    ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    p_adic_norm_formula (D.convolution_decomposition_under_partition (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have hO := D.difference_independent hγ hE rep j
  exact step_function_structure_entropy_decomposition_determinant.Flat.flat_integral_factor (rep j) (D.difference_representable rep j) (fun a => D.general_formula
    (fun i : {i // i ≠ j} => hγ i) (hE.indep_family_reindex (Equiv.optionSubtypeNe j).injective) a hp (hγ j))
    (F := (· ^ n)) (by fun_prop)
    (((D.gaussian_rep_implies_integrable (hγ j) (hE.one_2 j) (rep j)).pow 2).mul (hO.pow n)).smooth_function_integrable (hO.pow n).smooth_function_integrable
private theorem moment_recurrence_inequality_quadratic_form_energy_orthogonality_3 (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, ∫ ω, X j ω ^ 2 ∂ν) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) :=
  sum_even_power_integral_bound (fun j => D.gaussian_rep_implies_integrable (hγ j) (hE.one_2 j) (rep j))
    (fun j => integral_nonneg fun ω => sq_nonneg _) hδ m (D.cross_moment_vanishes hγ hE rep) fun j =>
      step_function_structure_entropy_decomposition_determinant.Flat.norm_sq_of_G_eq_j_times_v (rep j) ▸ D.squared_moment_factorization hγ hE rep hp j (2 * m)
end Flat

theorem polynomial_integrable_quadratic_form_energy_orthogonality (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.combine_integrals γ E).measure_m_equals_opaque_constant := by
  obtain ⟨ν, _, Φ, rep⟩ := D.existence_of_flat_representative hE (·) γ hγ
  exact (step_function_structure_entropy_decomposition_determinant.Flat.integrable_iff_comp_integrable (flat_rep_sum _ rep) (by fun_prop)).2
    ((allMomentsIntegrable.height_sum_le_bounded_arithmetic_instances_3 _ fun i _ => D.gaussian_rep_implies_integrable (hγ i) (hE.one_2 i) (rep i)).pow n).smooth_function_integrable
theorem sum_squared_coefficients_bound : ∑ α, p_adic_norm_formula (D.convolution_decomposition_under_partition (γ α) (E α)) ^ 2 ≤ p_adic_norm_formula (D.combine_integrals γ E) ^ 2 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.existence_of_flat_representative hE (·) γ hγ
  have hX := fun α => D.gaussian_rep_implies_integrable (hγ α) (hE.one_2 α) (rep α)
  have hU := allMomentsIntegrable.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun α _ => hX α
  rw [combine_integrals, step_function_structure_entropy_decomposition_determinant.Flat.norm_sq_of_G_eq_j_times_v (flat_rep_sum Finset.univ rep)]
  refine le_of_eq ?_
  calc ∑ α, p_adic_norm_formula (D.convolution_decomposition_under_partition (γ α) (E α)) ^ 2 = ∑ α, ∫ ω, ω α * ∑ i, ω i ∂ν :=
        Finset.sum_congr rfl fun α _ => ?_
    _ = _ := by
      rw [← integral_finsetSum _ fun α _ => ((hX α).mul hU).smooth_function_integrable]
      simp only [← Finset.sum_mul, sq]
  rw [step_function_structure_entropy_decomposition_determinant.Flat.norm_sq_of_G_eq_j_times_v (rep α), eq_comm, ← sub_eq_zero,
    ← integral_sub ((hX α).mul hU).smooth_function_integrable ((hX α).pow 2).smooth_function_integrable]
  simpa [mul_sub, sq] using D.cross_moment_vanishes hγ hE rep α 1
omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem measure_independent_of_character (α : σ) {e e' : saturation_set → ZMod p} (he : proper_analytic_action_data e) (coroot_commutes_with_other_e : proper_analytic_action_data e') :
    (D.convolution_decomposition_under_partition (γ α) e).measure_m_equals_opaque_constant = (D.convolution_decomposition_under_partition (γ α) e').measure_m_equals_opaque_constant := by
  obtain ⟨g, hg⟩ := conj' he.1 coroot_commutes_with_other_e.1 fun c => (he.2 c).trans (coroot_commutes_with_other_e.2 c).symm
  rw [← hg, ← D.eqv (γ α) (hγ α) g e he]
  exact (group_action_preserves_components g _).1.symm
theorem moment_inequality_with_parameter (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.combine_integrals γ E).measure_m_equals_opaque_constant ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, p_adic_norm_formula (D.convolution_decomposition_under_partition (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.combine_integrals γ E).measure_m_equals_opaque_constant) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.convolution_decomposition_under_partition (γ α) (E α)).measure_m_equals_opaque_constant) := by
  have u0 : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) N
  have t0 : 0 < t := ht ▸ inv_pos.2 u0
  generalize hq : p ^ (4 * N) = q
  obtain ⟨E', h_k_exists_3⟩ := exists_indep_zmod_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.exists_homomorphism_with_evaluation_property (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE h_k_exists_3
  generalize hc : (NNReal.sqrt q)⁻¹ = c
  have int_to_rat_coe : (c : ℝ) = t ^ 2 := by
    rw [← hc, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, ← hq, Nat.cast_pow, ht,
      show (p : ℝ) ^ (4 * N) = (((p : ℝ) ^ N) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      inv_pow]
  have e1 : (c : ℝ) ^ 2 * q = 1 := by
    rw [int_to_rat_coe, ht, ← hq, Nat.cast_pow, ← mul_inv_cancel₀ (pow_ne_zero 4 u0.ne')]
    ring
  have law := (isometry_preserves_norm_probabilistic_independence_bounds_3 φ hφ (span_of_finset_pairwise Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))).trans
    (isometry_preserves_norm_probabilistic_independence_bounds_3 ψ hψ _).symm
  simp only [flat_rep_sum_commutes, hx, hc,
    D.integral_invariant_under_composition (hγ _) (h_k_exists_3.one_2 _) (n := 2 * N) (hq.symm.trans (by ring))] at law
  obtain ⟨ν, _, Φ, rep⟩ := D.existence_of_flat_representative h_k_exists_3 (·) (fun j => γ j.1) fun j => hγ j.1
  have weighted_step_sum : ∀ k : ℕ, ∫ s, s ^ k ∂(D.combine_integrals γ E).measure_m_equals_opaque_constant = ∫ ω, (∑ j, (c : ℝ) * ω j) ^ k ∂ν := fun k => by
    rw [combine_integrals, law, step_function_structure_entropy_decomposition_determinant.Flat.integral_mul_equals_interval_integral_product
      (flat_rep_sum _ fun α => Φ.smul c (flat_rep_sum _ fun l => rep ⟨α, l⟩)) (F := (· ^ k)) (by fun_prop)]
    simp only [Fintype.sum_sigma, Finset.mul_sum]
  have main_result_diagonalization_polynomial_relations : ∀ (j : Σ _ : σ, Fin q) k, ∫ ω, ((c : ℝ) * ω j) ^ k ∂ν =
      (c : ℝ) ^ k * ∫ s, s ^ k ∂(D.convolution_decomposition_under_partition (γ j.1) (E j.1)).measure_m_equals_opaque_constant := fun j k => by
    rw [← D.measure_independent_of_character hγ j.1 (h_k_exists_3.one_2 j) (hE.one_2 j.1), step_function_structure_entropy_decomposition_determinant.Flat.integral_mul_equals_interval_integral_product (rep j) (F := (· ^ k))
      (by fun_prop), ← integral_const_mul]
    simp only [mul_pow]
  have key := D.moment_recurrence_inequality_quadratic_form_energy_orthogonality_3 (X := fun j (ω : _ → ℝ) => c * ω j) (fun j => (hγ j.1).smul c) h_k_exists_3
    (fun j => by rw [D.smul (hγ j.1) (h_k_exists_3.one_2 j) c]; exact Φ.smul c (rep j)) hp t0 m
  simp only [main_result_diagonalization_polynomial_relations, Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at key
  rw [← mul_assoc ((c : ℝ) ^ 2), e1, one_mul, ← mul_assoc ((c : ℝ) ^ (2 * m + 2)), show (c : ℝ) ^
    (2 * m + 2) * q = c ^ (2 * m) by linear_combination (c : ℝ) ^ (2 * m) * e1] at key
  simp only [weighted_step_sum, step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, Fintype.sum_sigma, ← Finset.mul_sum]
  refine key.trans_eq ?_
  rw [show t ^ 2 + t = (1 + t⁻¹) * c by
    rw [int_to_rat_coe, add_mul, one_mul, sq, ← mul_assoc, inv_mul_cancel₀ t0.ne', one_mul], mul_pow]
  ring
theorem moment_bound_simplified (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.combine_integrals γ E).measure_m_equals_opaque_constant ≤
    (2 * m + 1) * (p_adic_norm_formula (D.combine_integrals γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.combine_integrals γ E).measure_m_equals_opaque_constant) := by
  have ht : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have key : ∀ a b r : ℝ, (∀ N : ℕ, a ≤ (fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)) ((p : ℝ) ^ N)⁻¹) → a ≤ (2 * m + 1) * b := fun a b r h =>
    (ge_of_tendsto' (((by fun_prop : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)).tendsto 0).comp ht) h).trans_eq (by simp [hm])
  exact (key _ _ _ fun N => D.moment_inequality_with_parameter hγ hE hp m N rfl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.sum_squared_coefficients_bound hγ hE)
      (integral_nonneg fun s => (even_two_mul m).pow_nonneg s)) (by positivity))
theorem subgaussian_moment_bound_for_field_element_sum (hp : 3 ≤ p) : subgaussian_moment_bound (D.combine_integrals γ E) := fun k => ⟨D.polynomial_integrable_quadratic_form_energy_orthogonality hγ hE _, by
  induction k with
  | zero => simp [(step_function_structure_entropy_decomposition_determinant.marginal_total_mass (D.combine_integrals γ E)).trans W.mass]
  | succ k ih =>
    rcases k with _ | k
    · simp [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral]
    refine (D.moment_bound_simplified hγ hE hp k.succ_ne_zero).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)).trans_eq ?_
    rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_two]
    push_cast
    ring⟩
end dense_data_structure

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
