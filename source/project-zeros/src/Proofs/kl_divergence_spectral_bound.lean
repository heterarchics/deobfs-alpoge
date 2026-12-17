module

public import Proofs.spectral_inner_product

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence.Spec
open normed_smul_metric_space katet_metric_space full_equivalence_data lp2_nonneg_cone_analysis
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : full_equivalence_data a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem lower_bound_times_p : lo ≤ p * lo :=
  le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)

theorem inverse_is_measurable : is_admissible_packing S.n fun x => x⁻¹ := by
  refine .bounded_lp2_nonneg_algebraic_closure measurable_inv lo⁻¹ ?_
  filter_upwards [S.supp] with x hx
  exact ⟨inv_nonneg.2 (hlo.trans_le hx.1).le, inv_anti₀ hlo hx.1⟩

theorem kl_divergence_lower_bound {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : is_admissible_packing S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    cross_ratio_def X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (f_zero_distance X (S.J.I ψ) - f_zero_distance (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2
      ≤ (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have height_of_finite_family_nonneg := hlo.trans_le ht.1
  set c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp [c, (mul_pos hp height_of_finite_family_nonneg).le]
  have existence_special_eigenvector : (p * t)⁻¹ * p = t⁻¹ := by field_simp
  have truncated_a_prime := (measure_property_holds (n := S.n) (p := p) t).smul c
  have local_coefficient := inverse_is_measurable S hlo
  have auxiliary_degree_bound_local_embedding_approximation := local_coefficient.comp_2 truncated_a_prime (by
    filter_upwards [S.supp] with x hx
    have hx0 := hlo.trans_le hx.1
    simp only [hc, nat_cast_shift]
    split_ifs with h
    · rw [existence_special_eigenvector]; exact inv_anti₀ hx0 h
    · rw [mul_one]; exact inv_anti₀ hx0 (hx.2.trans (by nlinarith [ht.1])))
  obtain ⟨D, hD⟩ : Le (S.J.I fun x => c * nat_cast_shift p t x) X := by
    refine ((S.upper t ht.1).smul c).congr
      (equiv_symm_inner_product_convergence (S.J.equivariant_smul_preserves_equivariance c (measure_property_holds t) truncated_a_prime (.of_forall fun _ => rfl))) ?_
    simpa only [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, c, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3,
      inv_mul_cancel₀ (by simp [mul_pos hp height_of_finite_family_nonneg] : (p * t).toNNReal ≠ 0)] using eqv_is_reflexive X
  have key := angle_bound_inequality hD (S.J.integral_additivity_integral_properties truncated_a_prime auxiliary_degree_bound_local_embedding_approximation local_coefficient (.of_forall fun x => by ring)) (S.base local_coefficient).symm
    (S.J.compat truncated_a_prime hψ) (S.base hψ).symm (S.J.compat local_coefficient hψ)
  rw [S.J.inner_product_form auxiliary_degree_bound_local_embedding_approximation hψ] at key
  have hI := integral_mono_ae (auxiliary_degree_bound_local_embedding_approximation.mul_integrable hψ) (hψ.smooth_function_integrable.const_mul ((lo ^ 2)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h1, h2⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    refine mul_le_mul_of_nonneg_right ?_ hx0
    simp only [hc, nat_cast_shift, h2, ↓reduceIte]
    rw [existence_special_eigenvector, inv_sub_inv hx'.ne' height_of_finite_family_nonneg.ne', div_le_iff₀ (by positivity)]
    have h4 : 1 ≤ (lo ^ 2)⁻¹ * (x * t) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1, ht.1]
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ δ by linarith)])
  rw [integral_const_mul] at hI
  linarith

theorem le_relation_inverse_to_X : Le (S.J.I fun x => x⁻¹) X := by
  have local_coefficient := inverse_is_measurable S hlo
  have hF := local_bound_implies_nonpos (lower_bound_times_p hlo) one_pos S.supp
    (fun φ => cross_ratio_def X (S.J.I fun x => x⁻¹) (S.J.I φ) -
      (f_zero_distance X (S.J.I φ) - f_zero_distance (S.J.I fun x => x⁻¹) (S.J.I φ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.integral_additivity_integral_properties hφ hψ hχ (.of_forall h)
      linarith [subadditivity_of_measure_bounded_linear_combination_extremality hs X (S.J.I fun x => x⁻¹), inner_decomposition hs (S.base hφ) (S.base hψ),
        inner_decomposition hs (S.J.compat hφ local_coefficient) (S.J.compat hψ local_coefficient)])
    (fun δ _ t ht φ hφ hs => kl_divergence_lower_bound S hlo ht hφ hs) local_coefficient
  beta_reduce at hF
  exact le_of_measure_bound (S.base local_coefficient) (by linarith)

omit hlo in
theorem scaled_integral_inequality_spectral_measure_bounds_3 {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : all_four_evals_vanish X W)
    (h : all_four_evals_vanish (S.J.I (nat_cast_shift p s)) W) :
    s * f_zero_distance X W ≤ f_zero_distance (S.J.I (nat_cast_shift p s)) W := by
  have := (S.lower s hs).monotone_bounded_linear_combination_extremality (le_smul_left hX _) h
  rwa [inner_smul_left_inner_product_convergence, Real.coe_toNNReal _ h0] at this

theorem kl_divergence_upper_bound {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ}
    (hψ : is_admissible_packing S.n ψ) (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    f_zero_distance X (S.J.I ψ) - f_zero_distance (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hs0 : lo / 2 < t - δ := by linarith [ht.1, hδ.2]
  have truncated_a_prime := measure_property_holds (n := S.n) (p := p) (t - δ)
  have local_coefficient := inverse_is_measurable S hlo
  have h1 := scaled_integral_inequality_spectral_measure_bounds_3 S (by linarith) (by linarith [ht.2, hδ.1])
    (S.base hψ).symm (S.J.compat truncated_a_prime hψ)
  have e1 : ∫ x, nat_cast_shift p (t - δ) x * ψ x ∂S.n = ∫ x, ψ x ∂S.n := integral_congr_ae (by
    filter_upwards [hs] with x hx
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    · simp [nat_cast_shift, not_le.2 (hx h).1])
  rw [S.J.inner_product_form truncated_a_prime hψ, e1] at h1
  have h2 := (le_inv_mul_iff₀ (by linarith)).2 h1
  have hI := integral_mono_ae ((hψ.smooth_function_integrable.const_mul (t - δ)⁻¹).sub (local_coefficient.mul_integrable hψ))
    (hψ.smooth_function_integrable.const_mul ((lo / 2 * lo)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h3, h4⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    rw [Pi.sub_apply, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx0
    rw [inv_sub_inv (by linarith) hx'.ne', div_le_iff₀ (by nlinarith)]
    have h5 : 1 ≤ (lo / 2 * lo)⁻¹ * ((t - δ) * x) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1]
    nlinarith [mul_le_mul_of_nonneg_left h5 hδ.1.le])
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (hψ.smooth_function_integrable.const_mul _) (local_coefficient.mul_integrable hψ), integral_const_mul,
    integral_const_mul] at hI
  rw [S.J.inner_product_form local_coefficient hψ]
  linarith

theorem equiv_relation_inverse_to_X : Eqv (S.J.I fun x => x⁻¹) X := by
  have local_coefficient := inverse_is_measurable S hlo
  have h2 : (0 : ℝ) < lo / 2 := by linarith
  have truncated_a_prime := measure_property_holds (n := S.n) (p := p) (lo / 2)
  obtain ⟨O, hO⟩ := le_relation_inverse_to_X S hlo
  have hF := local_bound_implies_nonpos (lower_bound_times_p hlo) h2 S.supp
    (fun φ => f_zero_distance X (S.J.I φ) - f_zero_distance (S.J.I fun x => x⁻¹) (S.J.I φ))
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.integral_additivity_integral_properties hφ hψ hχ (.of_forall h)
      linarith [inner_decomposition hs (S.base hφ) (S.base hψ),
        inner_decomposition hs (S.J.compat hφ local_coefficient) (S.J.compat hψ local_coefficient)])
    (fun δ hδ t ht φ hφ hs => kl_divergence_upper_bound S hlo hδ ht hφ hs) truncated_a_prime
  beta_reduce at hF
  have h_bound_42 := S.J.compat local_coefficient truncated_a_prime
  have h_intro_var_15 := hO.sub_left_in h_bound_42 (S.base truncated_a_prime).symm
  have phi_x_integral := implies_right hO
  have h1 := scaled_integral_inequality_spectral_measure_bounds_3 S h2.le (by linarith [lower_bound_times_p (p := p) hlo]) phi_x_integral h_intro_var_15.symm
  have h4 : f_zero_distance X O ≤ 0 := by nlinarith [hO.f_zero_distance h_bound_42 h_intro_var_15, inner_product_symmetry_inner_product_convergence (S.J.I (nat_cast_shift p (lo / 2))) O]
  refine eqv_from_nonneg_inner_bound (S.base local_coefficient) ?_
  linarith [hO.f_zero_distance (S.base local_coefficient) phi_x_integral.symm, hO.f_zero_distance (reflexive_bounded_linear_combination_extremality (S.J.I fun x => x⁻¹)) hO.1.symm,
    hO.f_zero_distance hO.1 (reflexive_bounded_linear_combination_extremality O),
    hO.1.nonneg_bounded_linear_combination_extremality, inner_product_symmetry_inner_product_convergence (S.J.I fun x => x⁻¹) X, inner_product_symmetry_inner_product_convergence O (S.J.I fun x => x⁻¹), inner_product_symmetry_inner_product_convergence O X]

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence.Spec
