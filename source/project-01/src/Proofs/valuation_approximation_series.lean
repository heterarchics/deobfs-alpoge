module
public import Proofs.algebraic_independence_affine_transform

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (w : HeightOneSpectrum (𝓞 L))
  (R : Subring K) (τ : R →+* MvPowerSeries (Fin g) L) (h_valuation_8 : Valuation K ℤᵐ⁰)
  (h_val_approx : ∀ r : R, h_valuation_8 (r : K) = holds_valuation_approximation_3 (w.valuation L) (τ r))

include h_val_approx in
theorem valuation_extension_on_integral_elements (hR : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R)
    (div_mul_cancel_2 : ∀ (c : L) (h : algebraMap L K c ∈ R), w.valuation L c ≤ 1 → τ ⟨_, h⟩ = MvPowerSeries.C c) (c : L) :
    h_valuation_8 (algebraMap L K c) = w.valuation L c := by
  have hint : ∀ c, w.valuation L c ≤ 1 → h_valuation_8 (algebraMap L K c) = w.valuation L c := by
    intro c hc
    have h1 : valuation_max_attained_valuation_power_series_derivations (w.valuation L) (MvPowerSeries.C c : MvPowerSeries (Fin g) L) (w.valuation L c) := by
      simpa using valuation_mul_const (valuation_one_of_one (v := w.valuation L) (g := g)) c
    have := h_val_approx ⟨_, hR c hc⟩
    rw [div_mul_cancel_2 c _ hc, h1.valuation_exponent_eq] at this
    exact this
  by_cases hc : w.valuation L c ≤ 1
  · exact hint c hc
  · have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hinv : w.valuation L c⁻¹ ≤ 1 := ((Valuation.one_lt_val_iff _ hc0).1 (lt_of_not_ge hc)).le
    have := hint c⁻¹ hinv
    rw [map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

variable {q : ℤᵐ⁰} (hq : q < 1) (h_mid : ∀ r, coeff_bounded_by_q_pow (w.valuation L) q (τ r))

include h_val_approx hq h_mid in
theorem valuation_surjectivity_onto_fraction_ring [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (complex_sign_to_zmod2 : ∀ c : L, h_valuation_8 (algebraMap L K c) = w.valuation L c) (x : K) :
    ∃ c : L, h_valuation_8 x = h_valuation_8 (algebraMap L K c) := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨α, hα⟩ := (valuation_exponent_valid hq (h_mid r)).2
  have hG := valuation_exponent_valid hq (h_mid s)
  obtain ⟨β, hβ⟩ := hG.2
  refine ⟨MvPowerSeries.coeff α (τ r) / MvPowerSeries.coeff β (τ s), ?_⟩
  rw [map_div₀ (algebraMap L K), map_div₀ h_valuation_8, map_div₀ h_valuation_8, complex_sign_to_zmod2, complex_sign_to_zmod2, hα, hβ]
  exact congrArg₂ (· / ·) (h_val_approx r) (h_val_approx s)

def truncation_of_multivariate_power_series (N : ℕ) (H : MvPowerSeries (Fin g) L) : MvPolynomial (Fin g) L :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)).filter (fun α => α.degree < N),
    MvPolynomial.monomial α (MvPowerSeries.coeff α H)

omit [NumberField L] in
theorem truncation_coefficient_formula_valuation_power_series_derivations (N : ℕ) (H : MvPowerSeries (Fin g) L) (α : Fin g →₀ ℕ) :
    (truncation_of_multivariate_power_series N H).coeff α = if α.degree < N then MvPowerSeries.coeff α H else 0 := by
  classical
  simp only [truncation_of_multivariate_power_series, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : α.degree < N
  · have hmem : α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N) := by
      rw [Finset.mem_Iic, Finsupp.le_def]
      intro j
      have : α j ≤ α.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa using (this.trans hd.le)
    simp [hd, hmem]
  · simp [hd]

include h_val_approx in
theorem approximation_property_of_valuation (T : Fin g → K) {π : L} (hπ : π ≠ 0)
    (complex_sign_to_zmod2 : ∀ c : L, h_valuation_8 (algebraMap L K c) = w.valuation L c)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    (P : MvPolynomial (Fin g) L) :
    valuation_max_attained_valuation_power_series_derivations (w.valuation L) (P : MvPowerSeries (Fin g) L) (h_valuation_8 (MvPolynomial.aeval T P)) := by
  obtain ⟨k₀, hk⟩ := hS P
  obtain ⟨z, z_in_closed_ball, h_z_exists⟩ := hk k₀ le_rfl
  obtain ⟨a, ha⟩ := valuation_polynomial_approximable (w.valuation L) P
  have h := h_val_approx z
  rw [z_in_closed_ball, h_z_exists, (valuation_mul_const ha _).valuation_exponent_eq, map_mul, complex_sign_to_zmod2] at h
  have kernel_nonzero : w.valuation L (π ^ k₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  rwa [mul_left_cancel₀ kernel_nonzero h]

include h_val_approx hq h_mid in
theorem lattice_shift_surjection [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (complex_sign_to_zmod2 : ∀ c : L, h_valuation_8 (algebraMap L K c) = w.valuation L c) (T : Fin g → K)
    (height_one_integral_cond : ∀ P : MvPolynomial (Fin g) L,
      valuation_max_attained_valuation_power_series_derivations (w.valuation L) (P : MvPowerSeries (Fin g) L) (h_valuation_8 (MvPolynomial.aeval T P)))
    {π : L} (hπ : π ≠ 0)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    {x : K} (hx : h_valuation_8 x ≤ 1) :
    ∃ (B A : MvPolynomial (Fin g) L) (b : L), b ≠ 0 ∧ h_valuation_8 (MvPolynomial.aeval T B) = w.valuation L b ∧
      h_valuation_8 (MvPolynomial.aeval T A) ≤ w.valuation L b ∧
      h_valuation_8 (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) < w.valuation L b := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [show algebraMap R K r = (r : K) from rfl, show algebraMap R K s = (s : K) from rfl] at hx ⊢
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : (s : K) ≠ 0 := by simpa using hs0
  have hF := valuation_exponent_valid hq (h_mid r)
  have hG := valuation_exponent_valid hq (h_mid s)
  have hbv : holds_valuation_approximation_3 (w.valuation L) (τ s) ≠ 0 := fun h => hinj s hs0 (hG.lift_eq_zero_iff.1 h)
  obtain ⟨α₀, hα₀⟩ := hG.2
  have corollary_Q : MvPowerSeries.coeff α₀ (τ s) ≠ 0 := by
    intro h
    apply hbv
    rw [← hα₀, h, map_zero]
  have hrs : holds_valuation_approximation_3 (w.valuation L) (τ r) ≤ holds_valuation_approximation_3 (w.valuation L) (τ s) := by
    rw [map_div₀, h_val_approx r, h_val_approx s] at hx
    exact (div_le_one₀ (zero_lt_iff.2 hbv)).1 hx
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hbv)
  simp only [Units.val_mk0] at hN
  set bv := holds_valuation_approximation_3 (w.valuation L) (τ s)
  have h_j_bound_4 : ∀ H : MvPowerSeries (Fin g) L, coeff_bounded_by_q_pow (w.valuation L) q H → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (H - (truncation_of_multivariate_power_series N H : MvPowerSeries (Fin g) L))) < bv := by
    intro H hH α
    rw [map_sub, MvPolynomial.coeff_coe, truncation_coefficient_formula_valuation_power_series_derivations]
    split_ifs with hd
    · rw [sub_self, map_zero]
      exact zero_lt_iff.2 hbv
    · rw [sub_zero]
      exact (hH α).trans_lt ((pow_le_pow_right_of_le_one' hq.le (not_lt.1 hd)).trans_lt hN)
  have hle : ∀ (H : MvPowerSeries (Fin g) L) (a : ℤᵐ⁰), valuation_max_attained_valuation_power_series_derivations (w.valuation L) H a → a ≤ bv → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (truncation_of_multivariate_power_series N H : MvPowerSeries (Fin g) L)) ≤ bv := by
    intro H a ha hab α
    rw [MvPolynomial.coeff_coe, truncation_coefficient_formula_valuation_power_series_derivations]
    split_ifs
    · exact (ha.1 α).trans hab
    · rw [map_zero]
      exact zero_le'
  have b_le_g_sub_u := hle (τ s) bv hG le_rfl
  have h_single_le_sum := hle (τ r) _ hF hrs
  have degree_lt_n : α₀.degree < N := by
    by_contra h
    have := (h_mid s α₀).trans (pow_le_pow_right_of_le_one' hq.le (not_lt.1 h))
    rw [hα₀] at this
    exact absurd hN (not_lt.2 this)
  have hBmax : valuation_max_attained_valuation_power_series_derivations (w.valuation L) (truncation_of_multivariate_power_series N (τ s) : MvPowerSeries (Fin g) L) bv :=
    ⟨b_le_g_sub_u, α₀, by rw [MvPolynomial.coeff_coe, truncation_coefficient_formula_valuation_power_series_derivations, if_pos degree_lt_n, hα₀]⟩
  have b_witness : h_valuation_8 (MvPolynomial.aeval T (truncation_of_multivariate_power_series N (τ s))) = bv := (height_one_integral_cond _).unique_2 hBmax
  have h_aeval_bound : h_valuation_8 (MvPolynomial.aeval T (truncation_of_multivariate_power_series N (τ r))) ≤ bv := by
    obtain ⟨α, hα⟩ := (height_one_integral_cond (truncation_of_multivariate_power_series N (τ r))).2
    rw [← hα]
    exact h_single_le_sum α
  refine ⟨truncation_of_multivariate_power_series N (τ s), truncation_of_multivariate_power_series N (τ r), _, corollary_Q, b_witness.trans hα₀.symm, hα₀.symm ▸ h_aeval_bound, ?_⟩
  rw [hα₀]
  obtain ⟨beta_r_times_V_b1_eq_M1_c_minus_a, h_orthogonal_7⟩ := hS (truncation_of_multivariate_power_series N (τ s))
  obtain ⟨threshold_k, h_mul_le_mul_24⟩ := hS (truncation_of_multivariate_power_series N (τ r))
  obtain ⟨choose_good_lift, h_measure_bound_3, h_threshold⟩ := h_orthogonal_7 (max beta_r_times_V_b1_eq_M1_c_minus_a threshold_k) (le_max_left _ _)
  obtain ⟨one_point_measure_def, h_measure_bound_4, h_measure_bound_5⟩ := h_mul_le_mul_24 (max beta_r_times_V_b1_eq_M1_c_minus_a threshold_k) (le_max_right _ _)
  have hm0 : w.valuation L (π ^ max beta_r_times_V_b1_eq_M1_c_minus_a threshold_k) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  have log_height_division_bound : (s : K) * ((r : K) / s) = r := by field_simp
  have proper_subgroup_bound : ((choose_good_lift * r - one_point_measure_def * s : R) : K) = algebraMap L K (π ^ max beta_r_times_V_b1_eq_M1_c_minus_a threshold_k) * (s : K) *
      (MvPolynomial.aeval T (truncation_of_multivariate_power_series N (τ s)) * ((r : K) / s) - MvPolynomial.aeval T (truncation_of_multivariate_power_series N (τ r))) := by
    push_cast
    rw [h_measure_bound_3, h_measure_bound_4]
    simp only [map_pow]
    linear_combination (-(algebraMap L K π ^ max beta_r_times_V_b1_eq_M1_c_minus_a threshold_k * MvPolynomial.aeval T (truncation_of_multivariate_power_series N (τ s)))) * log_height_division_bound
  have h_tau_2 : τ (choose_good_lift * r - one_point_measure_def * s) = MvPowerSeries.C (π ^ max beta_r_times_V_b1_eq_M1_c_minus_a threshold_k) *
      ((truncation_of_multivariate_power_series N (τ s) : MvPowerSeries (Fin g) L) * τ r - (truncation_of_multivariate_power_series N (τ r) : MvPowerSeries (Fin g) L) * τ s) := by
    rw [map_sub, map_mul, map_mul, h_threshold, h_measure_bound_5]
    ring
  have h_place_height_2 : bv * bv ≠ 0 := mul_ne_zero hbv hbv
  have h_valuation_bound_22 : h_valuation_8 ((choose_good_lift * r - one_point_measure_def * s : R) : K) < w.valuation L (π ^ max beta_r_times_V_b1_eq_M1_c_minus_a threshold_k) * (bv * bv) := by
    obtain ⟨γ, hγ⟩ := (valuation_exponent_valid hq (h_mid (choose_good_lift * r - one_point_measure_def * s))).2
    rw [h_val_approx, ← hγ, h_tau_2, MvPowerSeries.coeff_C_mul, map_mul]
    refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.2 hm0)
    have fiber_product_construction : (truncation_of_multivariate_power_series N (τ s) : MvPowerSeries (Fin g) L) * τ r -
        (truncation_of_multivariate_power_series N (τ r) : MvPowerSeries (Fin g) L) * τ s =
        (truncation_of_multivariate_power_series N (τ s) : MvPowerSeries (Fin g) L) * (τ r - truncation_of_multivariate_power_series N (τ r)) -
          (truncation_of_multivariate_power_series N (τ r) : MvPowerSeries (Fin g) L) * (τ s - truncation_of_multivariate_power_series N (τ s)) := by ring
    rw [fiber_product_construction, map_sub]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ h_place_height_2 fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (b_le_g_sub_u p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (h_j_bound_4 _ (h_mid r) p.2) (zero_lt_iff.2 hbv))
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ h_place_height_2 fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (h_single_le_sum p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (h_j_bound_4 _ (h_mid s) p.2) (zero_lt_iff.2 hbv))
  rw [proper_subgroup_bound, map_mul, map_mul, complex_sign_to_zmod2, h_val_approx s] at h_valuation_bound_22
  by_contra independent_on_Z
  push_neg at independent_on_Z
  have := mul_le_mul' (le_refl (w.valuation L (π ^ max beta_r_times_V_b1_eq_M1_c_minus_a threshold_k) * bv)) independent_on_Z
  exact absurd h_valuation_bound_22 (not_lt.2 (by rw [← mul_assoc]; exact this))

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
