module
public import Proofs.cone_height_bounds
public import Proofs.schmidt_subspace_height_bound_3

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Height MvPolynomial IsDedekindDomain Module

public theorem prime_aware_power_sum_inversion_public : prime_aware_power_sum_inversion := by
  classical
  intro d g ι _
  obtain ⟨D₀, h_j_bound_4⟩ := existence_bounded_polynomials_nonvanishing d g ι
  set k : ℕ := Fintype.card ι with hk
  set c : ℝ := d + 1 with hc
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log c with hβ
  have hc1 : 1 ≤ c := by rw [hc]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have imaginary_part_inequality : 1 ≤ a := one_le_pow₀ (by linarith [(Nat.cast_nonneg D₀ : (0 : ℝ) ≤ D₀)])
  have beta_ne_zero : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg D₀ : (0 : ℝ) ≤ D₀)])
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  have log_nonneg_7 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  set natural_params_struct : ℝ := (k + 1) * a * (β + 2 + D₀) + g + Real.log k + 1 with cf_result
  have g_plus_two_le_error : (g : ℝ) ≤ natural_params_struct := by
    have : 0 ≤ (k + 1) * a * (β + 2 + D₀) := by positivity
    linarith
  refine ⟨natural_params_struct, fun L _ _ hL ω S h_orthogonal_nilpotent hint hprim => ?_⟩
  set n : ℝ := (finrank ℚ L : ℝ) with hn
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := Nat.cast_nonneg _
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hswap : ∀ y : L, logHeight ![(1 : L), y] = logHeight₁ y := fun y => by
    rw [logHeight_swap, logHeight₁_eq_logHeight]
  simp only [hswap]
  set T : ℝ := ∑ f, logHeight₁ (ω f) with hT
  have valuation_subring_integral : 0 ≤ T := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have valuation_compat_3 : 0 ≤ natural_params_struct := by positivity
  let ω' : ι → 𝓞 L := fun f => ⟨ω f, hint f⟩
  have algebra_map_omega_eq : ∀ f, algebraMap (𝓞 L) L (ω' f) = ω f := fun _ => rfl
  rcases S.eq_empty_or_nonempty with rfl | hS
  ·
    obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp h_orthogonal_nilpotent
    have hf₀' : ω f₀ ≠ 0 := by simpa using hf₀
    let A : ι → L := Pi.single f₀ (ω f₀ ^ g)⁻¹
    refine ⟨A, ?_, by simp, fun f => ?_⟩
    · rw [Fintype.sum_eq_single f₀ (fun f hf => by simp [A, hf])]
      simpa [A] using inv_mul_cancel₀ (pow_ne_zero g hf₀')
    · have hA : logHeight₁ (A f) ≤ g * T := by
        by_cases hf : f = f₀
        · subst hf
          rw [show A f = (ω f ^ g)⁻¹ by simp [A], logHeight₁_inv, logHeight₁_pow]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ _))
            (Nat.cast_nonneg g)
        · rw [show A f = 0 by simp [A, hf], logHeight₁_zero]
          positivity
      simp only [Finset.sum_empty, zero_add, mul_one]
      have h1 : (g : ℝ) * T ≤ natural_params_struct * T := mul_le_mul_of_nonneg_right g_plus_two_le_error valuation_subring_integral
      have h2 : 0 ≤ natural_params_struct * Real.log |(discr L : ℝ)| := mul_nonneg valuation_compat_3 hδ
      have h3 : 0 ≤ natural_params_struct * n := mul_nonneg valuation_compat_3 quadratic_form_real_part_nonnegativity
      have h4 : natural_params_struct * (T + Real.log |(discr L : ℝ)| + n) =
          natural_params_struct * T + natural_params_struct * Real.log |(discr L : ℝ)| + natural_params_struct * n := by ring
      linarith
  have term_xpsxqt : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      ∃ f, ω' f ∉ w.asIdeal := by
    intro q hq w hw
    obtain ⟨f, hf⟩ := hprim q hq w hw
    refine ⟨f, ?_⟩
    rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L), algebra_map_omega_eq]
    exact hf
  have key : ∀ q ∈ S, ∃ Φ : ι → MvPolynomial ι ℤ, (∀ f, (Φ f).totalDegree ≤ D₀) ∧
      (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ c) ∧
      ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∑ f, aeval ω' (Φ f) * ω' f ^ g ∉ w.asIdeal := by
    intro q hq
    by_cases h_fourth_component_4 : (q : ℕ) ≤ d
    · obtain ⟨Φ, h1, h2, h3⟩ := h_j_bound_4 L hL ω' q q.prop h_fourth_component_4 (term_xpsxqt q hq)
      exact ⟨Φ, h1, fun f m => (h2 f m).trans hc1, h3⟩
    · obtain ⟨l, hl, hw⟩ :=
        schmidt_existence d g ι L hL ω' q q.prop (not_le.mp h_fourth_component_4) (term_xpsxqt q hq)
      refine ⟨fun f => MvPolynomial.C (l f : ℤ),
        fun f => by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, fun f m => ?_,
        fun w hqw => by simpa using hw w hqw⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · rw [hc]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have : (l f : ℝ) ≤ d := by exact_mod_cast hl f
        linarith
      · simp only [Int.cast_zero, abs_zero]
        linarith
  choose! key_choice coeff_total_degree_bound forall_degree_cond continuous_within_at using key
  obtain ⟨e, he1, he0, chinese_remainder_extra⟩ := chinese_remainder_exponent S
  set Φ : ι → MvPolynomial ι ℤ := fun f => ∑ q ∈ S, MvPolynomial.C (e q) * key_choice q f with hΦ
  set B : ι → 𝓞 L := fun f => aeval ω' (Φ f) with hB
  set x : 𝓞 L := ∑ f, B f * ω' f ^ g with hx
  set X : Nat.Primes → 𝓞 L := fun q => ∑ f, aeval ω' (key_choice q f) * ω' f ^ g with hX
  have x_eq_phi_zero : x = ∑ q ∈ S, (e q : 𝓞 L) * X q := by
    simp only [hx, hB, hΦ, hX, map_sum, map_mul, MvPolynomial.aeval_C, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
    simp [mul_assoc]
  have hxw : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      x ∉ w.asIdeal := by
    intro q hq w hw vec_in_lifted_ideal
    apply continuous_within_at q hq w hw
    have hsplit : x = X q + ((e q - 1 : ℤ) : 𝓞 L) * X q + ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [x_eq_phi_zero, ← Finset.add_sum_erase S _ hq]
      push_cast
      ring
    have h_q_divides : ∀ z : ℤ, ((q : ℕ) : ℤ) ∣ z → (z : 𝓞 L) ∈ w.asIdeal := by
      rintro z ⟨t, rfl⟩
      push_cast
      exact w.asIdeal.mul_mem_right _ hw
    have h1 : ((e q - 1 : ℤ) : 𝓞 L) * X q ∈ w.asIdeal :=
      w.asIdeal.mul_mem_right _ (h_q_divides _ (he1 q hq))
    have h2 : ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p ∈ w.asIdeal :=
      w.asIdeal.sum_mem fun p hp => w.asIdeal.mul_mem_right _
        (h_q_divides _ (he0 p (Finset.mem_of_mem_erase hp) q hq (Finset.ne_of_mem_erase hp).symm))
    have h3 : X q = x - ((e q - 1 : ℤ) : 𝓞 L) * X q - ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [hsplit]
      ring
    show X q ∈ w.asIdeal
    rw [h3]
    exact w.asIdeal.sub_mem (w.asIdeal.sub_mem vec_in_lifted_ideal h1) h2
  obtain ⟨q₀, hq₀⟩ := hS
  obtain ⟨w₀, hw₀⟩ := exists_height_one_above_prime L q₀ q₀.prop
  have hx0 : x ≠ 0 := fun h => hxw q₀ hq₀ w₀ hw₀ (h ▸ w₀.asIdeal.zero_mem)
  set shifted_weierstrass_p_weierstrass_curve_parametrization : L := algebraMap (𝓞 L) L x with hxL
  have h_param_ne_zero : shifted_weierstrass_p_weierstrass_curve_parametrization ≠ 0 := by
    rw [hxL, ← map_zero (algebraMap (𝓞 L) L)]
    exact (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne hx0
  refine ⟨fun f => algebraMap (𝓞 L) L (B f) / shifted_weierstrass_p_weierstrass_curve_parametrization, ?_, ?_, fun f => ?_⟩
  · have hsum : ∑ f, algebraMap (𝓞 L) L (B f) / shifted_weierstrass_p_weierstrass_curve_parametrization * ω f ^ g = shifted_weierstrass_p_weierstrass_curve_parametrization / shifted_weierstrass_p_weierstrass_curve_parametrization := by
      rw [hxL, hx, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, algebra_map_omega_eq]
      ring
    rw [hsum, div_self h_param_ne_zero]
  · intro f q hq w hw
    have ratio_le_sum_cross : w.valuation L shifted_weierstrass_p_weierstrass_curve_parametrization = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (hxw q hq w hw)
    rw [map_div₀, ratio_le_sum_cross, div_one]
    exact w.valuation_le_one _
  set homogeneous_prime_annihilator : ℝ := ∏ p ∈ S, ((p : ℕ) : ℝ) with h_t_3
  set sq : ℝ := ∑ p ∈ S, Real.log ((p : ℕ) : ℝ) with hsq
  have hp1 : ∀ p : Nat.Primes, (1 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by
    exact_mod_cast p.prop.one_lt.le
  have prime_annihilator_eq : homogeneous_prime_annihilator = ((∏ p ∈ S, (p : ℕ) : ℕ) : ℝ) := by
    rw [h_t_3]
    push_cast
    rfl
  have h_divisibility_5 : 2 ^ S.card ≤ ∏ p ∈ S, (p : ℕ) :=
    Finset.pow_card_le_prod S _ 2 fun p _ => p.prop.two_le
  have h_one_le_annihilator : 1 ≤ homogeneous_prime_annihilator := by
    rw [prime_annihilator_eq]
    exact_mod_cast (Nat.one_le_two_pow).trans h_divisibility_5
  have h_log_eq_sq : Real.log homogeneous_prime_annihilator = sq := by
    rw [h_t_3, Real.log_prod]
    exact fun p _ => by linarith [hp1 p]
  have h_sqrt_pos : 0 ≤ sq := Finset.sum_nonneg fun p _ => Real.log_nonneg (hp1 p)
  have hcard : (S.card : ℝ) ≤ homogeneous_prime_annihilator := by
    rw [prime_annihilator_eq]
    exact_mod_cast (Nat.lt_two_pow_self).le.trans h_divisibility_5
  have total_coeff_degree : ∀ f, (Φ f).totalDegree ≤ D₀ := fun f => by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun q hq => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact coeff_total_degree_bound q hq f
  have hcoeff : ∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ homogeneous_prime_annihilator * homogeneous_prime_annihilator * c := fun f m => by
    have homogeneous_component_mul_of_homogeneous : (Φ f).coeff m = ∑ q ∈ S, e q * (key_choice q f).coeff m := by
      simp only [hΦ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    rw [homogeneous_component_mul_of_homogeneous]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have log_height_bound_2 : ∀ q ∈ S, |(e q : ℝ) * ((key_choice q f).coeff m : ℝ)| ≤ homogeneous_prime_annihilator * c := fun q hq => by
      rw [abs_mul]
      have he : |(e q : ℝ)| ≤ homogeneous_prime_annihilator := by
        rw [abs_of_nonneg (by exact_mod_cast (chinese_remainder_extra q hq).1), h_t_3]
        exact_mod_cast (chinese_remainder_extra q hq).2
      exact mul_le_mul he (forall_degree_cond q hq f m) (abs_nonneg _) (by linarith)
    refine (Finset.sum_le_sum log_height_bound_2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : 0 ≤ homogeneous_prime_annihilator * c := by positivity
    nlinarith
  have norm_inv_two_complex_le_one : 1 ≤ homogeneous_prime_annihilator * homogeneous_prime_annihilator * c := by
    have : 1 ≤ homogeneous_prime_annihilator * homogeneous_prime_annihilator := one_le_mul_of_one_le_of_one_le h_one_le_annihilator h_one_le_annihilator
    nlinarith
  set R : ℝ := a * (n * (k * Real.log (D₀ + 1) + Real.log (homogeneous_prime_annihilator * homogeneous_prime_annihilator * c)) + D₀ * T) with hR
  have h_m_bound : ∀ f, logHeight₁ (algebraMap (𝓞 L) L (B f)) ≤ R := fun f => by
    have aeval_homogeneous_scaling_independence_valuation : algebraMap (𝓞 L) L (B f) = aeval ω (Φ f) := by
      rw [hB, ← MvPolynomial.aeval_algebraMap_apply]
      rfl
    rw [aeval_homogeneous_scaling_independence_valuation]
    exact logHeight_aeval_univariate_bound ω (Φ f) D₀ (homogeneous_prime_annihilator * homogeneous_prime_annihilator * c) (total_coeff_degree f) (hcoeff f) norm_inv_two_complex_le_one
  have hxh : logHeight₁ shifted_weierstrass_p_weierstrass_curve_parametrization ≤ n * Real.log k + (k * R + g * T) := by
    have hxs : shifted_weierstrass_p_weierstrass_curve_parametrization = ∑ f, algebraMap (𝓞 L) L (B f) * ω f ^ g := by
      rw [hxL, hx, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, algebra_map_omega_eq]
    rw [hxs]
    refine (logHeight₁_sum_le _ _).trans ?_
    rw [totalWeight_eq_finrank, Finset.card_univ, ← hk, ← hn]
    gcongr
    refine (Finset.sum_le_sum fun f _ => (logHeight₁_mul_le _ _).trans
      (add_le_add (h_m_bound f) (logHeight₁_pow (ω f) g).le)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hk, nsmul_eq_mul,
      ← Finset.mul_sum]
  have h_remaining_12 : logHeight₁ (algebraMap (𝓞 L) L (B f) / shifted_weierstrass_p_weierstrass_curve_parametrization) ≤
      R + (n * Real.log k + (k * R + g * T)) := by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    exact add_le_add (h_m_bound f) hxh
  refine h_remaining_12.trans ?_
  rw [hR, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), h_log_eq_sq]
  have hA1 : (k + 1) * a * β + Real.log k ≤ natural_params_struct := by
    have : 0 ≤ (k + 1) * a * (2 + D₀) := by positivity
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have : (k + 1) * a * (β + 2 + D₀) = (k + 1) * a * β + (k + 1) * a * (2 + D₀) := by ring
    linarith
  have hA2 : 2 * (k + 1) * a ≤ natural_params_struct := by
    have : 0 ≤ (k + 1) * a * (β + D₀) := by positivity
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have : (k + 1) * a * (β + 2 + D₀) = 2 * (k + 1) * a + (k + 1) * a * (β + D₀) := by ring
    linarith
  have coeff_map_2 : (k + 1) * a * D₀ + g ≤ natural_params_struct := by
    have : 0 ≤ (k + 1) * a * (β + 2) := by positivity
    have : (k + 1) * a * (β + 2 + D₀) = (k + 1) * a * D₀ + (k + 1) * a * (β + 2) := by ring
    linarith
  have analytic_at_squared_norm : 0 ≤ n * sq := mul_nonneg quadratic_form_real_part_nonnegativity h_sqrt_pos
  calc _ = ((k + 1) * a * β + Real.log k) * n + (2 * (k + 1) * a) * (n * sq) +
        ((k + 1) * a * D₀ + g) * T := by rw [hβ]; ring
    _ ≤ natural_params_struct * n + natural_params_struct * (n * sq) + natural_params_struct * T := by
        gcongr
    _ ≤ natural_params_struct * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) := by
        have := mul_nonneg valuation_compat_3 hδ
        have : natural_params_struct * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) =
            natural_params_struct * n + natural_params_struct * (n * sq) + natural_params_struct * T + natural_params_struct * Real.log |(discr L : ℝ)| := by ring
        linarith

end bounded_height_framework_2.gaussian_theta_transformations
