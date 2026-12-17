module
public import Proofs.gaussian_theta_degree_bound
public import Proofs.height_degree_formula

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Height Module Polynomial

private lemma log_height_pair_eq_log_height_one_gaussian_theta_transformations_3 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]

private lemma log_height_one_field_extension {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have discrete_gaussian_lattice : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← discrete_gaussian_lattice, bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions.mul_height_degree, Real.log_pow]

private lemma log_norm_bounded_by_log_height {K : Type} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) : Real.log |(Algebra.norm ℚ x : ℝ)| ≤ logHeight₁ x := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, NumberField.logHeight₁_eq,
    Real.log_prod (fun w _ => pow_ne_zero _ ((_root_.map_ne_zero _).mpr hx))]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun w _ => ?_) hfin
  rw [Real.log_pow, Real.posLog_apply]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

private lemma logHeight1_int_eq_log_abs {m : ℤ} (hm : m ≠ 0) :
    logHeight₁ (m : ℚ) = Real.log |(m : ℝ)| := by
  rw [Rat.logHeight₁_eq_log_max]
  have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  simp only [Rat.num_intCast, Rat.den_intCast, max_eq_left h1]
  rw [Nat.cast_natAbs, Int.cast_abs]

private lemma logHeight1_norm_bound {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight₁ (Algebra.norm ℚ x) ≤ (2 * finrank ℚ K + 1) * logHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [logHeight₁_zero]
  obtain ⟨n, hn, hnle, hint⟩ := exists_nat_le_mulHeight₁ x
  have : NeZero n := ⟨hn⟩
  set N := finrank ℚ K
  set q := Algebra.norm ℚ x with hq_def
  have hq : q ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  let scaled_x_mem : 𝓞 K := ⟨(n : K) * x, hint⟩
  set m := Algebra.norm ℤ scaled_x_mem
  have hm : (m : ℚ) = (n : ℚ) ^ N * q := by
    have h1 : ((Algebra.norm ℤ scaled_x_mem : ℤ) : ℚ) = Algebra.norm ℚ ((n : K) * x) :=
      Algebra.coe_norm_int scaled_x_mem
    rw [h1, map_mul, show (n : K) = algebraMap ℚ K (n : ℚ) by simp, Algebra.norm_algebraMap]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm
    exact hq ((mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hn)))
  have hsplit : q = ((n : ℚ) ^ N)⁻¹ * (m : ℚ) := by
    rw [hm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hn)), one_mul]
  have h_abs_m_eq : |(m : ℝ)| = (n : ℝ) ^ N * |(q : ℝ)| := by
    have : (m : ℝ) = (n : ℝ) ^ N * (q : ℝ) := by exact_mod_cast hm
    rw [this, abs_mul, abs_of_pos (pow_pos hnpos _)]
  have q_ne_zero_x : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h_log_decomposition : Real.log |(m : ℝ)| = N * Real.log n + Real.log |(q : ℝ)| := by
    rw [h_abs_m_eq, Real.log_mul (pow_ne_zero _ hnpos.ne') (abs_ne_zero.mpr q_ne_zero_x), Real.log_pow]
  have log_le_log_height : Real.log n ≤ logHeight₁ x :=
    Real.log_le_log hnpos hnle
  have hq' : Real.log |(q : ℝ)| ≤ logHeight₁ x := log_norm_bounded_by_log_height hx
  have h0 : 0 ≤ logHeight₁ x := zero_le_logHeight₁ x
  calc logHeight₁ q ≤ logHeight₁ (((n : ℚ) ^ N)⁻¹) + logHeight₁ (m : ℚ) := by
        rw [hsplit]; exact logHeight₁_mul_le _ _
    _ = N * Real.log n + (N * Real.log n + Real.log |(q : ℝ)|) := by
        rw [logHeight₁_inv, logHeight₁_pow, Rat.logHeight₁_natCast, logHeight1_int_eq_log_abs hm0, h_log_decomposition]
    _ ≤ (2 * N + 1) * logHeight₁ x := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left log_le_log_height hN]

private def derivative_coeff_bound_gaussian_theta_transformations (d : ℕ) (C : ℝ) : ℝ :=
  (d + 1) * (d * (C + Real.log (d + 1)) + d) + d * Real.log (d + 1)

private lemma derivative_minpoly_height_bound {K : Type} [Field K] [NumberField K] {d : ℕ}
    (hd : finrank ℚ K ≤ d) {C : ℝ} (hC : 0 ≤ C) (θ : K)
    (hcoeff : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ C * (logHeight₁ θ + 1)) :
    logHeight₁ (aeval θ (derivative (minpoly ℚ θ))) ≤
      derivative_coeff_bound_gaussian_theta_transformations d C * (logHeight₁ θ + 1) := by
  set p := minpoly ℚ θ
  set h := logHeight₁ θ
  have h0 : 0 ≤ h := zero_le_logHeight₁ θ
  have total_coeff_degree : p.natDegree ≤ d := (minpoly.natDegree_le θ).trans hd
  have h_deriv_degree_le : p.derivative.natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
  set s := Finset.range (p.derivative.natDegree + 1)
  have hs : s.card ≤ d + 1 := by simp only [s, Finset.card_range]; omega
  have hs1 : 1 ≤ s.card := by simp [s]
  have h_log_nonneg_12 : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
  have h_log_card_bound_3 : Real.log s.card ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hs1) (by exact_mod_cast hs)
  have hdR : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast hd
  have log_height_bound_2 : ∀ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
    intro k hk
    have hk' : k ≤ d := by simp only [s, Finset.mem_range] at hk; omega
    have h_k_le_d : (k : ℝ) ≤ d := by exact_mod_cast hk'
    have hc : logHeight₁ (p.derivative.coeff k) ≤ C * (h + 1) + Real.log (d + 1) := by
      rw [coeff_derivative]
      have logHeight_nat_bound : logHeight₁ ((k : ℚ) + 1) = Real.log ((k : ℝ) + 1) := by
        have := Rat.logHeight₁_natCast (k + 1)
        push_cast at this
        exact this
      calc logHeight₁ (p.coeff (k + 1) * ((k : ℚ) + 1))
          ≤ logHeight₁ (p.coeff (k + 1)) + logHeight₁ ((k : ℚ) + 1) := logHeight₁_mul_le _ _
        _ ≤ C * (h + 1) + Real.log (d + 1) := by
          rw [logHeight_nat_bound]
          gcongr
          exact hcoeff _
    have hc0 : 0 ≤ logHeight₁ (p.derivative.coeff k) := zero_le_logHeight₁ _
    rw [Algebra.smul_def]
    calc logHeight₁ (algebraMap ℚ K (p.derivative.coeff k) * θ ^ k)
        ≤ logHeight₁ (algebraMap ℚ K (p.derivative.coeff k)) + logHeight₁ (θ ^ k) :=
          logHeight₁_mul_le _ _
      _ = finrank ℚ K * logHeight₁ (p.derivative.coeff k) + k * h := by
          rw [log_height_one_field_extension, logHeight₁_pow]
      _ ≤ d * (C * (h + 1) + Real.log (d + 1)) + d * h := by
          gcongr
      _ ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
          have moller_character_formula : (0 : ℝ) ≤ d := d.cast_nonneg
          nlinarith [mul_nonneg moller_character_formula h_log_nonneg_12, mul_nonneg (mul_nonneg moller_character_formula h_log_nonneg_12) h0]
  have hsum : ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      s.card * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
    have := Finset.sum_le_card_nsmul s _ _ log_height_bound_2
    simpa [nsmul_eq_mul] using this
  have hB0 : 0 ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by positivity
  calc logHeight₁ (aeval θ p.derivative)
      = logHeight₁ (∑ k ∈ s, p.derivative.coeff k • θ ^ k) := by rw [aeval_eq_sum_range]
    _ ≤ totalWeight K * Real.log s.card + ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) :=
        logHeight₁_sum_le _ _
    _ ≤ d * Real.log (d + 1) + (d + 1) * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
        rw [totalWeight_eq_finrank]
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB0)
    _ ≤ derivative_coeff_bound_gaussian_theta_transformations d C * (h + 1) := by
        unfold derivative_coeff_bound_gaussian_theta_transformations
        have moller_character_formula : (0 : ℝ) ≤ d := d.cast_nonneg
        nlinarith [mul_nonneg (mul_nonneg moller_character_formula h_log_nonneg_12) h0]

private lemma logHeight1_from_projective_height {F : Type} [Field F] [NumberField F] {x : F} {Q : ℝ}
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ Q) : logHeight₁ x ≤ finrank ℚ F * Q := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [log_height_pair_eq_log_height_one_gaussian_theta_transformations_3, div_le_iff₀ hF] at hx
  linarith

private lemma tower_degree_bounds (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] :
    finrank ℚ L ≤ finrank ℚ L' ∧ finrank L L' ≤ finrank ℚ L' := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have h_finrank_pos_4 : 0 < finrank ℚ L := Module.finrank_pos
  have finrank_pos_11 : 0 < finrank L L' := Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ L L']
  exact ⟨Nat.le_mul_of_pos_right _ finrank_pos_11, Nat.le_mul_of_pos_left _ h_finrank_pos_4⟩

private lemma norm_logHeight_bound_tower {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    (finrank L L' : ℝ) * logHeight₁ x ≤ d * Q := by
  have finrank_mul : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  calc (finrank L L' : ℝ) * logHeight₁ x ≤ finrank L L' * (finrank ℚ L * Q) := by
        gcongr; exact logHeight1_from_projective_height hx
    _ = finrank ℚ L' * Q := by rw [← finrank_mul]; ring
    _ ≤ d * Q := by gcongr

private lemma cone_element_nonvanishing_height_bound {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {g a d : ℕ} {C Q : ℝ} (hd : finrank ℚ L' ≤ d)
    (hQ : 0 ≤ Q) (E : cone_data_bundle 𝒞 L L') {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hE : E.moment_condition g t y)
    (h_log_height_bound_5 : logHeight ![(1 : L), E.coefficient_true_branch] / finrank ℚ L ≤ Q)
    (hG : logHeight ![(1 : L'), E.G] / finrank ℚ L' ≤ Q)
    (hcoeff : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ E.coefficient_true_branch).coeff k] ≤
      C * (logHeight ![(1 : L), E.coefficient_true_branch] + 1)) :
    E.norm_derivative_power g a ≠ 0 ∧ logHeight₁ (E.norm_derivative_power g a) ≤
      g * a * ((2 * d + 1) *
        (derivative_coeff_bound_gaussian_theta_transformations d (max C 0) * d * (Q + 1) + d * Q)) := by
  set B := derivative_coeff_bound_gaussian_theta_transformations d (max C 0)
  obtain ⟨tower_degree_lower_bound, hrd⟩ := tower_degree_bounds L L'
  have hB0 : 0 ≤ B := by
    have := le_max_right C 0
    have h_log_nonneg_12 : 0 ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    simp only [B, derivative_coeff_bound_gaussian_theta_transformations]
    positivity
  have h_log_height_coeff : ∀ k, logHeight₁ ((minpoly ℚ E.coefficient_true_branch).coeff k) ≤
      max C 0 * (logHeight₁ E.coefficient_true_branch + 1) := by
    intro k
    have h1 := hcoeff k
    rw [log_height_pair_eq_log_height_one_gaussian_theta_transformations_3, log_height_pair_eq_log_height_one_gaussian_theta_transformations_3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [zero_le_logHeight₁ E.coefficient_true_branch]))
  have hc := derivative_minpoly_height_bound (tower_degree_lower_bound.trans hd) (le_max_right _ _) E.coefficient_true_branch h_log_height_coeff
  set c := aeval E.coefficient_true_branch (derivative (minpoly ℚ E.coefficient_true_branch)) with h_c_def_4
  have hc0 : c ≠ 0 := (Algebra.IsSeparable.isSeparable ℚ E.coefficient_true_branch).aeval_derivative_ne_zero
    (minpoly.aeval ℚ E.coefficient_true_branch)
  have h_c_times_e_ne_zero : algebraMap L L' c * E.G ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hc0) hE.2.2.2.1
  refine ⟨pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr h_c_times_e_ne_zero), ?_⟩
  unfold cone_data_bundle.norm_derivative_power
  rw [← h_c_def_4, logHeight₁_pow]
  have hnorm := logHeight1_norm_bound (algebraMap L L' c * E.G)
  have hmul := logHeight₁_mul_le (algebraMap L L' c) E.G
  rw [log_height_one_field_extension] at hmul
  have finrank_mul : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  have finrank_le_d : (finrank L L' : ℝ) ≤ d := by exact_mod_cast hrd.trans hd
  have log_height_from_proj := logHeight1_from_projective_height h_log_height_bound_5
  have hrc : (finrank L L' : ℝ) * logHeight₁ c ≤ B * d * (Q + 1) := by
    calc (finrank L L' : ℝ) * logHeight₁ c
        ≤ finrank L L' * (B * (finrank ℚ L * Q + 1)) := by
          gcongr
          exact hc.trans (by gcongr)
      _ = B * (finrank ℚ L' * Q + finrank L L') := by rw [← finrank_mul]; ring
      _ ≤ B * (d * Q + d) := by gcongr
      _ = B * d * (Q + 1) := by ring
  have h_log_height_bound_17 : logHeight₁ E.G ≤ d * Q := (logHeight1_from_projective_height hG).trans (by gcongr)
  have hinner : logHeight₁ (algebraMap L L' c * E.G) ≤ B * d * (Q + 1) + d * Q := by linarith
  have h_log_height_bound_15 : logHeight₁ (Algebra.norm ℚ (algebraMap L L' c * E.G)) ≤
      (2 * d + 1) * (B * d * (Q + 1) + d * Q) :=
    hnorm.trans (mul_le_mul (by linarith) hinner (zero_le_logHeight₁ _) (by positivity))
  push_cast
  exact mul_le_mul_of_nonneg_left h_log_height_bound_15 (by positivity)

private lemma norm_algebraMap_nonzero_height_bound {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx0 : x ≠ 0) (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    Algebra.norm ℚ (algebraMap L L' x) ≠ 0 ∧
      logHeight₁ (Algebra.norm ℚ (algebraMap L L' x)) ≤ (2 * d + 1) * (d * Q) := by
  refine ⟨Algebra.norm_ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr hx0), ?_⟩
  have h1 := logHeight1_norm_bound (algebraMap L L' x)
  rw [log_height_one_field_extension] at h1
  have h3 := norm_logHeight_bound_tower hd hQ hx
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  exact h1.trans (mul_le_mul (by linarith) h3 (by positivity) (by positivity))

private lemma integer_toNat_real_bound {w : ℤ} {a e g k : ℕ} (hw : w = a * ((e : ℤ) - g * k) + 1) :
    (((-w).toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 ∧ ((w.toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 := by
  have h1 : (0 : ℤ) ≤ a * (g * k) := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  have hu : (((-w).toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  have ratio_le_sum_cross : ((w.toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  exact ⟨by exact_mod_cast hu, by exact_mod_cast ratio_le_sum_cross⟩

private lemma combined_real_inequality {a a' g e k d B Q T bounded_mv_polynomial_norm u v : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hg : 0 ≤ g) (he : 0 ≤ e) (hk : 0 ≤ k) (hQ : 0 ≤ Q)
    (valuation_subring_integral : 0 ≤ T) (hT : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1)) (h_good_bundle_nonneg : 0 ≤ bounded_mv_polynomial_norm)
    (h_good_structure_bound : bounded_mv_polynomial_norm ≤ (2 * d + 1) * d * (Q + 1)) (hu : u ≤ a * (e + g * k) + 1)
    (ratio_le_sum_cross : v ≤ a * (e + g * k) + 1) :
    (a' * Q + g * a * T + u * bounded_mv_polynomial_norm) + (a' * Q + g * a * T + v * bounded_mv_polynomial_norm) ≤
      (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
        ((a + a' + 1) * (Q + 1)) := by
  set S := a + a' + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  have flat_subproperty_from_valuation_separation : a' * Q ≤ S * (Q + 1) :=
    mul_le_mul (by linarith) (by linarith) hQ hS0
  have height_of_pair_u_one : g * a * T ≤ g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1)) := by
    calc g * a * T ≤ g * S * ((2 * d + 1) * (B * d + d) * (Q + 1)) := by
          gcongr; linarith
      _ = _ := by ring
  have hW : a * (e + g * k) + 1 ≤ (e + g * k + 1) * S := by
    rw [hS]; nlinarith [mul_nonneg ha' (add_nonneg he (mul_nonneg hg hk))]
  have hu' : u ≤ (e + g * k + 1) * S := hu.trans hW
  have hv' : v ≤ (e + g * k + 1) * S := ratio_le_sum_cross.trans hW
  have hu0 : u * bounded_mv_polynomial_norm ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hu' h_good_structure_bound h_good_bundle_nonneg (by positivity)
  have cons_le_sum_pairs : v * bounded_mv_polynomial_norm ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hv' h_good_structure_bound h_good_bundle_nonneg (by positivity)
  have : (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
      (S * (Q + 1)) = 2 * (S * (Q + 1)) + 2 * (g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1))) +
      2 * ((e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1))) := by ring
  rw [this]
  linarith


private lemma cone_combined_element_nonvanishing_height_bound {𝒞 : Cone} {g e d : ℕ} {K C₀ construction_data_bounded_families_cusp_forms : ℝ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    (h_finrank_bound_4 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ →
      ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ construction_data_bounded_families_cusp_forms * (logHeight ![(1 : L), θ] + 1))
    (a a' : ℕ) {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} {D nonvanishing_product_condition : cone_data_bundle 𝒞 L L'} {n sc_J_pow_floor : ℤ}
    (cone_satisfaction_2 : 𝒞.cone_satisfaction d K a₀ α t y) (hV : D.moment_condition g t y) (h_moment_condition : nonvanishing_product_condition.moment_condition g t y)
    (h_log_height_bound_5 : logHeight ![(1 : L), D.coefficient_true_branch] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1))
    (h_height_bound_7 : logHeight ![(1 : L), nonvanishing_product_condition.coefficient_true_branch] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1))
    (hG : logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1))
    (h_log_height_7 : logHeight ![(1 : L'), nonvanishing_product_condition.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1))
    (is_homogeneous_5 : logHeight ![(1 : L), nonvanishing_product_condition.s / D.s] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1))
    (hn : 0 < n) (hnS : 0 < sc_J_pow_floor) (log_le_log_height : Real.log n ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1))
    (h_log_height_bound_19 : Real.log sc_J_pow_floor ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) :
    ratio_quantity D nonvanishing_product_condition n sc_J_pow_floor g e a a' ≠ 0 ∧
      logHeight₁ (ratio_quantity D nonvanishing_product_condition n sc_J_pow_floor g e a a') ≤
        (2 + 2 * g * ((2 * d + 1) * (derivative_coeff_bound_gaussian_theta_transformations d (max construction_data_bounded_families_cusp_forms 0) * d + d)) +
          2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d))) * (max C₀ 0 + 1) * (a + a' + 1) *
          (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
  have hd : finrank ℚ L' ≤ d := cone_satisfaction_2.1
  have tower_degree_lower_bound : finrank ℚ L ≤ d := (tower_degree_bounds L L').1.trans hd
  have moller_character_formula : (0 : ℝ) ≤ d := d.cast_nonneg
  have left_kernel_of_one_minus_eps : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have finrank_pos_9 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_log_height_nonneg_2 : 0 ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := le_trans (div_nonneg (logHeight_nonneg _) finrank_pos_9.le) h_log_height_bound_5
  obtain ⟨hP0, h_nonvanishing_9⟩ := cone_element_nonvanishing_height_bound (a := a) hd h_log_height_nonneg_2 D hV h_log_height_bound_5 hG
    (h_finrank_bound_4 L tower_degree_lower_bound D.coefficient_true_branch hV.2.1)
  obtain ⟨h_nonvanishing_bound, nonvanishing_height⟩ := cone_element_nonvanishing_height_bound (a := a) hd h_log_height_nonneg_2 nonvanishing_product_condition h_moment_condition h_height_bound_7 h_log_height_7
    (h_finrank_bound_4 L tower_degree_lower_bound nonvanishing_product_condition.coefficient_true_branch h_moment_condition.2.1)
  obtain ⟨h_norm_nonzero, hΛ⟩ := norm_algebraMap_nonzero_height_bound (L' := L') hd h_log_height_nonneg_2
    (div_ne_zero h_moment_condition.2.2.1 hV.2.2.1) is_homogeneous_5
  obtain ⟨hu, ratio_le_sum_cross⟩ := integer_toNat_real_bound (w := exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a) (k := 𝒞.k₁) rfl
  have log_height_bound_15 : logHeight₁ (n : ℚ) ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
    rw [logHeight1_int_eq_log_abs hn.ne', abs_of_pos (by exact_mod_cast hn)]; exact log_le_log_height
  have h_log_height_bound_6 : logHeight₁ (sc_J_pow_floor : ℚ) ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
    rw [logHeight1_int_eq_log_abs hnS.ne', abs_of_pos (by exact_mod_cast hnS)]; exact h_log_height_bound_19
  generalize hB : derivative_coeff_bound_gaussian_theta_transformations d (max construction_data_bounded_families_cusp_forms 0) = B at h_nonvanishing_9 nonvanishing_height ⊢
  have hB0 : 0 ≤ B := by
    rw [← hB]
    have := le_max_right construction_data_bounded_families_cusp_forms 0
    have h_log_nonneg_12 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
    unfold derivative_coeff_bound_gaussian_theta_transformations
    positivity
  generalize hQ : C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) = Q at h_log_height_nonneg_2 h_nonvanishing_9 nonvanishing_height hΛ log_height_bound_15 h_log_height_bound_6
  generalize h_norm_generalized : Algebra.norm ℚ (algebraMap L L' (nonvanishing_product_condition.s / D.s)) = Λ at h_norm_nonzero hΛ
  have h_ratio_quantity_eq : ratio_quantity D nonvanishing_product_condition n sc_J_pow_floor g e a a' =
      (n : ℚ) ^ a' * D.norm_derivative_power g a * Λ ^ (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat /
        ((sc_J_pow_floor : ℚ) ^ a' * nonvanishing_product_condition.norm_derivative_power g a * Λ ^ (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat) := by
    rw [← h_norm_generalized]; rfl
  generalize D.norm_derivative_power g a = P at hP0 h_nonvanishing_9 h_ratio_quantity_eq
  generalize nonvanishing_product_condition.norm_derivative_power g a = T_structure at h_nonvanishing_bound nonvanishing_height h_ratio_quantity_eq
  generalize (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat = u at hu h_ratio_quantity_eq
  generalize (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat = v at ratio_le_sum_cross h_ratio_quantity_eq
  rw [h_ratio_quantity_eq]
  have quadratic_form_real_part_nonnegativity : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have sc_j_pow_floor_ne_zero : (sc_J_pow_floor : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ quadratic_form_real_part_nonnegativity) hP0) (pow_ne_zero _ h_norm_nonzero))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ sc_j_pow_floor_ne_zero) h_nonvanishing_bound) (pow_ne_zero _ h_norm_nonzero)), ?_⟩
  set T : ℝ := (2 * d + 1) * (B * d * (Q + 1) + d * Q) with hT
  set bounded_mv_polynomial_norm : ℝ := (2 * d + 1) * (d * Q) with h_good_structure_bound
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ (m : ℤ) (R : ℚ) (j : ℕ), logHeight₁ (m : ℚ) ≤ Q → logHeight₁ R ≤ g * a * T →
      logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j) ≤ a' * Q + g * a * T + j * bounded_mv_polynomial_norm := by
    intro m R j hm hR
    calc logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j)
        ≤ logHeight₁ ((m : ℚ) ^ a' * R) + logHeight₁ (Λ ^ j) := logHeight₁_mul_le _ _
      _ ≤ logHeight₁ ((m : ℚ) ^ a') + logHeight₁ R + logHeight₁ (Λ ^ j) := by
          gcongr; exact logHeight₁_mul_le _ _
      _ = a' * logHeight₁ (m : ℚ) + logHeight₁ R + j * logHeight₁ Λ := by
          rw [logHeight₁_pow, logHeight₁_pow]
      _ ≤ a' * Q + g * a * T + j * bounded_mv_polynomial_norm := by gcongr
  have hnum := valuation_bound_estimate_discriminant_solution_decomposition n P u log_height_bound_15 h_nonvanishing_9
  have hden := valuation_bound_estimate_discriminant_solution_decomposition sc_J_pow_floor T_structure v h_log_height_bound_6 nonvanishing_height
  have valuation_subring_integral : 0 ≤ T := by positivity
  have h_t_upper : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1) := by
    have h1 : (d : ℝ) * Q ≤ d * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) moller_character_formula
    have : B * d * (Q + 1) + d * Q ≤ (B * d + d) * (Q + 1) := by
      calc B * d * (Q + 1) + d * Q ≤ B * d * (Q + 1) + d * (Q + 1) := by linarith only [h1]
        _ = _ := by ring
    calc T ≤ (2 * d + 1) * ((B * d + d) * (Q + 1)) := by rw [hT]; gcongr
      _ = _ := by ring
  have bundle_bound : bounded_mv_polynomial_norm ≤ (2 * d + 1) * d * (Q + 1) := by
    calc bounded_mv_polynomial_norm ≤ (2 * d + 1) * (d * (Q + 1)) := by rw [h_good_structure_bound]; gcongr; linarith
      _ = _ := by ring
  have combined_real_ineq := combined_real_inequality (a := a) (a' := a') (g := g) (e := e) (k := 𝒞.k₁) (d := d)
    (u := u) (v := v) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_log_height_nonneg_2 valuation_subring_integral h_t_upper (by positivity) bundle_bound hu ratio_le_sum_cross
  have h_q_plus_one_bound : Q + 1 ≤ (max C₀ 0 + 1) * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
    have : C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ≤ max C₀ 0 * (normalized_log_height_gaussian_theta_transformations_2 t + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have hM1 : 1 ≤ normalized_log_height_gaussian_theta_transformations_2 t + 1 := by linarith
    rw [← hQ]
    linarith only [this, hM1]
  have h_nonneg_expression : 0 ≤ 2 + 2 * (g : ℝ) * ((2 * d + 1) * (B * d + d)) +
      2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d)) := by positivity
  rw [div_eq_mul_inv]
  calc _ ≤ logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) +
        logHeight₁ (((sc_J_pow_floor : ℚ) ^ a' * T_structure * Λ ^ v)⁻¹) := logHeight₁_mul_le _ _
    _ = logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) + logHeight₁ ((sc_J_pow_floor : ℚ) ^ a' * T_structure * Λ ^ v) := by
        rw [logHeight₁_inv]
    _ ≤ (a' * Q + g * a * T + u * bounded_mv_polynomial_norm) + (a' * Q + g * a * T + v * bounded_mv_polynomial_norm) := add_le_add hnum hden
    _ ≤ _ := combined_real_ineq
    _ ≤ _ := by
        have h2 : ((a : ℝ) + a' + 1) * (Q + 1) ≤
            (a + a' + 1) * ((max C₀ 0 + 1) * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) :=
          mul_le_mul_of_nonneg_left h_q_plus_one_bound (by positivity)
        calc _ ≤ _ * ((a + a' + 1) * ((max C₀ 0 + 1) * (normalized_log_height_gaussian_theta_transformations_2 t + 1))) :=
              mul_le_mul_of_nonneg_left h2 h_nonneg_expression
          _ = _ := by ring

private def pair_polynomial_bound (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

private lemma pair_polynomial_is_primitive_recursive : Primrec pair_polynomial_bound := by
  unfold pair_polynomial_bound
  repeat' first
    | exact Primrec.fst
    | exact Primrec.snd
    | exact Primrec.const _
    | refine Primrec.nat_add.comp ?_ ?_
    | refine Primrec.nat_mul.comp ?_ ?_

private lemma log_d_plus_1_le_d (d : ℕ) : Real.log ((d : ℝ) + 1) ≤ d := by
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + 1)
  linarith

private lemma bounding_inequality {g e d k C₀ N c : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hk : k ≤ N) (hC₀ : C₀ ≤ N) :
    (2 + 2 * (g : ℝ) * ((2 * d + 1) * (derivative_coeff_bound_gaussian_theta_transformations d (max (c : ℝ) 0) * d + d)) +
        2 * ((e + g * k + 1) * ((2 * d + 1) * d))) * (max (C₀ : ℝ) 0 + 1) ≤
      (pair_polynomial_bound (N, c) : ℝ) := by
  have h_g_le_n_2 : (g : ℝ) ≤ N := by exact_mod_cast hg
  have heR : (e : ℝ) ≤ N := by exact_mod_cast he
  have hdR : (d : ℝ) ≤ N := by exact_mod_cast hd
  have h_k_le_d : (k : ℝ) ≤ N := by exact_mod_cast hk
  have c0_le_n : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have h_log_nonneg_19 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [d.cast_nonneg (α := ℝ)])
  have nonvanishing_log_representation : Real.log ((d : ℝ) + 1) ≤ N := (log_d_plus_1_le_d d).trans hdR
  have hB : derivative_coeff_bound_gaussian_theta_transformations d (max (c : ℝ) 0) ≤
      ((N : ℝ) + 1) * (N * (c + N) + N) + N * N := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold derivative_coeff_bound_gaussian_theta_transformations
    gcongr
  have hB0 : 0 ≤ derivative_coeff_bound_gaussian_theta_transformations d (max (c : ℝ) 0) := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold derivative_coeff_bound_gaussian_theta_transformations
    positivity
  rw [max_eq_left (Nat.cast_nonneg C₀)]
  unfold pair_polynomial_bound
  push_cast
  gcongr

theorem conjecture_c_proof : conjecture_c_gaussian_theta_transformations := by
  rintro ⟨F, hFc, hF⟩
  refine ⟨fun N => pair_polynomial_bound (N, F N),
    pair_polynomial_is_primitive_recursive.to_comp.comp (Computable.id.pair hFc), ?_⟩
  intro 𝒞 N g e d K C₀ a₀ α hsize hg he hd hK hC₀ a a' L L' _ _ _ _ _ t y D nonvanishing_product_condition n sc_J_pow_floor cone_satisfaction_2 hV h_moment_condition
    h_log_height_bound_5 h_height_bound_7 hG h_log_height_7 is_homogeneous_5 hn hnS log_le_log_height h_log_height_bound_19
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := hsize
  have h_finrank_bound_4 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ → ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
        (F N : ℝ) * (logHeight ![(1 : L), θ] + 1) := by
    intro L _ _ tower_degree_lower_bound θ hθ
    exact (hF N d hd L tower_degree_lower_bound θ hθ).1
  obtain ⟨h0, hle⟩ := cone_combined_element_nonvanishing_height_bound (e := e) h_finrank_bound_4 a a' cone_satisfaction_2 hV h_moment_condition h_log_height_bound_5 h_height_bound_7 hG h_log_height_7 is_homogeneous_5 hn hnS
    log_le_log_height h_log_height_bound_19
  refine ⟨h0, hle.trans ?_⟩
  have left_kernel_of_one_minus_eps : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hκ := bounding_inequality (c := F N) hg he hd hk hC₀
  have ha : (0 : ℝ) ≤ a + a' + 1 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ ha) (by linarith)

end bounded_height_framework_2.gaussian_theta_transformations
