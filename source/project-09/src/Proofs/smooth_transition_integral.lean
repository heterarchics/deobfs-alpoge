import Proofs.viscosity_solution_equiv
import Proofs.smooth_norm_derivatives

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

open smooth_approximation_tools_2.smooth_norm_properties.smooth_norm_derivatives

private def smooth_transition_integral_main_multivariable_approximation (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

private def scaled_log_smooth_integral (a t : ℝ) : ℝ := 2 * smooth_transition_integral_main_multivariable_approximation (Real.log (a + 2 - t)⁻¹)

private def scaled_smooth_integral_shifted (a K t : ℝ) : ℝ := K * smooth_transition_integral_main_multivariable_approximation ((a + 2 - t)⁻¹ - 1 / 2)

private lemma smooth_integral_has_deriv (x : ℝ) : HasDerivAt smooth_transition_integral_main_multivariable_approximation (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma smooth_integral_cont_diff : ContDiff ℝ ∞ smooth_transition_integral_main_multivariable_approximation := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (smooth_integral_has_deriv x).differentiableAt, ?_⟩
  have h : deriv smooth_transition_integral_main_multivariable_approximation = Real.smoothTransition := funext fun x => (smooth_integral_has_deriv x).deriv
  rw [h]
  exact Real.smoothTransition.contDiff

private lemma smooth_integral_nonpos_zero {x : ℝ} (hx : x ≤ 0) : smooth_transition_integral_main_multivariable_approximation x = 0 := by
  unfold smooth_transition_integral_main_multivariable_approximation
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

private lemma smooth_integral_nonneg (x : ℝ) : 0 ≤ smooth_transition_integral_main_multivariable_approximation x := by
  rcases le_total x 0 with hx | hx
  · rw [smooth_integral_nonpos_zero hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

private lemma smooth_integral_le_id {x : ℝ} (hx : 0 ≤ x) : smooth_transition_integral_main_multivariable_approximation x ≤ x := by
  have h := intervalIntegral.integral_mono_on hx
    (Real.smoothTransition.continuous.intervalIntegrable 0 x)
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (fun s _ => Real.smoothTransition.le_one s)
  unfold smooth_transition_integral_main_multivariable_approximation
  simpa using h

private lemma smooth_integral_lower_bound {c x : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) :
    Real.smoothTransition c * (x - c) ≤ smooth_transition_integral_main_multivariable_approximation x := by
  unfold smooth_transition_integral_main_multivariable_approximation
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..c, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg hc fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := Real.smoothTransition c) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable c x)
    (fun s hs => Real.smoothTransition.monotone hs.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [mul_comm]
  linarith

private lemma smooth_integral_ge_x_minus_one (x : ℝ) : x - 1 ≤ smooth_transition_integral_main_multivariable_approximation x := by
  rcases le_total x 1 with hx | hx
  · linarith [smooth_integral_nonneg x]
  · have h := smooth_integral_lower_bound zero_le_one hx
    rwa [Real.smoothTransition.one, one_mul] at h

private lemma hasDerivAt_inv_a_plus_two_sub {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => (a + 2 - s)⁻¹) (((a + 2 - t)⁻¹) ^ 2) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have h := ((hasDerivAt_id' t).const_sub (a + 2)).inv hd
  convert h using 1
  rw [inv_pow, neg_neg, one_div]

private lemma hasDerivAt_log_inv_a_plus_two_sub {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => Real.log (a + 2 - s)⁻¹) (a + 2 - t)⁻¹ t := by
  have hd : 0 < a + 2 - t := by linarith
  have h := (hasDerivAt_inv_a_plus_two_sub ht).log (inv_pos.mpr hd).ne'
  convert h using 1
  field_simp

private lemma hasDerivAt_smoothTransition_log_inv {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (scaled_log_smooth_integral a)
      (2 * (Real.smoothTransition (Real.log (a + 2 - t)⁻¹) * (a + 2 - t)⁻¹)) t :=
  ((smooth_integral_has_deriv _).comp t (hasDerivAt_log_inv_a_plus_two_sub ht)).const_mul 2

private lemma hasDerivAt_scaled_smoothTransition {a K t : ℝ} (ht : t < a + 2) :
    HasDerivAt (scaled_smooth_integral_shifted a K)
      (K * (Real.smoothTransition ((a + 2 - t)⁻¹ - 1 / 2) * ((a + 2 - t)⁻¹) ^ 2)) t :=
  ((smooth_integral_has_deriv _).comp t ((hasDerivAt_inv_a_plus_two_sub ht).sub_const (1 / 2))).const_mul K

private lemma contDiffAt_smoothTransition_log_inv {a t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (scaled_log_smooth_integral a) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have hu : (a + 2 - t)⁻¹ ≠ 0 := inv_ne_zero hd
  exact contDiffAt_const.mul (smooth_integral_cont_diff.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).log hu))

private lemma contDiffAt_scaled_smoothTransition {a K t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (scaled_smooth_integral_shifted a K) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  exact contDiffAt_const.mul (smooth_integral_cont_diff.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).sub contDiffAt_const))

private lemma eq_zero_below_a_plus_one {a t : ℝ} (ht : t ≤ a + 1) : scaled_log_smooth_integral a t = 0 := by
  unfold scaled_log_smooth_integral
  rw [smooth_integral_nonpos_zero, mul_zero]
  rw [Real.log_inv, neg_nonpos]
  exact Real.log_nonneg (by linarith)

private lemma eq_zero_below_a {a K t : ℝ} (ht : t ≤ a) : scaled_smooth_integral_shifted a K t = 0 := by
  unfold scaled_smooth_integral_shifted
  rw [smooth_integral_nonpos_zero, mul_zero]
  have h : (a + 2 - t)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
  linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]

private lemma nonneg_main_multivariable_approximation_3 (a t : ℝ) : 0 ≤ scaled_log_smooth_integral a t :=
  mul_nonneg zero_le_two (smooth_integral_nonneg _)

private lemma inv_sq_le_exp {a t : ℝ} (ht : t < a + 2) :
    ((a + 2 - t)⁻¹) ^ 2 ≤ Real.exp 2 * Real.exp (scaled_log_smooth_integral a t) := by
  have hu : 0 < (a + 2 - t)⁻¹ := inv_pos.mpr (by linarith)
  have hk : scaled_log_smooth_integral a t = 2 * smooth_transition_integral_main_multivariable_approximation (Real.log (a + 2 - t)⁻¹) := rfl
  have hl := smooth_integral_ge_x_minus_one (Real.log (a + 2 - t)⁻¹)
  calc ((a + 2 - t)⁻¹) ^ 2
      = Real.exp (Real.log (a + 2 - t)⁻¹) * Real.exp (Real.log (a + 2 - t)⁻¹) := by
        rw [Real.exp_log hu]; ring
    _ = Real.exp (Real.log (a + 2 - t)⁻¹ + Real.log (a + 2 - t)⁻¹) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 + scaled_log_smooth_integral a t) := Real.exp_le_exp.mpr (by rw [hk]; linarith)
    _ = Real.exp 2 * Real.exp (scaled_log_smooth_integral a t) := Real.exp_add _ _

private lemma exists_K_bound {a M t : ℝ} (hM : 0 ≤ M) (ht : t < a + 2) :
    let K := (8 * M + 4) / Real.smoothTransition (1 / 2)
    2 * scaled_log_smooth_integral a t ≤ scaled_smooth_integral_shifted a K t ∧
    2 * deriv (scaled_log_smooth_integral a) t ^ 2 * M ≤ deriv (scaled_smooth_integral_shifted a K) t ∧
    0 ≤ deriv (scaled_smooth_integral_shifted a K) t ∧ 0 ≤ deriv (deriv (scaled_smooth_integral_shifted a K)) t := by
  intro K
  have hc₀ : 0 < Real.smoothTransition (1 / 2) := Real.smoothTransition.pos_of_pos (by norm_num)
  have hK : 0 ≤ K := div_nonneg (by linarith) hc₀.le
  have hKc : K * Real.smoothTransition (1 / 2) = 8 * M + 4 := div_mul_cancel₀ _ hc₀.ne'
  set u := (a + 2 - t)⁻¹ with h_u_exists_2
  have hu : 0 < u := inv_pos.mpr (by linarith)
  set L := Real.log u with l_def
  have h_smooth_nonneg := Real.smoothTransition.nonneg (u - 1 / 2)
  have smooth_transition_nonneg := Real.smoothTransition.nonneg L
  have smooth_le_one := Real.smoothTransition.le_one L
  have hχ' : deriv (scaled_smooth_integral_shifted a K) t = K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
    (hasDerivAt_scaled_smoothTransition ht).deriv
  have hκ' : deriv (scaled_log_smooth_integral a) t = 2 * (Real.smoothTransition L * u) :=
    (hasDerivAt_smoothTransition_log_inv ht).deriv
  have h_deriv_nonneg : 0 ≤ deriv (scaled_smooth_integral_shifted a K) t := by
    rw [hχ']; exact mul_nonneg hK (mul_nonneg h_smooth_nonneg (sq_nonneg _))
  have homogeneous_form_eval_diophantine_approximation_main_2 : deriv (scaled_smooth_integral_shifted a K) =ᶠ[𝓝 t]
      fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (hasDerivAt_scaled_smoothTransition hs).deriv
  have h_log_height_2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u - 1 / 2)) (u - 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hD := ((h_log_height_2.comp t ((hasDerivAt_inv_a_plus_two_sub ht).sub_const (1 / 2))).mul
    ((hasDerivAt_inv_a_plus_two_sub ht).pow 2)).const_mul K
  have hmono := Real.smoothTransition.monotone.deriv_nonneg (x := u - 1 / 2)
  refine ⟨?_, ?_, h_deriv_nonneg, ?_⟩
  · by_cases h_pow_pos_2 : L ≤ 0
    · rw [show scaled_log_smooth_integral a t = 0 from by
        show 2 * smooth_transition_integral_main_multivariable_approximation L = 0
        rw [smooth_integral_nonpos_zero h_pow_pos_2, mul_zero]]
      rw [mul_zero]
      exact mul_nonneg hK (smooth_integral_nonneg _)
    · have h_pow_pos_2 := not_le.mp h_pow_pos_2
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr h_pow_pos_2)
      have h1 : smooth_transition_integral_main_multivariable_approximation L ≤ L := smooth_integral_le_id h_pow_pos_2.le
      have h2 : L ≤ u - 1 := Real.log_le_sub_one_of_pos hu
      have h3 := smooth_integral_lower_bound (c := 1 / 2) (x := u - 1 / 2) (by norm_num) (by linarith)
      have h4 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) ≤ K * smooth_transition_integral_main_multivariable_approximation (u - 1 / 2) :=
        mul_le_mul_of_nonneg_left h3 hK
      have h5 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) = (8 * M + 4) * (u - 1) := by
        rw [← mul_assoc, hKc]; ring
      show 2 * (2 * smooth_transition_integral_main_multivariable_approximation L) ≤ K * smooth_transition_integral_main_multivariable_approximation (u - 1 / 2)
      nlinarith
  · rw [hκ', hχ']
    by_cases h_pow_pos_2 : L ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos h_pow_pos_2]
      simp only [zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hK (mul_nonneg h_smooth_nonneg (sq_nonneg _))
    · have h_pow_pos_2 := not_le.mp h_pow_pos_2
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr h_pow_pos_2)
      have theta_series_eq : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (u - 1 / 2) :=
        Real.smoothTransition.monotone (by linarith)
      have hsq : Real.smoothTransition L ^ 2 ≤ 1 := pow_le_one₀ smooth_transition_nonneg smooth_le_one
      have h1 : K * (Real.smoothTransition (1 / 2) * u ^ 2) ≤ K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right theta_series_eq (sq_nonneg _)) hK
      have h2 : K * (Real.smoothTransition (1 / 2) * u ^ 2) = (8 * M + 4) * u ^ 2 := by
        rw [← mul_assoc, hKc]
      have h3 : Real.smoothTransition L ^ 2 * (u ^ 2 * M) ≤ u ^ 2 * M :=
        mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hM) hsq
      have h4 : 2 * (2 * (Real.smoothTransition L * u)) ^ 2 * M =
          8 * (Real.smoothTransition L ^ 2 * (u ^ 2 * M)) := by ring
      rw [h4]
      nlinarith [sq_nonneg u]
  · have hD' : HasDerivAt
        (fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2)) _ t := hD
    rw [homogeneous_form_eval_diophantine_approximation_main_2.deriv_eq, hD'.deriv]
    refine mul_nonneg hK (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg hmono (sq_nonneg _)) (sq_nonneg _)
    · exact mul_nonneg (Real.smoothTransition.nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.le _)) (sq_nonneg _))

variable {n : ℕ}

private lemma smoothTransition_deriv_bounded : ∃ B, ∀ x, ‖deriv Real.smoothTransition x‖ ≤ B := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  refine hcont.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_)
  intro x hx
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [this.deriv_eq]
    simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [this.deriv_eq]
    simp

private lemma exists_smooth_cutoff_sequence {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {ρ : complex_vector_main_multivariable_approximation n → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a : ℝ} (hS : IsCompact {y ∈ Ω | ρ y ≤ a + 2}) :
    ∃ (η : ℕ → complex_vector_main_multivariable_approximation n → ℝ) (b : ℝ), (∀ k, compact_support_test_function {y ∈ Ω | ρ y < a + 2} fun z => (η k z : ℂ)) ∧
      (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧ ∀ y ∈ {y ∈ Ω | ρ y < a + 2},
        (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (scaled_log_smooth_integral a (ρ y))) ∧
          ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1 := by
  obtain ⟨B, hB⟩ := smoothTransition_deriv_bounded
  have h_teichmuller_mem : ContinuousOn ρ Ω := hρ.continuousOn
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn
    ((hρ.continuousOn_fderiv_of_isOpen sym_implies (by simp)).mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1)
  set U := {y ∈ Ω | ρ y < a + 2} with submatrix_def
  have hU : IsOpen U := h_teichmuller_mem.isOpen_inter_preimage sym_implies isOpen_Iio
  have hpos : ∀ y ∈ U, 0 < a + 2 - ρ y := fun y hy => by linarith [hy.2]
  have h_cont_diff_at_4 : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y := fun y hy => (hρ y hy.1).contDiffAt (sym_implies.mem_nhds hy.1)
  have nonvanishing_log_representation : ∀ y ∈ U, ContDiffAt ℝ ∞ (fun z => -Real.log (a + 2 - ρ z)) y := fun y hy =>
    ((contDiffAt_const.sub (h_cont_diff_at_4 y hy)).log (hpos y hy).ne').neg
  obtain ⟨f, hfeq⟩ : ∃ f : ℕ → complex_vector_main_multivariable_approximation n → ℝ,
      ∀ k, f k = fun z => 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) := ⟨_, fun _ => rfl⟩
  have hf : ∀ k, ∀ y ∈ U, ContDiffAt ℝ ∞ (f k) y := fun k y hy => by
    rw [hfeq]
    exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp y ((nonvanishing_log_representation y hy).sub contDiffAt_const))
  obtain ⟨power_bound_property, hKc⟩ : ∃ power_bound_property : ℕ → Set (complex_vector_main_multivariable_approximation n),
      ∀ k, power_bound_property k = {y ∈ Ω | ρ y ≤ a + 2} ∩ ρ ⁻¹' Iic (a + 2 - Real.exp (-((k : ℝ) + 1))) := ⟨_, fun _ => rfl⟩
  have h_is_closed_5 : ∀ k, IsClosed (power_bound_property k) := fun k => by
    rw [hKc]
    exact (h_teichmuller_mem.mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1).preimage_isClosed_of_isClosed
      hS.isClosed isClosed_Iic
  have h_power_bound_compact : ∀ k, IsCompact (power_bound_property k) := fun k =>
    hS.of_isClosed_subset (h_is_closed_5 k) (by rw [hKc]; exact inter_subset_left)
  have hKU : ∀ k, power_bound_property k ⊆ U := fun k y hy => by
    rw [hKc] at hy
    have h1 := Real.exp_pos (-((k : ℝ) + 1))
    have h2 : ρ y ≤ a + 2 - Real.exp (-((k : ℝ) + 1)) := hy.2
    exact ⟨hy.1.1, by linarith⟩
  obtain ⟨η, eta_eq_indicator⟩ : ∃ η : ℕ → complex_vector_main_multivariable_approximation n → ℝ, ∀ k, η k = U.indicator (f k) := ⟨_, fun _ => rfl⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ k z, z ∉ power_bound_property k → η k z = 0 := by
    intro k z hz
    rw [eta_eq_indicator]
    by_cases h_mem_u : z ∈ U
    · rw [Set.indicator_of_mem h_mem_u, hfeq]
      have hlt : a + 2 - Real.exp (-((k : ℝ) + 1)) < ρ z := by
        by_contra h
        rw [hKc] at hz
        exact hz ⟨⟨h_mem_u.1, h_mem_u.2.le⟩, not_lt.1 h⟩
      have h1 : a + 2 - ρ z < Real.exp (-((k : ℝ) + 1)) := by linarith
      have h2 : Real.log (a + 2 - ρ z) < -((k : ℝ) + 1) := (Real.log_lt_iff_lt_exp (hpos z h_mem_u)).2 h1
      show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 0
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · simp [h_mem_u]
  have eventually_eq_f : ∀ k, ∀ y ∈ U, η k =ᶠ[𝓝 y] f k := fun k y hy => by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [eta_eq_indicator]
    exact Set.indicator_of_mem hz _
  have h_eta_smooth : ∀ k, ContDiff ℝ ∞ (η k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf k z hz).congr_of_eventuallyEq (eventually_eq_f k z hz)
    · have z_in_closed_ball : z ∉ power_bound_property k := fun h => hz (hKU k h)
      have : η k =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(h_is_closed_5 k).isOpen_compl.mem_nhds z_in_closed_ball] with w hw
        exact house_zero_eq_zero_house_function_and_theta_polynomials k w hw
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨η, B ^ 2 * B₁ ^ 2 * Real.exp 2, fun k => ⟨?_, ?_, ?_⟩, fun k z => ?_, fun y hy => ⟨fun k => ?_, ?_⟩⟩
  · simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp (h_eta_smooth k)
  · exact HasCompactSupport.intro (h_power_bound_compact k) fun z hz => by simp [house_zero_eq_zero_house_function_and_theta_polynomials k z hz]
  · refine (closure_minimal ?_ (h_is_closed_5 k)).trans (hKU k)
    intro z hz
    by_contra z_in_closed_ball
    exact hz (by simp [house_zero_eq_zero_house_function_and_theta_polynomials k z z_in_closed_ball])
  · rw [eta_eq_indicator]
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, hfeq]
      exact ⟨by linarith [Real.smoothTransition.le_one (-Real.log (a + 2 - ρ z) - k)],
        by linarith [Real.smoothTransition.nonneg (-Real.log (a + 2 - ρ z) - k)]⟩
    · simp [hz]
  · have h_rho_cond : HasFDerivAt ρ (fderiv ℝ ρ y) y := ((h_cont_diff_at_4 y hy).differentiableAt (by simp)).hasFDerivAt
    have hL : HasFDerivAt (fun z => -Real.log (a + 2 - ρ z)) (-((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y))) y :=
      (((hasFDerivAt_const (a + 2) y).sub h_rho_cond).log (hpos y hy).ne').neg
    have hF : HasFDerivAt (f k) (-(deriv Real.smoothTransition (-Real.log (a + 2 - ρ y) - k) •
        -((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y)))) y := by
      rw [hfeq]
      exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt y
        (hL.sub_const (k : ℝ))).const_sub 1
    have hu : 0 < (a + 2 - ρ y)⁻¹ := inv_pos.2 (hpos y hy)
    have hnorm : ‖fderiv ℝ (η k) y‖ ≤ B * ((a + 2 - ρ y)⁻¹ * B₁) := by
      rw [(eventually_eq_f k y hy).fderiv_eq, hF.fderiv]
      simp only [norm_neg, norm_smul, zero_sub, Real.norm_eq_abs, abs_of_pos hu]
      have h1 := hB (-Real.log (a + 2 - ρ y) - k)
      have h2 : ‖fderiv ℝ ρ y‖ ≤ B₁ := hB₁ y ⟨hy.1, hy.2.le⟩
      rw [Real.norm_eq_abs] at h1
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hu.le) (mul_nonneg hu.le (norm_nonneg _)) hB0
    have hsq := inv_sq_le_exp (a := a) (t := ρ y) hy.2
    calc ‖fderiv ℝ (η k) y‖ ^ 2 ≤ (B * ((a + 2 - ρ y)⁻¹ * B₁)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = B ^ 2 * B₁ ^ 2 * ((a + 2 - ρ y)⁻¹) ^ 2 := by ring
      _ ≤ B ^ 2 * B₁ ^ 2 * (Real.exp 2 * Real.exp (scaled_log_smooth_integral a (ρ y))) := by gcongr
      _ = B ^ 2 * B₁ ^ 2 * Real.exp 2 * Real.exp (scaled_log_smooth_integral a (ρ y)) := by ring
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (-Real.log (a + 2 - ρ y))
    refine ⟨k₀, ?_⟩
    filter_upwards [hU.mem_nhds hy, (nonvanishing_log_representation y hy).continuousAt.eventually_lt continuousAt_const hk₀]
      with z hz null_space_span_bound_bounded_integral_element k hk
    have hzk' : -Real.log (a + 2 - ρ z) < k₀ := null_space_span_bound_bounded_integral_element
    have degree_le_x : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [eta_eq_indicator, Set.indicator_of_mem hz, hfeq]
    show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

private lemma weighted_sup_finite {U S : Set (complex_vector_main_multivariable_approximation n)} (hU : IsOpen U) (hUS : U ⊆ S) (hS : IsCompact S)
    {f w : complex_vector_main_multivariable_approximation n → ℝ} {C : ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ C) : top_val U f w < ⊤ := by
  unfold top_val
  calc ∫⁻ y in U, ENNReal.ofReal (f y * Real.exp (-w y))
      ≤ ∫⁻ _ in U, ENNReal.ofReal C :=
        setLIntegral_mono' hU.measurableSet fun y hy => ENNReal.ofReal_le_ofReal (h y hy)
    _ = ENNReal.ofReal C * volume U := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono hUS).trans_lt hS.measure_lt_top)

private lemma weighted_sup_monotone {U V : Set (complex_vector_main_multivariable_approximation n)} (hU : MeasurableSet U) (hUV : U ⊆ V)
    {f f' w w' : complex_vector_main_multivariable_approximation n → ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ f' y * Real.exp (-w' y)) :
    top_val U f w ≤ top_val V f' w' :=
  (setLIntegral_mono' hU fun y hy => ENNReal.ofReal_le_ofReal (h y hy)).trans (lintegral_mono_set hUV)

theorem main_result_prop_implication_chain_c : smooth_norm_properties := by
  intro hL hT n Ω Q g F φ₀ sym_implies hQ h_condition_3 hD
  obtain ⟨h_is_open_2, ρ₀, h_q_pow_le_rho, h_rho_2, h_last_component_13⟩ := sym_implies
  obtain ⟨hg, hφ₀, hF, gaussian_summability_bound⟩ := hD
  have hρ : ContDiffOn ℝ ∞ (fun z => ρ₀ z + squared_norm_sum_main_multivariable_approximation z) Ω := h_q_pow_le_rho.add smooth_2.contDiffOn
  have h_teichmuller_mem : ContinuousOn (fun z => ρ₀ z + squared_norm_sum_main_multivariable_approximation z) Ω := hρ.continuousOn
  obtain ⟨a, ha⟩ : ∃ a, ∀ y ∈ Q, ρ₀ y + squared_norm_sum_main_multivariable_approximation y ≤ a := by
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (h_teichmuller_mem.mono h_condition_3)
    exact ⟨C, fun y hy => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y hy)⟩
  have hS : IsCompact {y ∈ Ω | ρ₀ y + squared_norm_sum_main_multivariable_approximation y ≤ a + 2} := by
    have hK := h_last_component_13 (a + 2)
    have h_set_eq : {y ∈ Ω | ρ₀ y + squared_norm_sum_main_multivariable_approximation y ≤ a + 2} =
        {y ∈ Ω | ρ₀ y ≤ a + 2} ∩ (fun z => ρ₀ z + squared_norm_sum_main_multivariable_approximation z) ⁻¹' Iic (a + 2) := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith [norm_squared_nonneg y]⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [h_set_eq]
    exact hK.of_isClosed_subset ((h_teichmuller_mem.mono fun y hy => hy.1).preimage_isClosed_of_isClosed hK.isClosed
      isClosed_Iic) inter_subset_left
  set Ω' : Set (complex_vector_main_multivariable_approximation n) := {y ∈ Ω | ρ₀ y + squared_norm_sum_main_multivariable_approximation y < a + 2} with h_omega_prime_def
  have omega_open : IsOpen Ω' := h_teichmuller_mem.isOpen_inter_preimage h_is_open_2 isOpen_Iio
  have subset_omega : Ω' ⊆ Ω := fun y hy => hy.1
  have h_omega_subset : Ω' ⊆ {y ∈ Ω | ρ₀ y + squared_norm_sum_main_multivariable_approximation y ≤ a + 2} := fun y hy => ⟨hy.1, hy.2.le⟩
  have subset_omega_prime : Q ⊆ Ω' := fun y hy => ⟨h_condition_3 hy, by linarith [ha y hy]⟩
  obtain ⟨M₀, h_continuous_bound⟩ := hS.exists_bound_of_continuousOn
    ((partial_derivatives_continuous_on_smooth h_is_open_2 (ofRealCLM.contDiff.comp_contDiffOn hρ)).1.mono fun y hy => hy.1)
  set M := max M₀ 0 with matrix_def_proof
  have hM : 0 ≤ M := le_max_right _ _
  have hMb : ∀ y ∈ Ω', squared_norm_sum_main_multivariable_approximation (fun j => complex_anti_holomorphic_derivative (fun z => ((ρ₀ z + squared_norm_sum_main_multivariable_approximation z : ℝ) : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)) ≤ M := by
    intro y hy
    have := h_continuous_bound y (h_omega_subset hy)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  set K := (8 * M + 4) / Real.smoothTransition (1 / 2) with h_k_def_2
  have hwc : ∀ y ∈ Ω', 2 * scaled_log_smooth_integral a (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) ≤ scaled_smooth_integral_shifted a K (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) ∧
      2 * deriv (scaled_log_smooth_integral a) (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) ^ 2 * M ≤ deriv (scaled_smooth_integral_shifted a K) (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) ∧
      0 ≤ deriv (scaled_smooth_integral_shifted a K) (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) ∧
      0 ≤ deriv (deriv (scaled_smooth_integral_shifted a K)) (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) := fun y hy => exists_K_bound hM hy.2
  have h_cont_diff : ∀ y ∈ Ω, ContDiffAt ℝ ∞ (fun z => ρ₀ z + squared_norm_sum_main_multivariable_approximation z) y := fun y hy =>
    (hρ y hy).contDiffAt (h_is_open_2.mem_nhds hy)
  have hψ : ContDiffOn ℝ ∞ (fun z => scaled_log_smooth_integral a (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := scaled_log_smooth_integral a) y (contDiffAt_smoothTransition_log_inv (a := a) hy.2) (h_cont_diff y hy.1)).contDiffWithinAt
  have hχ : ContDiffOn ℝ ∞ (fun z => scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := scaled_smooth_integral_shifted a K) y (contDiffAt_scaled_smoothTransition (a := a) hy.2) (h_cont_diff y hy.1)).contDiffWithinAt
  have hφ : ContDiffOn ℝ ∞ (fun z => φ₀ z + scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) Ω' :=
    (hφ₀.mono subset_omega).add hχ
  have valuation_bound_def_2 : valuation_bound_def Ω' g F φ₀ :=
    ⟨hg.mono subset_omega, hφ₀.mono subset_omega, hF.mono subset_omega, fun y hy => gaussian_summability_bound y (subset_omega hy)⟩
  have h_main_hypothesis : ∀ y ∈ Ω', ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y v + 2 * squared_norm_sum_main_multivariable_approximation (fun j => complex_anti_holomorphic_derivative (fun z =>
      ((scaled_log_smooth_integral a (ρ₀ z + squared_norm_sum_main_multivariable_approximation z) : ℝ) : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)) * squared_norm_sum_main_multivariable_approximation v ≤
        complex_hessian_quadratic_form_main_multivariable_approximation (fun z => φ₀ z + scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) y v := by
    intro y hy v
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by simp
    have rho0_cont_diff : ContDiffAt ℝ ∞ ρ₀ y := (h_q_pow_le_rho y hy.1).contDiffAt (h_is_open_2.mem_nhds hy.1)
    have h_cont_diff_at_2 : ContDiffAt ℝ ∞ φ₀ y := (hφ₀ y hy.1).contDiffAt (h_is_open_2.mem_nhds hy.1)
    have h_chi_zero : ContDiffAt ℝ ∞ (scaled_smooth_integral_shifted a K) (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) := contDiffAt_scaled_smoothTransition (a := a) hy.2
    have e1 : complex_hessian_quadratic_form_main_multivariable_approximation (fun z => φ₀ z + scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) y v =
        complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y v + complex_hessian_quadratic_form_main_multivariable_approximation (scaled_smooth_integral_shifted a K ∘ fun z => ρ₀ z + squared_norm_sum_main_multivariable_approximation z) y v :=
      hessian_additive (g := scaled_smooth_integral_shifted a K ∘ fun z => ρ₀ z + squared_norm_sum_main_multivariable_approximation z) (h_cont_diff_at_2.of_le h2)
        ((ContDiffAt.comp (g := scaled_smooth_integral_shifted a K) y h_chi_zero (h_cont_diff y hy.1)).of_le h2) v
    have e2 := hL.2.2.1 (complex_vector_main_multivariable_approximation n) (scaled_smooth_integral_shifted a K) (fun z => ρ₀ z + squared_norm_sum_main_multivariable_approximation z) y v ((h_cont_diff y hy.1).of_le h2)
      (h_chi_zero.of_le h2)
    have eval_rename_sum_inr_eq_aeval_map : complex_hessian_quadratic_form_main_multivariable_approximation (fun z => ρ₀ z + squared_norm_sum_main_multivariable_approximation z) y v = complex_hessian_quadratic_form_main_multivariable_approximation ρ₀ y v + complex_hessian_quadratic_form_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation y v :=
      hessian_additive (rho0_cont_diff.of_le h2) (smooth_2.contDiffAt.of_le h2) v
    have bounded_rational_projection_from_linear_map : complex_hessian_quadratic_form_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation y v = squared_norm_sum_main_multivariable_approximation v := (hL.2.2.2 n y v).1
    have h_hessian_nonneg : 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation ρ₀ y v := h_rho_2 y hy.1 v
    have hdψ : squared_norm_sum_main_multivariable_approximation (fun j => complex_anti_holomorphic_derivative (fun z => ((scaled_log_smooth_integral a (ρ₀ z + squared_norm_sum_main_multivariable_approximation z) : ℝ) : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)) =
        deriv (scaled_log_smooth_integral a) (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) ^ 2 *
          squared_norm_sum_main_multivariable_approximation (fun j => complex_anti_holomorphic_derivative (fun z => ((ρ₀ z + squared_norm_sum_main_multivariable_approximation z : ℝ) : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)) := by
      rw [← squared_norm_scalar_mul]
      congr 1
      funext j
      exact fderiv_complex_composition_scalar ((h_cont_diff y hy.1).differentiableAt (by simp))
        ((contDiffAt_smoothTransition_log_inv hy.2).differentiableAt (by simp)).hasDerivAt (standard_basis_vector_main_multivariable_approximation j)
    obtain ⟨-, exists_lift_with_decomposition, h_decomp_5, h_lift_decomposition⟩ := hwc y hy
    have y_is_n_smul_x := hMb y hy
    have boolean_component_weight := norm_squared_nonneg v
    have hd := norm_squared_nonneg (fun j => complex_anti_holomorphic_derivative (fun z => ((ρ₀ z + squared_norm_sum_main_multivariable_approximation z : ℝ) : ℂ)) y (standard_basis_vector_main_multivariable_approximation j))
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, hdψ]
    set κ' := deriv (scaled_log_smooth_integral a) (ρ₀ y + squared_norm_sum_main_multivariable_approximation y)
    set χ' := deriv (scaled_smooth_integral_shifted a K) (ρ₀ y + squared_norm_sum_main_multivariable_approximation y)
    have h5 : 2 * (κ' ^ 2 * squared_norm_sum_main_multivariable_approximation (fun j => complex_anti_holomorphic_derivative (fun z => ((ρ₀ z + squared_norm_sum_main_multivariable_approximation z : ℝ) : ℂ)) y (standard_basis_vector_main_multivariable_approximation j))) ≤ χ' := by
      nlinarith [sq_nonneg κ']
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right h5 boolean_component_weight
    have h7 : 0 ≤ deriv (deriv (scaled_smooth_integral_shifted a K)) (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) *
        ‖complex_anti_holomorphic_derivative (fun z => ((ρ₀ z + squared_norm_sum_main_multivariable_approximation z : ℝ) : ℂ)) y v‖ ^ 2 := mul_nonneg h_lift_decomposition (by positivity)
    nlinarith [mul_nonneg h_decomp_5 h_hessian_nonneg]
  obtain ⟨η, b, eta_le_one_2, h_lift_solution, h_fourth_component_4⟩ := exists_smooth_cutoff_sequence h_is_open_2 hρ hS
  have h_inv_weight_sq : ∀ y, ((fun z => φ₀ z + scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) -
      2 • fun z => scaled_log_smooth_integral a (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) y =
        φ₀ y + (scaled_smooth_integral_shifted a K (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) - 2 * scaled_log_smooth_integral a (ρ₀ y + squared_norm_sum_main_multivariable_approximation y)) := by
    intro y
    simp only [Pi.sub_apply, two_smul, Pi.add_apply]
    ring
  have h_smooth_integral_eq : ∀ y, ((fun z => φ₀ z + scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) -
      fun z => scaled_log_smooth_integral a (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) y =
        φ₀ y + (scaled_smooth_integral_shifted a K (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) - scaled_log_smooth_integral a (ρ₀ y + squared_norm_sum_main_multivariable_approximation y)) := by
    intro y
    simp only [Pi.sub_apply]
    ring
  have sieve_nonzero_cond : ∀ y ∈ Ω', 0 ≤ scaled_smooth_integral_shifted a K (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) - 2 * scaled_log_smooth_integral a (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) ∧
      0 ≤ scaled_smooth_integral_shifted a K (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) - scaled_log_smooth_integral a (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) := by
    intro y hy
    have h1 := (hwc y hy).1
    have h2 := nonneg_main_multivariable_approximation_3 a (ρ₀ y + squared_norm_sum_main_multivariable_approximation y)
    constructor <;> linarith
  have alg_elem_in_bot_over_alg_closed : ContinuousOn (fun y => ‖g y‖ ^ 2 * Real.exp (-φ₀ y)) Ω :=
    (hg.continuousOn.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn (alg_elem_in_bot_over_alg_closed.mono fun y hy => hy.1)
  have hdc : ContinuousOn (fun y => (squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)) * Real.exp (-φ₀ y)) Ω :=
    (partial_derivatives_continuous_on_smooth h_is_open_2 hg).2.mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₂, hC₂⟩ := hS.exists_bound_of_continuousOn (hdc.mono fun y hy => hy.1)
  have hm1 : top_val Ω' (fun y => ‖g y‖ ^ 2) ((fun z => φ₀ z + scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) -
      2 • fun z => scaled_log_smooth_integral a (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) < ⊤ := by
    refine weighted_sup_finite (C := C₁) omega_open h_omega_subset hS fun y hy => ?_
    rw [h_inv_weight_sq]
    calc ‖g y‖ ^ 2 * Real.exp (-(φ₀ y + (scaled_smooth_integral_shifted a K (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) - 2 * scaled_log_smooth_integral a (ρ₀ y + squared_norm_sum_main_multivariable_approximation y))))
        ≤ ‖g y‖ ^ 2 * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(sieve_nonzero_cond y hy).1])) (by positivity)
      _ ≤ C₁ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₁ y (h_omega_subset hy))
  have exponential_inverse_for_level_two : top_val Ω' (fun y => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j))
      ((fun z => φ₀ z + scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) - fun z => scaled_log_smooth_integral a (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) < ⊤ := by
    refine weighted_sup_finite (C := C₂) omega_open h_omega_subset hS fun y hy => ?_
    rw [h_smooth_integral_eq]
    calc (squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)) *
          Real.exp (-(φ₀ y + (scaled_smooth_integral_shifted a K (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) - scaled_log_smooth_integral a (ρ₀ y + squared_norm_sum_main_multivariable_approximation y))))
        ≤ (squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)) * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(sieve_nonzero_cond y hy).2])) (norm_squared_nonneg _)
      _ ≤ C₂ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₂ y (h_omega_subset hy))
  obtain ⟨h, hh, top_val_eq⟩ := hT n Ω' g F φ₀ (fun z => φ₀ z + scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z))
    (fun z => scaled_log_smooth_integral a (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) omega_open valuation_bound_def_2 hφ hψ h_main_hypothesis ⟨η, b, eta_le_one_2, h_lift_solution, h_fourth_component_4⟩ hm1 exponential_inverse_for_level_two
  refine ⟨h, hh.mono (interior_subset.trans subset_omega_prime), ?_⟩
  have h_lies_over : ∀ y ∈ Q, scaled_smooth_integral_shifted a K (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) - 2 * scaled_log_smooth_integral a (ρ₀ y + squared_norm_sum_main_multivariable_approximation y) = 0 := by
    intro y hy
    rw [eq_zero_below_a (ha y hy), eq_zero_below_a_plus_one (by linarith [ha y hy])]
    ring
  calc top_val (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ₀
      ≤ top_val Ω' (fun y => ‖g y - h y‖ ^ 2) ((fun z => φ₀ z + scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) -
          2 • fun z => scaled_log_smooth_integral a (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) := by
        refine weighted_sup_monotone isOpen_interior.measurableSet (interior_subset.trans subset_omega_prime) fun y hy => ?_
        rw [h_inv_weight_sq, h_lies_over y (interior_subset hy), add_zero]
    _ ≤ 2 * top_val Ω' F ((fun z => φ₀ z + scaled_smooth_integral_shifted a K (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) -
          2 • fun z => scaled_log_smooth_integral a (ρ₀ z + squared_norm_sum_main_multivariable_approximation z)) := top_val_eq
    _ ≤ 2 * top_val Ω F φ₀ := by
        gcongr
        refine weighted_sup_monotone omega_open.measurableSet subset_omega fun y hy => ?_
        rw [h_inv_weight_sq]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(sieve_nonzero_cond y hy).1]))
          (gaussian_summability_bound y (subset_omega hy)).1

end bounded_height_framework.main_multivariable_approximation
