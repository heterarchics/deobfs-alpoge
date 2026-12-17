module
public import Proofs.weierstrass_torsion_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open Real Set

private lemma derivative_weierstrass_p_norm_bound (L : PeriodPair) {S : ℝ} (hS : 0 < S)
    (h₂ : ‖L.g₂‖ ≤ S ^ 2 / 12) (h₃ : ‖L.g₃‖ ≤ S ^ 3 / 216) {z : ℂ} (hz : z ∉ L.lattice) :
    ‖L.derivWeierstrassP z‖ ^ 2 < 4 * (‖L.weierstrassP z‖ + S / 8) ^ 3 := by
  have hY := norm_nonneg (L.weierstrassP z)
  have key : ‖L.derivWeierstrassP z‖ ^ 2 ≤
      4 * ‖L.weierstrassP z‖ ^ 3 + S ^ 2 / 12 * ‖L.weierstrassP z‖ + S ^ 3 / 216 := by
    rw [← norm_pow, L.derivWeierstrassP_sq z hz]
    calc ‖4 * L.weierstrassP z ^ 3 - L.g₂ * L.weierstrassP z - L.g₃‖
        ≤ ‖4 * L.weierstrassP z ^ 3‖ + ‖L.g₂ * L.weierstrassP z‖ + ‖L.g₃‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ = 4 * ‖L.weierstrassP z‖ ^ 3 + ‖L.g₂‖ * ‖L.weierstrassP z‖ + ‖L.g₃‖ := by
          rw [norm_mul, norm_mul, norm_pow]
          norm_num
      _ ≤ _ := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hS.le hY) hY, mul_nonneg (sq_nonneg S) hY, pow_pos hS 3]

private lemma root_cubic_norm_bound (L : PeriodPair) {S : ℝ} (hS : 0 < S) (h₂ : ‖L.g₂‖ ≤ S ^ 2 / 12)
    (h₃ : ‖L.g₃‖ ≤ S ^ 3 / 216) {e : ℂ} (he : 4 * e ^ 3 - L.g₂ * e - L.g₃ = 0) : ‖e‖ ≤ S / 5 := by
  have hy := norm_nonneg e
  have h4 : 4 * ‖e‖ ^ 3 ≤ S ^ 2 / 12 * ‖e‖ + S ^ 3 / 216 := by
    have h : 4 * e ^ 3 = L.g₂ * e + L.g₃ := by linear_combination he
    calc 4 * ‖e‖ ^ 3 = ‖4 * e ^ 3‖ := by rw [norm_mul, norm_pow]; norm_num
      _ = ‖L.g₂ * e + L.g₃‖ := by rw [h]
      _ ≤ ‖L.g₂‖ * ‖e‖ + ‖L.g₃‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ _ := by gcongr
  by_contra hlt
  push Not at hlt
  have hy2 : S ^ 2 / 25 < ‖e‖ ^ 2 := by nlinarith
  have h5 : ‖e‖ * (23 * S ^ 2 / 300) ≤ ‖e‖ * (4 * ‖e‖ ^ 2 - S ^ 2 / 12) :=
    mul_le_mul_of_nonneg_left (by linarith) hy
  nlinarith [mul_lt_mul_of_pos_right hlt (show 0 < 23 * S ^ 2 / 300 by positivity), pow_pos hS 3]

private lemma minimal_lattice_point_exists (L : PeriodPair) {ω : ℂ} (hω : ω ∈ L.lattice) (h0 : ω ≠ 0) :
    ∃ omega_singleton ∈ L.lattice, omega_singleton ≠ 0 ∧ ‖omega_singleton‖ ≤ ‖ω‖ ∧
      ∀ s : ℝ, 0 < s → s < 1 → (s : ℂ) * omega_singleton ∉ L.lattice := by
  have hfin : (Metric.closedBall (0 : ℂ) ‖ω‖ ∩ (L.lattice : Set ℂ)).Finite :=
    haveI : DiscreteTopology (L.lattice : Set ℂ) := inferInstanceAs (DiscreteTopology L.lattice)
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete Metric.isBounded_closedBall
      L.isClosed_lattice
  have kernel_nonzero : ((hfin.sdiff (t := {0})).toFinset).Nonempty :=
    ⟨ω, by simp [hω, h0]⟩
  obtain ⟨omega_singleton, h₀, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image _ (fun x : ℂ ↦ ‖x‖) kernel_nonzero
  simp only [Finite.mem_toFinset, mem_sdiff, mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
    SetLike.mem_coe, mem_singleton_iff] at h₀
  refine ⟨omega_singleton, h₀.1.2, h₀.2, h₀.1.1, fun s hs0 hs1 hmem ↦ ?_⟩
  have hnorm : ‖(s : ℂ) * omega_singleton‖ = s * ‖omega_singleton‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  have hpos : 0 < ‖omega_singleton‖ := norm_pos_iff.2 h₀.2
  have h := exists_orthogonal_nilpotent_element ((s : ℂ) * omega_singleton) (by
    simp only [Finite.mem_toFinset, mem_sdiff, mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right, SetLike.mem_coe, mem_singleton_iff, hmem, and_true, mul_eq_zero,
      Complex.ofReal_eq_zero, hs0.ne', h₀.2, or_self, not_false_eq_true]
    rw [hnorm]
    nlinarith [h₀.1.1])
  rw [hnorm] at h
  nlinarith

private lemma lower_bound_on_lattice_norm (L : PeriodPair) {S : ℝ} (hS : 0 < S)
    (h₂ : ‖L.g₂‖ ≤ S ^ 2 / 12) (h₃ : ‖L.g₃‖ ≤ S ^ 3 / 216) {ω : ℂ} (h0 : ω ≠ 0)
    (exists_orthogonal_nilpotent_element : ∀ s : ℝ, 0 < s → s < 1 → (s : ℂ) * ω ∉ L.lattice) :
    4 ≤ ‖ω‖ ^ 2 * (‖L.weierstrassP (ω / 2)‖ + S / 8) := by
  set A := ‖L.weierstrassP (ω / 2)‖ + S / 8 with hA
  have h_num_ne_zero : 0 < A := by positivity
  have h_omega_norm_pos : 0 < ‖ω‖ := norm_pos_iff.2 h0
  by_contra hlt
  push Not at hlt
  set γ := ‖ω‖ * √A with hγ
  have h_diag_bound : 0 ≤ γ := by positivity
  have h_gamma_sq : γ ^ 2 = ‖ω‖ ^ 2 * A := by rw [hγ, mul_pow, Real.sq_sqrt h_num_ne_zero.le]
  have bounded_shift_3 : γ < 2 := by nlinarith
  set K := A / (1 - γ / 2) ^ 2 with hK
  have hnot : ∀ u : ℝ, 0 ≤ u → u < 1 / 2 → ((1 / 2 - u : ℝ) : ℂ) * ω ∉ L.lattice :=
    fun u hu0 hu1 ↦ exists_orthogonal_nilpotent_element _ (by linarith) (by linarith)
  have hderiv : ∀ u : ℝ, 0 ≤ u → u < 1 / 2 →
      HasDerivAt (fun u : ℝ ↦ L.weierstrassP (((1 / 2 - u : ℝ) : ℂ) * ω))
        (L.derivWeierstrassP (((1 / 2 - u : ℝ) : ℂ) * ω) * (-ω)) u := by
    intro u hu0 hu1
    have h1 : HasDerivAt (fun u : ℝ ↦ ((1 / 2 - u : ℝ) : ℂ) * ω) (-ω) u := by
      have := (((hasDerivAt_id u).const_sub (1 / 2)).ofReal_comp).mul_const ω
      exact this.congr_deriv (by simp)
    have h2 : HasDerivAt L.weierstrassP (L.derivWeierstrassP (((1 / 2 - u : ℝ) : ℂ) * ω))
        (((1 / 2 - u : ℝ) : ℂ) * ω) := by
      have hd := L.differentiableOn_weierstrassP.differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds (hnot u hu0 hu1))
      have := hd.hasDerivAt
      rwa [L.deriv_weierstrassP] at this
    exact h2.comp u h1
  have hbound : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 →
      ‖L.weierstrassP (((1 / 2 - t : ℝ) : ℂ) * ω)‖ ≤ K := by
    intro t height_of_finite_family_nonneg height_eq_one_when_in_ring
    have hD : ∀ u ∈ Icc (0 : ℝ) t, 0 < 1 - γ * u := by
      intro u hu
      nlinarith [hu.1, hu.2, mul_le_mul_of_nonneg_left hu.2 h_diag_bound]
    have norm_deriv_boundary_ineq := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (a := 0) (b := t)
      (f := fun u : ℝ ↦ L.weierstrassP (((1 / 2 - u : ℝ) : ℂ) * ω))
      (f' := fun u ↦ L.derivWeierstrassP (((1 / 2 - u : ℝ) : ℂ) * ω) * (-ω))
      (B := fun u ↦ A / (1 - γ * u) ^ 2 - S / 8) (B' := fun u ↦ 2 * γ * A / (1 - γ * u) ^ 3)
      (fun u hu ↦ (hderiv u hu.1 (by linarith [hu.2])).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u hu.1 (by linarith [hu.2])).hasDerivWithinAt) ?_ ?_ ?_ ?_
      (right_mem_Icc.2 height_of_finite_family_nonneg)
    · have h_diff_det_2 := hD t (right_mem_Icc.2 height_of_finite_family_nonneg)
      have hle : A / (1 - γ * t) ^ 2 ≤ K := by
        rw [hK]
        apply div_le_div_of_nonneg_left h_num_ne_zero.le (by nlinarith)
        apply pow_le_pow_left₀ (by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_left height_eq_one_when_in_ring.le h_diag_bound]
      linarith
    · simp only [sub_zero, mul_zero, one_pow, div_one]
      rw [hA]
      have : ((1 / 2 : ℝ) : ℂ) * ω = ω / 2 := by push_cast; ring_nf
      rw [this]
      linarith
    · refine ContinuousOn.sub (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
        continuousOn_const
      intro u hu
      exact pow_ne_zero _ (hD u hu).ne'
    · intro u hu
      have h_dual_deriv_2 := hD u (Ico_subset_Icc_self hu)
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 - γ * u) ^ 2) (2 * (1 - γ * u) * (-γ)) u := by
        have := (((hasDerivAt_id u).const_mul γ).const_sub 1).pow 2
        exact this.congr_deriv (by simp)
      have h2 := ((hasDerivAt_const u A).div h1 (pow_ne_zero _ h_dual_deriv_2.ne')).sub_const (S / 8)
      refine (h2.congr_deriv ?_).hasDerivWithinAt
      field_simp
      ring_nf
    · intro u hu heq
      have h_dual_deriv_2 := hD u (Ico_subset_Icc_self hu)
      have hsq := derivative_weierstrass_p_norm_bound L hS h₂ h₃ (hnot u hu.1 (by linarith [hu.2]))
      rw [heq] at hsq
      rw [norm_mul, norm_neg]
      have h_pos_5 : 0 < 2 * γ * A / (1 - γ * u) ^ 3 := by
        have h_sigma_gamma_pos : 0 < γ := by positivity
        positivity
      apply lt_of_pow_lt_pow_left₀ 2 h_pos_5.le
      have e1 : (A / (1 - γ * u) ^ 2 - S / 8 + S / 8) = A / (1 - γ * u) ^ 2 := by ring
      rw [e1] at hsq
      have e2 : (2 * γ * A / (1 - γ * u) ^ 3) ^ 2 = 4 * (A / (1 - γ * u) ^ 2) ^ 3 * ‖ω‖ ^ 2 := by
        field_simp
        rw [h_gamma_sq]
        ring_nf
      rw [e2, mul_pow]
      exact mul_lt_mul_of_pos_right hsq (by positivity)
  set E := L.weierstrassPExcept 0 with hE
  have hcont : ContinuousAt E 0 :=
    ((L.differentiableOn_weierstrassPExcept 0).differentiableAt
      (L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))).continuousAt
  obtain ⟨δ, hδ, h_degree_preservation⟩ := Metric.continuousAt_iff.1 hcont 1 one_pos
  set R := K + ‖E 0‖ + 1 with hR
  have h_r_nonneg : 0 < R := by positivity
  set s := min (1 / 2) (min (δ / (2 * ‖ω‖)) (1 / (‖ω‖ * (R + 1)))) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hsδ : s * ‖ω‖ < δ := by
    have : s ≤ δ / (2 * ‖ω‖) := (min_le_right _ _).trans (min_le_left _ _)
    calc s * ‖ω‖ ≤ δ / (2 * ‖ω‖) * ‖ω‖ := by gcongr
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  have h_rs_bound : s * ‖ω‖ * (R + 1) ≤ 1 := by
    have : s ≤ 1 / (‖ω‖ * (R + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc s * ‖ω‖ * (R + 1) ≤ 1 / (‖ω‖ * (R + 1)) * ‖ω‖ * (R + 1) := by gcongr
      _ = 1 := by field_simp
  set w : ℂ := (s : ℂ) * ω with hw
  have hwn : ‖w‖ = s * ‖ω‖ := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  have h_ne_zero_6 : 0 < ‖w‖ := by rw [hwn]; positivity
  have hP : L.weierstrassP w = E w + 1 / w ^ 2 := by
    have h := L.weierstrassPExcept_add 0 w
    simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero] at h
    rw [← h, hE]
  have monic_power_data : ‖E w‖ ≤ ‖E 0‖ + 1 := by
    have := h_degree_preservation (x := w) (by rw [dist_zero_right]; linarith)
    rw [dist_eq_norm] at this
    calc ‖E w‖ = ‖(E w - E 0) + E 0‖ := by ring_nf
      _ ≤ ‖E w - E 0‖ + ‖E 0‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hinv : R < ‖1 / w ^ 2‖ := by
    rw [norm_div, norm_one, norm_pow, hwn, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hs0 h_omega_norm_pos]
  have hK' := hbound (1 / 2 - s) (by linarith) (by linarith)
  have hw' : ((1 / 2 - (1 / 2 - s) : ℝ) : ℂ) * ω = w := by rw [hw]; congr 1; push_cast; ring_nf
  rw [hw', hP] at hK'
  have := norm_sub_norm_le (1 / w ^ 2) (-(E w))
  rw [sub_neg_eq_add, norm_neg, add_comm] at this
  linarith

theorem lattice_norm_lower_bound_valuation_height_bounds_5 (W : WeierstrassCurve ℂ) (L : PeriodPair) (hW : period_pair_matches_invariants W L)
    (hs : 0 < curve_invariant_max_norm W) (ω : ℂ) (hω : ω ∈ L.lattice) (h0 : ω ≠ 0) :
    3 * curve_invariant_max_norm W ^ (-(1 / 12 : ℝ)) ≤ ‖ω‖ := by
  set S := curve_invariant_max_norm W ^ ((6 : ℕ) : ℝ)⁻¹ with h_s_def_3
  have hS : 0 < S := Real.rpow_pos_of_pos hs _
  have c6_norm_bound : S ^ 6 = curve_invariant_max_norm W := Real.rpow_inv_natCast_pow hs.le (by norm_num)
  have h_c_sq_bound : ‖W.c₄‖ ≤ S ^ 2 := by
    have : ‖W.c₄‖ ^ 3 ≤ (S ^ 2) ^ 3 := by
      rw [← pow_mul, c6_norm_bound]
      exact le_max_left _ _
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
  have h_c6_eq : ‖W.c₆‖ ≤ S ^ 3 := by
    have : ‖W.c₆‖ ^ 2 ≤ (S ^ 3) ^ 2 := by
      rw [← pow_mul, c6_norm_bound]
      exact le_max_right _ _
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
  have h₂ : ‖L.g₂‖ ≤ S ^ 2 / 12 := by
    rw [hW.1, norm_div]
    norm_num
    linarith
  have h₃ : ‖L.g₃‖ ≤ S ^ 3 / 216 := by
    rw [hW.2, norm_div]
    norm_num
    linarith
  obtain ⟨omega_singleton, h_extra_42, h_val_bound_9, hle, exists_orthogonal_nilpotent_element⟩ := minimal_lattice_point_exists L hω h0
  have key := lower_bound_on_lattice_norm L hS h₂ h₃ h_val_bound_9 exists_orthogonal_nilpotent_element
  have half_r_s_eq : omega_singleton / 2 ∉ L.lattice := by
    have := exists_orthogonal_nilpotent_element (1 / 2) (by norm_num) (by norm_num)
    convert this using 1
    push_cast
    ring_nf
  have hd : L.derivWeierstrassP (omega_singleton / 2) = 0 := by
    have h1 : L.derivWeierstrassP (omega_singleton / 2 - omega_singleton) = L.derivWeierstrassP (omega_singleton / 2) :=
      L.derivWeierstrassP_sub_coe (omega_singleton / 2) ⟨omega_singleton, h_extra_42⟩
    rw [show omega_singleton / 2 - omega_singleton = -(omega_singleton / 2) by ring, L.derivWeierstrassP_neg] at h1
    linear_combination -h1 / 2
  have bounded_integral_power_and_root : 4 * L.weierstrassP (omega_singleton / 2) ^ 3 - L.g₂ * L.weierstrassP (omega_singleton / 2) - L.g₃ = 0 := by
    have := L.derivWeierstrassP_sq _ half_r_s_eq
    rw [hd] at this
    linear_combination -this
  have he := root_cubic_norm_bound L hS h₂ h₃ bounded_integral_power_and_root
  have h_card_sum_2 : ‖omega_singleton‖ ^ 2 ≤ ‖ω‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h_sub_ne_zero : 9 ≤ ‖ω‖ ^ 2 * S := by
    have h1 : ‖omega_singleton‖ ^ 2 * (‖L.weierstrassP (omega_singleton / 2)‖ + S / 8) ≤ ‖omega_singleton‖ ^ 2 * (13 * S / 40) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right h_card_sum_2 hS.le]
  set r := curve_invariant_max_norm W ^ (-(1 / 12 : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs _
  have norm_inv_two_real_le_one : r ^ 2 * S = 1 := by
    rw [hr, h_s_def_3, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    norm_num
  have h3 : (3 * r) ^ 2 ≤ ‖ω‖ ^ 2 := by
    have e : ‖ω‖ ^ 2 = ‖ω‖ ^ 2 * S * r ^ 2 := by linear_combination (-‖ω‖ ^ 2) * norm_inv_two_real_le_one
    nlinarith [mul_le_mul_of_nonneg_right h_sub_ne_zero (sq_nonneg r)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3

end valuation_height_bounds_4
