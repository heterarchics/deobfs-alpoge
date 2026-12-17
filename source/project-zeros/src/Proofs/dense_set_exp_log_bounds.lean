module

public import Proofs.sieve_density_frobenius

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology NumberField


theorem tendsto_t_exp_neg_at_top {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t * rexp (-a * t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha)).const_mul a⁻¹
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, id, pow_one, neg_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem tendsto_exp_neg_at_top {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => rexp (-a * t)) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr
    fun t => ?_
  simp only [Function.comp_apply, id, neg_mul]

theorem dense_set_log_ratio_bound {𝒬 : Set ℕ} (h : set_has_positive_density_lower_bound 𝒬) {A η σ : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hσ : 0 < σ) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, ∃ q' ∈ 𝒬,
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ rexp (A * t) ≤ q' ∧ (q' : ℝ) ≤ rexp (B * t) ∧
        rexp (-σ * t) ≤ Real.log ((q' : ℝ) / q) ∧ Real.log ((q' : ℝ) / q) ≤ η := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  have h_j_bound_2 : ∀ᶠ t : ℝ in atTop,
      (|B| / η * t + 1) * (2 * rexp (-σ * t) + rexp (-A * t)) < c := by
    have hlim := (((tendsto_t_exp_neg_at_top hσ).const_mul 2).add
      (tendsto_t_exp_neg_at_top hA)).const_mul (|B| / η) |>.add
      (((tendsto_exp_neg_at_top hσ).const_mul 2).add (tendsto_exp_neg_at_top hA))
    simp only [mul_zero, add_zero] at hlim
    exact (hlim.congr fun t => by ring).eventually (gt_mem_nhds hc)
  filter_upwards [tendsto_exp_atTop.eventually hab, h_j_bound_2, eventually_ge_atTop (0 : ℝ)]
    with t hsum hlt height_of_finite_family_nonneg
  rw [← Real.exp_mul, ← Real.exp_mul] at hsum
  by_contra hno
  push Not at hno
  set ρ := rexp (-σ * t) with hρ
  have h_delta_bound_3 : 0 < ρ := Real.exp_pos _
  have rho_cont_diff : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set kf : ℕ → ℕ := fun q => ⌊Real.log q / η⌋₊ with hkf
  have hmem : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ q ∈ 𝒬 := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨?_, ?_, hq.2⟩
    · rw [mul_comm]
      exact Nat.ceil_le.mp hq.1.1
    · rw [mul_comm]
      exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.2
  have hmaps : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      kf q ∈ Finset.range (⌊|B| * t / η⌋₊ + 1) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hmem q hq
    have zero_character_bounded_denominator : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) h1
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    have nonvanishing_log_representation : Real.log q ≤ B * t := by
      rw [← Real.log_exp (B * t)]
      exact Real.log_le_log zero_character_bounded_denominator h2
    have hBt : B * t ≤ |B| * t := mul_le_mul_of_nonneg_right (le_abs_self B) height_of_finite_family_nonneg
    exact div_le_div_of_nonneg_right (nonvanishing_log_representation.trans hBt) hη.le
  have last_component_7 : ∀ k : ℕ,
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤ 2 * ρ + rexp (-A * t) := by
    intro k
    set G := ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
      (fun q => kf q = k) with hG
    rcases G.eq_empty_or_nonempty with h_min_spec | kernel_nonzero_2
    · rw [h_min_spec, Finset.sum_empty]
      positivity
    set m := G.min' kernel_nonzero_2 with hm
    have subgroup_index_finite : m ∈ G := Finset.min'_mem G kernel_nonzero_2
    have isderm_implies_homogeneity := (Finset.mem_filter.mp subgroup_index_finite).1
    obtain ⟨hm1, -, h_m_ne_zero_2⟩ := hmem m isderm_implies_homogeneity
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm1
    have hle : ∀ q ∈ G, m ≤ q ∧ q ≤ ⌊(m : ℝ) * rexp ρ⌋₊ := by
      intro q group_decomp_witness
      have lie_basis_def := (Finset.mem_filter.mp group_decomp_witness).1
      have q_in_weight_submodule := (Finset.mem_filter.mp group_decomp_witness).2
      have main_conjunction_third_group_holds := (Finset.mem_filter.mp subgroup_index_finite).2
      obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, h_mem_3⟩ := hmem q lie_basis_def
      have integrality_iff_real_cast : m ≤ q := Finset.min'_le G q group_decomp_witness
      refine ⟨integrality_iff_real_cast, ?_⟩
      by_contra hgt
      push Not at hgt
      have zero_character_bounded_denominator : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) integral_valued_implies_bounded_denominator
      have hlt' : (m : ℝ) * rexp ρ < q := (Nat.floor_lt (by positivity)).mp hgt
      have h_log_decomposition : 0 ≤ Real.log m := Real.log_nonneg (by
        have : (1 : ℝ) ≤ rexp (A * t) := Real.one_le_exp (by positivity)
        linarith)
      have h_log_inverse_eq : 0 ≤ Real.log q := Real.log_nonneg (by
        have : (1 : ℝ) ≤ rexp (A * t) := Real.one_le_exp (by positivity)
        linarith)
      have rho_lt_min : ρ < Real.log ((q : ℝ) / m) := by
        rw [Real.lt_log_iff_exp_lt (div_pos zero_character_bounded_denominator hm0), lt_div_iff₀ hm0, mul_comm]
        exact hlt'
      have eta_bound : Real.log ((q : ℝ) / m) < η := by
        rw [Real.log_div zero_character_bounded_denominator.ne' hm0.ne']
        have e1 := (Nat.floor_eq_iff (div_nonneg h_log_inverse_eq hη.le)).mp q_in_weight_submodule
        have e2 := (Nat.floor_eq_iff (div_nonneg h_log_decomposition hη.le)).mp main_conjunction_third_group_holds
        have : Real.log q / η - Real.log m / η < 1 := by linarith [e1.2, e2.1]
        rw [← sub_div, div_lt_one hη] at this
        exact this
      have := hno m h_m_ne_zero_2 q h_mem_3 hm1 (by linarith [(hmem m isderm_implies_homogeneity).2.1]) integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one rho_lt_min.le
      linarith
    calc ∑ q ∈ G, (1 : ℝ) / q ≤ ∑ q ∈ G, (1 : ℝ) / m := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact one_div_le_one_div_of_le hm0 (by exact_mod_cast (hle q hq).1)
      _ = G.card / m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Finset.Icc m ⌊(m : ℝ) * rexp ρ⌋₊).card / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          exact_mod_cast Finset.card_le_card fun q hq =>
            Finset.mem_Icc.mpr (hle q hq)
      _ ≤ ((m : ℝ) * rexp ρ + 1 - m) / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          have floor_ineq : m ≤ ⌊(m : ℝ) * rexp ρ⌋₊ + 1 := by
            have := (hle m subgroup_index_finite).2
            omega
          rw [Nat.card_Icc, Nat.cast_sub floor_ineq, Nat.cast_add, Nat.cast_one]
          have := Nat.floor_le (by positivity : (0 : ℝ) ≤ m * rexp ρ)
          linarith
      _ = (rexp ρ - 1) + 1 / m := by field_simp; ring
      _ ≤ 2 * ρ + rexp (-A * t) := by
          have h1 : rexp ρ - 1 ≤ 2 * ρ := by
            have := Real.abs_exp_sub_one_le (x := ρ) (by rw [abs_of_pos h_delta_bound_3]; exact rho_cont_diff)
            rw [abs_of_pos h_delta_bound_3] at this
            exact (le_abs_self _).trans this
          have h2 : 1 / (m : ℝ) ≤ rexp (-A * t) := by
            rw [neg_mul, Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (Real.exp_pos _) hm1
          linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hsum
  have h_sum_bound_15 : ∑ k ∈ Finset.range (⌊|B| * t / η⌋₊ + 1),
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤
      (|B| / η * t + 1) * (2 * ρ + rexp (-A * t)) := by
    refine (Finset.sum_le_sum fun k _ => last_component_7 k).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ |B| * t / η)
    push_cast
    have e : |B| * t / η = |B| / η * t := by ring
    linarith
  linarith

theorem set_has_positive_density_lower_bound.dense_set_exp_upper_bound {𝒬 : Set ℕ} (h : set_has_positive_density_lower_bound 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hab] with t hsum
  rw [← Real.exp_mul, ← Real.exp_mul] at hsum
  have kernel_nonzero_2 : ∑ q ∈ Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊ with q ∈ 𝒬, (1 : ℝ) / q ≠ 0 :=
    (lt_of_lt_of_le hc hsum).ne'
  obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero_2
  rw [Finset.mem_filter, Finset.mem_Icc] at hq
  refine ⟨q, hq.2, ?_, ?_⟩
  · rw [mul_comm]
    exact Nat.ceil_le.mp hq.1.1
  · rw [mul_comm]
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.2

end additive_combinatorics_sieve
