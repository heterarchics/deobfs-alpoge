module
public import Proofs.derivative_height_conjectures

@[expose] public section

namespace valuation_height_bounds_4

open PeriodPair MeasureTheory Set Filter Topology

private noncomputable def conjugate_period_pair (L : PeriodPair) : PeriodPair where
  ω₁ := starRingEnd ℂ L.ω₁
  ω₂ := starRingEnd ℂ L.ω₂
  indep := LinearIndependent.pair_iff.2 fun s t h => LinearIndependent.pair_iff.1 L.indep s t (by
    simpa [Complex.real_smul] using congrArg (starRingEnd ℂ) h)

private lemma conjugate_lattice_membership {L : PeriodPair} {z : ℂ} :
    z ∈ (conjugate_period_pair L).lattice ↔ starRingEnd ℂ z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, conjugate_period_pair]
  exact ⟨fun ⟨m, n, h⟩ => ⟨m, n, by simp [← h]⟩,
    fun ⟨m, n, h⟩ => ⟨m, n, by rw [← Complex.conj_conj z, ← h]; simp⟩⟩

private lemma conjugate_generating_sequence (L : PeriodPair) (n : ℕ) :
    (conjugate_period_pair L).G n = starRingEnd ℂ (L.G n) := by
  let e : L.lattice ≃ (conjugate_period_pair L).lattice :=
    ⟨fun l => ⟨starRingEnd ℂ l, conjugate_lattice_membership.2 (by simp)⟩,
      fun l => ⟨starRingEnd ℂ l, conjugate_lattice_membership.1 l.2⟩, fun l => by simp, fun l => by simp⟩
  rw [PeriodPair.G, PeriodPair.G, Complex.conj_tsum, ← e.tsum_eq]
  simp [e]

private lemma conjugate_sequence_terms (hrec : convolution_identity_for_eisenstein_series) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) :
    ∀ n, 3 ≤ n → starRingEnd ℂ (L.G n) = L.G n := by
  have h4 : starRingEnd ℂ (L.G 4) = L.G 4 := by
    have h : starRingEnd ℂ (60 * L.G 4) = 60 * L.G 4 := h₂
    rw [map_mul, map_ofNat] at h
    exact mul_left_cancel₀ (by norm_num) h
  have reduction_coordinate_height_dichotomy : starRingEnd ℂ (L.G 6) = L.G 6 := by
    have h : starRingEnd ℂ (140 * L.G 6) = 140 * L.G 6 := h₃
    rw [map_mul, map_ofNat] at h
    exact mul_left_cancel₀ (by norm_num) h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
  · obtain rfl : n = 2 * k := by omega
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | tk_plus_one_le
    · exact h4
    · exact reduction_coordinate_height_dichotomy
    have key : starRingEnd ℂ (((2 * k + 1) * (k - 3) : ℂ) * ((2 * k - 1) * L.G (2 * k))) =
        ((2 * k + 1) * (k - 3) : ℂ) * ((2 * k - 1) * L.G (2 * k)) := by
      rw [hrec L k tk_plus_one_le, map_mul, map_sum, map_ofNat]
      refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
      rw [Finset.mem_Icc] at hm
      simp [map_ofNat, ih (2 * m) (by omega) (by omega), ih (2 * (k - m)) (by omega) (by omega)]
    simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one] at key
    have hk : (k : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : k ≠ 3))
    have from_membership : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    have transfer_prop_a : (2 * k - 1 : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : 2 * k ≠ 1))
    exact mul_left_cancel₀ transfer_prop_a (mul_left_cancel₀ (mul_ne_zero from_membership hk) key)
  · rw [L.G_eq_zero_of_odd n ho, map_zero]

private lemma weierstrass_p_conjugate_eventually_eq (hrec : convolution_identity_for_eisenstein_series) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) :
    (fun z => L.weierstrassPExcept 0 z - (conjugate_period_pair L).weierstrassPExcept 0 z) =ᶠ[𝓝 0]
      0 := by
  have h2 := (conjugate_period_pair L).hasFPowerSeriesAt_weierstrassPExcept 0
  have h_deg : (fun i : ℕ => if i = 0 then (conjugate_period_pair L).weierstrassPExcept 0 0 else
      (i + 1) * (conjugate_period_pair L).sumInvPow 0 (i + 2)) =
      fun i : ℕ => if i = 0 then L.weierstrassPExcept 0 0 else (i + 1) * L.sumInvPow 0 (i + 2) := by
    funext i
    split_ifs with hi
    · simp
    · rw [PeriodPair.sumInvPow_zero, PeriodPair.sumInvPow_zero, conjugate_generating_sequence,
        conjugate_sequence_terms hrec L h₂ h₃ _ (by omega)]
  rw [h_deg] at h2
  have h3 := (L.hasFPowerSeriesAt_weierstrassPExcept 0).sub h2
  rw [sub_self] at h3
  filter_upwards [h3.eventually_eq_zero] with z hz
  simpa using hz

private lemma weierstrass_p_conjugate_eq (hrec : convolution_identity_for_eisenstein_series) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {z : ℂ}
    (hz : z ∉ L.lattice) (hz' : z ∉ (conjugate_period_pair L).lattice) :
    L.weierstrassP z = (conjugate_period_pair L).weierstrassP z := by
  set L' := conjugate_period_pair L
  have hc (M : PeriodPair) : (M.lattice : Set ℂ).Countable := Set.countable_coe_iff.1
    (Countable.of_equiv (ℤ × ℤ) M.latticeEquivProd.toEquiv.symm)
  have hS := ((hc L).union (hc L')).mono (sdiff_subset (t := {0}))
  have hU := (hS.isConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hF : AnalyticOnNhd ℂ (fun z => L.weierstrassPExcept 0 z - L'.weierstrassPExcept 0 z)
      (((L.lattice : Set ℂ) ∪ L'.lattice) \ {0})ᶜ := fun w hw =>
    (L.analyticOnNhd_weierstrassPExcept 0 w fun h => hw ⟨Or.inl h.1, h.2⟩).sub
      (L'.analyticOnNhd_weierstrassPExcept 0 w fun h => hw ⟨Or.inr h.1, h.2⟩)
  have norm_nonneg_z := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU (fun h => h.2 rfl)
    (weierstrass_p_conjugate_eventually_eq hrec L h₂ h₃) (fun h => h.1.elim hz hz')
  have e1 := L.weierstrassPExcept_add 0 z
  have e2 := L'.weierstrassPExcept_add 0 z
  simp only [ZeroMemClass.coe_zero] at e1 e2
  rw [← e1, ← e2, sub_eq_zero.1 norm_nonneg_z]

private lemma conjugate_lattice_subset (hrec : convolution_identity_for_eisenstein_series) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {l : ℂ}
    (hl : l ∈ (conjugate_period_pair L).lattice) : l ∈ L.lattice := by
  by_contra h_lift_mem_span
  set L' := conjugate_period_pair L
  have hnhds : ((L'.lattice : Set ℂ) \ {l} ∪ L.lattice)ᶜ ∈ 𝓝 l :=
    ((L'.isClosed_of_subset_lattice sdiff_subset).union L.isClosed_lattice).isOpen_compl.mem_nhds
      fun h => h.elim (fun h => h.2 rfl) h_lift_mem_span
  have heq : L'.weierstrassP =ᶠ[𝓝[≠] l] L.weierstrassP := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz h_eval_vanishes
    exact (weierstrass_p_conjugate_eq hrec L h₂ h₃ (fun h => hz (Or.inr h))
      (fun h => hz (Or.inl ⟨h, h_eval_vanishes⟩))).symm
  have hnn := (L.analyticOnNhd_weierstrassP l h_lift_mem_span).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr heq, L'.order_weierstrassP l hl] at hnn
  exact absurd hnn (by decide)

private lemma lattice_closed_under_conjugation (hrec : convolution_identity_for_eisenstein_series) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {z : ℂ}
    (hz : z ∈ L.lattice) : starRingEnd ℂ z ∈ L.lattice :=
  conjugate_lattice_subset hrec L h₂ h₃ (by rw [conjugate_lattice_membership, Complex.conj_conj]; exact hz)

private def lattice_conjugation_equiv (L : PeriodPair) (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) :
    L.lattice ≃ L.lattice where
  toFun l := ⟨starRingEnd ℂ l, hL l l.2⟩
  invFun l := ⟨starRingEnd ℂ l, hL l l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

private lemma weierstrass_p_conjugation_commutes (L : PeriodPair)
    (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.weierstrassP z) := by
  rw [weierstrassP, weierstrassP, Complex.conj_tsum, ← (lattice_conjugation_equiv L hL).tsum_eq]
  exact tsum_congr fun l => by simp [lattice_conjugation_equiv]

private lemma deriv_weierstrass_p_conjugation_commutes (L : PeriodPair)
    (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.derivWeierstrassP z) := by
  rw [derivWeierstrassP, derivWeierstrassP, map_neg, Complex.conj_tsum,
    ← (lattice_conjugation_equiv L hL).tsum_eq]
  exact congrArg _ (tsum_congr fun l => by simp [lattice_conjugation_equiv, map_ofNat])

private lemma deriv_weierstrass_p_half_period_zero (L : PeriodPair) {h : ℂ} (h2 : 2 * h ∈ L.lattice) :
    L.derivWeierstrassP h = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
  rw [show h - ((⟨2 * h, h2⟩ : L.lattice) : ℂ) = -h by simp; ring,
    L.derivWeierstrassP_neg] at h1
  linear_combination -h1 / 2

private lemma cubic_two_roots_sum_identity {g₂ g₃ x y : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hxy : x ≠ y) : 4 * (x ^ 2 + x * y + y ^ 2) = g₂ := by
  have h : (x - y) * (4 * (x ^ 2 + x * y + y ^ 2) - g₂) = 0 := by linear_combination hx - hy
  linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hxy)

private lemma cubic_three_roots_sum_zero {g₂ g₃ x y z : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hz : 4 * z ^ 3 - g₂ * z - g₃ = 0) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : x + y + z = 0 := by
  have h : (y - z) * (x + y + z) = 0 := by
    linear_combination (cubic_two_roots_sum_identity hx hy hxy - cubic_two_roots_sum_identity hx hz hxz) / 4
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hyz)

private lemma cubic_root_nondegeneracy {g₂ g₃ x y z : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hz : 4 * z ^ 3 - g₂ * z - g₃ = 0) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : 12 * x ^ 2 - g₂ ≠ 0 ∧ g₂ - 3 * x ^ 2 ≠ 0 := by
  have h1 := cubic_two_roots_sum_identity hx hy hxy
  have hs := cubic_three_roots_sum_zero hx hy hz hxy hxz hyz
  constructor
  · rw [show 12 * x ^ 2 - g₂ = 4 * (x - y) * (x - z) by linear_combination h1 + 4 * (x - y) * hs]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 hxy)) (sub_ne_zero.2 hxz)
  · rw [show g₂ - 3 * x ^ 2 = (y - z) ^ 2 by linear_combination -h1 + (x + 3 * y - z) * hs]
    exact pow_ne_zero 2 (sub_ne_zero.2 hyz)

private lemma rational_combination_not_in_lattice (L : PeriodPair) {α β : ℚ} {z : ℂ} (hz : z = α * L.ω₁ + β * L.ω₂)
    (h : ¬ (α.den = 1 ∧ β.den = 1)) : z ∉ L.lattice :=
  hz ▸ mul_ω₁_add_mul_ω₂_mem_lattice.not.mpr h

private lemma weierstrass_p_cubic_at_critical_point (L : PeriodPair) {h : ℂ} (hh : h ∉ L.lattice)
    (hd : L.derivWeierstrassP h = 0) :
    4 * L.weierstrassP h ^ 3 - L.g₂ * L.weierstrassP h - L.g₃ = 0 := by
  linear_combination -L.derivWeierstrassP_sq h hh + L.derivWeierstrassP h * hd

private lemma cubic_root_lifted_to_half_period (hF : weierstrass_p_surjectivity_and_fiber_structure) (L : PeriodPair) {x : ℂ}
    (hx : 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0) :
    ∃ h : ℂ, h ∉ L.lattice ∧ 2 * h ∈ L.lattice ∧ L.weierstrassP h = x ∧
      ∃ y z : ℂ, 4 * y ^ 3 - L.g₂ * y - L.g₃ = 0 ∧ 4 * z ^ 3 - L.g₂ * z - L.g₃ = 0 ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have n₁ : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have n₂ : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have n₃ : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice :=
    rational_combination_not_in_lattice L (α := 1 / 2) (β := 1 / 2) (by push_cast; ring) (by norm_num)
  have double_half_eq_self : ∀ w ∈ L.lattice, 2 * (w / 2) ∈ L.lattice := fun w hw => by
    rwa [mul_div_cancel₀ _ two_ne_zero]
  have m₁ := double_half_eq_self _ L.ω₁_mem_lattice
  have m₂ := double_half_eq_self _ L.ω₂_mem_lattice
  have m₃ := double_half_eq_self _ (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
  have ne : ∀ {z w : ℂ}, z ∉ L.lattice → w ∉ L.lattice → z - w ∉ L.lattice →
      z + w ∉ L.lattice → L.weierstrassP z ≠ L.weierstrassP w :=
    fun hz hw h1 h2 h => ((hF L).2 _ hz _ hw h).elim h1 h2
  have d₁₂ := ne n₁ n₂ (rational_combination_not_in_lattice L (α := 1 / 2) (β := -1 / 2) (by push_cast; ring)
    (by norm_num)) (rational_combination_not_in_lattice L (α := 1 / 2) (β := 1 / 2) (by push_cast; ring) (by norm_num))
  have h_dist_bound := ne n₁ n₃ (rational_combination_not_in_lattice L (α := 0) (β := -1 / 2) (by push_cast; ring)
    (by norm_num)) (rational_combination_not_in_lattice L (α := 1) (β := 1 / 2) (by push_cast; ring) (by norm_num))
  have d₂₃ := ne n₂ n₃ (rational_combination_not_in_lattice L (α := -1 / 2) (β := 0) (by push_cast; ring)
    (by norm_num)) (rational_combination_not_in_lattice L (α := 1 / 2) (β := 1) (by push_cast; ring) (by norm_num))
  have r₁ := weierstrass_p_cubic_at_critical_point L n₁ (deriv_weierstrass_p_half_period_zero L m₁)
  have r₂ := weierstrass_p_cubic_at_critical_point L n₂ (deriv_weierstrass_p_half_period_zero L m₂)
  have r₃ := weierstrass_p_cubic_at_critical_point L n₃ (deriv_weierstrass_p_half_period_zero L m₃)
  by_cases hx₁ : x = L.weierstrassP (L.ω₁ / 2)
  · exact ⟨_, n₁, m₁, hx₁.symm, _, _, r₂, r₃, hx₁ ▸ d₁₂, hx₁ ▸ h_dist_bound, d₂₃⟩
  by_cases hx₂ : x = L.weierstrassP (L.ω₂ / 2)
  · exact ⟨_, n₂, m₂, hx₂.symm, _, _, r₁, r₃, hx₂ ▸ d₁₂.symm, hx₂ ▸ d₂₃, h_dist_bound⟩
  have hx₃ : x = L.weierstrassP ((L.ω₁ + L.ω₂) / 2) := by
    by_contra hx₃
    have h' := cubic_three_roots_sum_zero hx r₂ r₃ hx₂ hx₃ d₂₃
    exact hx₁ (by linear_combination h' - cubic_three_roots_sum_zero r₁ r₂ r₃ d₁₂ h_dist_bound d₂₃)
  exact ⟨_, n₃, m₃, hx₃.symm, _, _, r₁, r₂, hx₃ ▸ h_dist_bound.symm, hx₃ ▸ d₂₃.symm, d₁₂⟩

private lemma critical_point_is_half_period (hF : weierstrass_p_surjectivity_and_fiber_structure) (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) (h : L.derivWeierstrassP z = 0) : 2 * z ∈ L.lattice := by
  obtain ⟨w, hw, exists_lift_with_decomposition, hwz, -⟩ := cubic_root_lifted_to_half_period hF L (weierstrass_p_cubic_at_critical_point L hz h)
  rcases (hF L).2 z hz w hw hwz.symm with h1 | h1
  · convert add_mem (add_mem h1 h1) exists_lift_with_decomposition using 1; ring
  · convert sub_mem (add_mem h1 h1) exists_lift_with_decomposition using 1; ring

private lemma weierstrass_p_half_lattice_nonzero (hF : weierstrass_p_surjectivity_and_fiber_structure) (L : PeriodPair) {h : ℂ}
    (hh : h ∉ L.lattice) (h2 : 2 * h ∈ L.lattice) :
    12 * L.weierstrassP h ^ 2 - L.g₂ ≠ 0 ∧ L.g₂ - 3 * L.weierstrassP h ^ 2 ≠ 0 := by
  have hr := weierstrass_p_cubic_at_critical_point L hh (deriv_weierstrass_p_half_period_zero L h2)
  obtain ⟨-, -, -, -, y, z, hy, hz, hxy, hxz, hyz⟩ := cubic_root_lifted_to_half_period hF L hr
  exact cubic_root_nondegeneracy hr hy hz hxy hxz hyz

private lemma integral_inverse_sqrt_polynomial_equals_interval {P f f' : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ t ∈ Ioc 0 a, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Ioo 0 a, f' t ≠ 0)
    (h_fprime_eval_unit : ContinuousOn f' (Ioo 0 a)) (hsq : ∀ t ∈ Ioo 0 a, f' t ^ 2 = P (f t))
    (hlim : Tendsto f (𝓝[>] 0) atTop) :
    (∀ x ∈ Ioi (f a), 0 < P x) ∧ IntegrableOn (fun x => (√(P x))⁻¹) (Ioi (f a)) ∧
      ∫ x in Ioi (f a), (√(P x))⁻¹ = a := by
  have hcont : ContinuousOn f (Ioc 0 a) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hsub : Ioo 0 a ⊆ Ioc 0 a := Ioo_subset_Ioc_self
  have hneg : ∀ t ∈ Ioo 0 a, f' t < 0 := by
    by_contra! hcon
    obtain ⟨t₀, ht₀, h_t0_le_quarter⟩ := hcon
    have hpos : ∀ t ∈ Ioo 0 a, 0 < f' t := fun t ht => by
      by_contra! hle
      obtain ⟨s, hs, hs0⟩ := isPreconnected_Ioo.intermediate_value ht ht₀ h_fprime_eval_unit ⟨hle, h_t0_le_quarter⟩
      exact hf' s hs hs0
    have hmono : StrictMonoOn f (Ioc 0 a) :=
      strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ioc 0 a) hcont
        (fun t ht => (hf t (hsub (by simpa using ht))).hasDerivWithinAt)
        (fun t ht => hpos t (by simpa using ht))
    obtain ⟨t, height_eq_one_when_in_ring, height_of_pair_u_one⟩ :=
      ((hlim.eventually_gt_atTop (f (a / 2))).and (Ioo_mem_nhdsGT (half_pos ha))).exists
    have : f t < f (a / 2) := hmono ⟨height_of_pair_u_one.1, by linarith [height_of_pair_u_one.2]⟩ ⟨half_pos ha, by linarith⟩ height_of_pair_u_one.2
    linarith
  have hanti : StrictAntiOn f (Ioc 0 a) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ioc 0 a) hcont
      (fun t ht => (hf t (hsub (by simpa using ht))).hasDerivWithinAt)
      (fun t ht => hneg t (by simpa using ht))
  have h_adjoin_mem : a ∈ Ioc 0 a := ⟨ha, le_rfl⟩
  have himage : f '' Ioo 0 a = Ioi (f a) := by
    ext x
    refine ⟨fun ⟨t, ht, hx⟩ => hx ▸ hanti (hsub ht) h_adjoin_mem ht.2, fun hx => ?_⟩
    obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ := ((hlim.eventually_gt_atTop x).and (Ioo_mem_nhdsGT ha)).exists
    obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' pfaffian_as_determinant_of_submatrix.2.le
      (hcont.mono fun t ht => ⟨lt_of_lt_of_le pfaffian_as_determinant_of_submatrix.1 ht.1, ht.2⟩) ⟨le_of_lt hx, hs1.le⟩
    exact ⟨t, ⟨lt_of_lt_of_le pfaffian_as_determinant_of_submatrix.1 ht.1,
      lt_of_le_of_ne ht.2 fun h => by subst h; exact (ne_of_gt hx) htx.symm⟩, htx⟩
  have hderiv : ∀ t ∈ Ioo 0 a, HasDerivWithinAt f (f' t) (Ioo 0 a) t :=
    fun t ht => (hf t (hsub ht)).hasDerivWithinAt
  have hinj : InjOn f (Ioo 0 a) := (hanti.mono hsub).injOn
  have house_one_le_one_house_function_and_theta_polynomials : EqOn (fun t => |f' t| • (√(P (f t)))⁻¹) (fun _ => (1 : ℝ)) (Ioo 0 a) := by
    intro t ht
    dsimp only
    rw [smul_eq_mul, ← hsq t ht, Real.sqrt_sq_eq_abs, mul_inv_cancel₀ (abs_ne_zero.2 (hf' t ht))]
  refine ⟨?_, ?_, ?_⟩
  · rw [← himage]
    rintro x ⟨t, ht, rfl⟩
    rw [← hsq t ht]
    have := hf' t ht
    positivity
  · rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact (integrableOn_const (by simp) (by simp)).congr_fun house_one_le_one_house_function_and_theta_polynomials.symm measurableSet_Ioo
  · rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioo house_one_le_one_house_function_and_theta_polynomials]
    simp [ha.le]

private lemma m_bius_image_half_line_is_interval {a b c : ℝ} (hcb : c < b) (hba : b < a) :
    (fun x => c + (a - c) * (b - c) * (x - c)⁻¹) '' Ioi a = Ioo c b := by
  have hk : 0 < (a - c) * (b - c) := mul_pos (by linarith) (by linarith)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : a < x := hx
    have h1 : 0 < x - c := by linarith
    have h2 := mul_pos hk (inv_pos.2 h1)
    have h3 : (a - c) * (b - c) * (x - c)⁻¹ < b - c := by
      rw [← div_eq_mul_inv, div_lt_iff₀ h1]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hy : 0 < y - c := by linarith
    refine ⟨c + (a - c) * (b - c) * (y - c)⁻¹, ?_, ?_⟩
    · have h3 : a - c < (a - c) * (b - c) * (y - c)⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hy]
        nlinarith
      exact mem_Ioi.2 (by linarith)
    · have hy' : y - c ≠ 0 := hy.ne'
      have hk' : (a - c) * (b - c) ≠ 0 := hk.ne'
      simp only [add_sub_cancel_left]
      rw [mul_inv ((a - c) * (b - c)), inv_inv, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
      ring

private lemma integral_cubic_sqrt_substitution {a b c : ℝ} (hcb : c < b) (hba : b < a)
    (hi : IntegrableOn (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioi a)) :
    IntegrableOn (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioo c b) ∧
      ∫ x in Ioo c b, (√(4 * (x - a) * (x - b) * (x - c)))⁻¹ =
        ∫ x in Ioi a, (√(4 * (x - a) * (x - b) * (x - c)))⁻¹ := by
  have hk : 0 < (a - c) * (b - c) := mul_pos (by linarith) (by linarith)
  have hderiv : ∀ x ∈ Ioi a, HasDerivWithinAt (fun x => c + (a - c) * (b - c) * (x - c)⁻¹)
      ((a - c) * (b - c) * (-1 / (x - c) ^ 2)) (Ioi a) x := by
    intro x hx
    have hx0 : x - c ≠ 0 := by have : a < x := hx; linarith
    have := ((((hasDerivAt_id x).sub_const c).inv hx0).const_mul ((a - c) * (b - c))).const_add c
    simpa using this.hasDerivWithinAt
  have hinj : InjOn (fun x => c + (a - c) * (b - c) * (x - c)⁻¹) (Ioi a) := by
    intro x hx y hy hxy
    have := inv_injective (mul_left_cancel₀ hk.ne' (add_left_cancel hxy))
    linarith
  have existence_special_eigenvector : EqOn (fun x => |(a - c) * (b - c) * (-1 / (x - c) ^ 2)| •
      (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (c + (a - c) * (b - c) * (x - c)⁻¹))
      (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioi a) := by
    intro x hx
    have hx0 : 0 < x - c := by have : a < x := hx; linarith
    have h1 : 4 * (c + (a - c) * (b - c) * (x - c)⁻¹ - a) *
        (c + (a - c) * (b - c) * (x - c)⁻¹ - b) * (c + (a - c) * (b - c) * (x - c)⁻¹ - c) =
        ((a - c) * (b - c) / (x - c) ^ 2) ^ 2 * (4 * (x - a) * (x - b) * (x - c)) := by
      field_simp
      ring
    have h2 : |(a - c) * (b - c) * (-1 / (x - c) ^ 2)| = (a - c) * (b - c) / (x - c) ^ 2 := by
      rw [abs_mul, abs_of_pos hk, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      ring
    have h4 : 0 < (a - c) * (b - c) / (x - c) ^ 2 := by positivity
    simp only [smul_eq_mul]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h4.le, h2, mul_inv,
      mul_inv_cancel_left₀ h4.ne']
  constructor
  · rw [← m_bius_image_half_line_is_interval hcb hba,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact hi.congr_fun existence_special_eigenvector.symm measurableSet_Ioi
  · rw [← m_bius_image_half_line_is_interval hcb hba,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact setIntegral_congr_fun measurableSet_Ioi existence_special_eigenvector

theorem period_formula_implication_chain_valuation_height_bounds_5_2 : period_formula_implication_chain_valuation_height_bounds_5_3 := by
  intro hF hrec W L Ω hL sym_implies
  set g₂ : ℝ := W.c₄ / 12 with g2_def_eq
  set g₃ : ℝ := W.c₆ / 216 with g3_def
  have hg₂ : L.g₂ = (g₂ : ℂ) := by rw [hL.1, WeierstrassCurve.map_c₄]; simp [g2_def_eq]
  have hg₃ : L.g₃ = (g₃ : ℂ) := by rw [hL.2, WeierstrassCurve.map_c₆]; simp [g3_def]
  clear_value g₂ g₃
  have hconj : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice := fun z hz => lattice_closed_under_conjugation hrec L
    (by rw [hg₂, Complex.conj_ofReal]) (by rw [hg₃, Complex.conj_ofReal]) hz
  have h_weierstrass_real : ∀ t : ℝ, L.weierstrassP t = ((L.weierstrassP t).re : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.mp (by simpa using (weierstrass_p_conjugation_commutes L hconj t).symm)).symm
  have h_deriv_real : ∀ t : ℝ, L.derivWeierstrassP t = ((L.derivWeierstrassP t).re : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.mp (by simpa using (deriv_weierstrass_p_conjugation_commutes L hconj t).symm)).symm
  have hasFDeriv_re_of_hasDerivAt : ∀ z ∈ L.lattice, ((2 * z.re : ℝ) : ℂ) ∈ L.lattice := fun z hz => by
    rw [← Complex.add_conj]; exact add_mem hz (hconj z hz)
  obtain ⟨r, hr0, h_r_in_l⟩ : ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) ∈ L.lattice := by
    by_contra hno
    push Not at hno
    have h1 : L.ω₁.re = 0 := by
      by_contra h; exact hno _ (mul_ne_zero two_ne_zero h) (hasFDeriv_re_of_hasDerivAt _ L.ω₁_mem_lattice)
    have h2 : L.ω₂.re = 0 := by
      by_contra h; exact hno _ (mul_ne_zero two_ne_zero h) (hasFDeriv_re_of_hasDerivAt _ L.ω₂_mem_lattice)
    have hp := LinearIndependent.pair_iff.1 L.indep
    obtain ⟨ha, hb⟩ := hp L.ω₂.im (-L.ω₁.im) (by
      apply Complex.ext <;> simp [Complex.real_smul, h1, h2]
      ring)
    have hω : L.ω₁ = 0 := Complex.ext h1 (by simpa using hb)
    have := (hp 1 0 (by simp [hω])).1
    norm_num at this
  have h_omega_ne_zero : Ω ≠ 0 := by
    rintro rfl; obtain ⟨n, hn⟩ := (sym_implies r).1 h_r_in_l; exact hr0 (by simpa using hn)
  have h_abs_pos : 0 < |Ω| := abs_pos.2 h_omega_ne_zero
  have omega_in_lattice : ((|Ω| : ℝ) : ℂ) ∈ L.lattice := by
    refine (sym_implies _).2 ?_
    rcases abs_choice Ω with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨-1, by rw [h]; simp⟩
  have hnot : ∀ t : ℝ, 0 < t → t < |Ω| → (t : ℂ) ∉ L.lattice := by
    intro t h0 h1 hmem
    obtain ⟨n, rfl⟩ := (sym_implies t).1 hmem
    rcases eq_or_ne n 0 with rfl | hn
    · simp at h0
    have h_coeff_eq_8 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have : |(n : ℝ) * Ω| = |(n : ℝ)| * |Ω| := abs_mul _ _
    rw [abs_of_pos h0] at this
    nlinarith
  set a : ℝ := |Ω| / 2 with ha_def
  have ha : 0 < a := by positivity
  have not_in_lattice_ioc : ∀ t ∈ Ioc 0 a, (t : ℂ) ∉ L.lattice := fun t ht => hnot t ht.1 (by linarith [ht.2])
  set P : ℝ → ℝ := fun x => 4 * x ^ 3 - g₂ * x - g₃ with h_p_def_2
  set f : ℝ → ℝ := fun t => (L.weierstrassP t).re with hf_def
  set f' : ℝ → ℝ := fun t => (L.derivWeierstrassP t).re with h_f_def
  have h_has_deriv : ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z :=
    fun z hz => by simpa using (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  have hf : ∀ t ∈ Ioc 0 a, HasDerivAt f (f' t) t := fun t ht =>
    (h_has_deriv _ (not_in_lattice_ioc t ht)).real_of_complex
  have f_sq_eq_p_f : ∀ t : ℝ, (t : ℂ) ∉ L.lattice → f' t ^ 2 = P (f t) := by
    intro t ht
    have h := L.derivWeierstrassP_sq _ ht
    rw [h_weierstrass_real t, h_deriv_real t, hg₂, hg₃] at h; exact_mod_cast h
  have hsq : ∀ t ∈ Ioo 0 a, f' t ^ 2 = P (f t) := fun t ht =>
    f_sq_eq_p_f t (not_in_lattice_ioc t (Ioo_subset_Ioc_self ht))
  have hf' : ∀ t ∈ Ioo 0 a, f' t ≠ 0 := by
    intro t ht h0
    have hz : L.derivWeierstrassP t = 0 := by rw [h_deriv_real t]; simpa [h_f_def] using h0
    have h2 := critical_point_is_half_period hF L (not_in_lattice_ioc t (Ioo_subset_Ioc_self ht)) hz
    exact hnot (2 * t) (by linarith [ht.1]) (by linarith [ht.2]) (by push_cast; exact h2)
  have h_fprime_eval_unit : ContinuousOn f' (Ioo 0 a) := by
    have hc : ContinuousOn L.derivWeierstrassP L.latticeᶜ :=
      L.differentiableOn_derivWeierstrassP.continuousOn
    exact Complex.continuous_re.comp_continuousOn (hc.comp Complex.continuous_ofReal.continuousOn
      fun t ht => not_in_lattice_ioc t (Ioo_subset_Ioc_self ht))
  have hlim : Tendsto f (𝓝[>] 0) atTop := by
    have hE : ∀ t : ℝ, t ≠ 0 → f t = (L.weierstrassPExcept 0 t).re + (t⁻¹) ^ 2 := by
      intro t ht
      have h := L.weierstrassPExcept_add ⟨0, zero_mem _⟩ (t : ℂ)
      simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero] at h
      simp only [hf_def, ← h]
      simp [inv_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    have hc : Tendsto (fun t : ℝ => (L.weierstrassPExcept 0 t).re) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (L.weierstrassPExcept 0) ((0 : ℝ) : ℂ) := by
        simpa using (L.analyticAt_weierstrassPExcept 0).continuousAt
      have h2 := (Complex.continuous_re.continuousAt.comp
        (h1.comp Complex.continuous_ofReal.continuousAt)).tendsto
      simp only [Function.comp_def, Complex.ofReal_zero, weierstrassPExcept_zero,
        Complex.zero_re] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hi : Tendsto (fun t : ℝ => (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_inv_nhdsGT_zero
    refine (hc.add_atTop hi).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hE t (ne_of_gt ht)).symm
  obtain ⟨hpos, hint, heq⟩ := integral_inverse_sqrt_polynomial_equals_interval ha hf hf' h_fprime_eval_unit hsq hlim
  set e : ℝ := f a with euler_eval_def
  have main_implication_one_holds_number_theoretic_transfer : 2 * (a : ℂ) ∈ L.lattice := by
    convert omega_in_lattice using 1; simp only [ha_def]; push_cast; ring
  have h_a_le_l : (a : ℂ) ∉ L.lattice := not_in_lattice_ioc a ⟨ha, le_rfl⟩
  have hPe : P e = 0 := by
    have h := f_sq_eq_p_f a h_a_le_l
    rw [show f' a = 0 by simp [h_f_def, deriv_weierstrass_p_half_period_zero L main_implication_one_holds_number_theoretic_transfer]] at h; linarith
  have kernel_nonzero := weierstrass_p_half_lattice_nonzero hF L h_a_le_l main_implication_one_holds_number_theoretic_transfer
  rw [h_weierstrass_real a, hg₂] at kernel_nonzero
  have hne1 : 12 * e ^ 2 - g₂ ≠ 0 := by
    intro h; apply kernel_nonzero.1; simp only [euler_eval_def, hf_def] at h ⊢; exact_mod_cast h
  have hne2 : g₂ - 3 * e ^ 2 ≠ 0 := by
    intro h; apply kernel_nonzero.2; simp only [euler_eval_def, hf_def] at h ⊢; exact_mod_cast h
  have h_g3_expr : g₃ = 4 * e ^ 3 - g₂ * e := by simp only [h_p_def_2] at hPe; linarith
  have hΔ : W.Δ = (g₂ - 3 * e ^ 2) * (12 * e ^ 2 - g₂) ^ 2 := by
    have hc := W.c_relation
    rw [show W.c₄ = 12 * g₂ by rw [g2_def_eq]; ring, show W.c₆ = 216 * g₃ by rw [g3_def]; ring,
      h_g3_expr] at hc
    linear_combination (1 / 1728 : ℝ) * hc
  have htwo : ∀ x, weierstrass_cubic_polynomial W x = P (x + W.b₂ / 12) := by
    intro x
    simp only [weierstrass_cubic_polynomial, h_p_def_2, g2_def_eq, g3_def, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring
  have hshift : real_archimedean_height_factor W = 2 * ∫ y in {y | 0 < P y}, (√(P y))⁻¹ := by
    rw [real_archimedean_height_factor]
    congr 1
    simp_rw [htwo]
    exact (measurePreserving_add_right volume (W.b₂ / 12)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) (fun y => (√(P y))⁻¹) {y | 0 < P y}
  rw [hshift]
  rcases lt_or_gt_of_ne hne2 with hneg | sqrt_pos_proof
  · have hS : {y | 0 < P y} = Ioi e := by
      ext y
      have hQ : 0 < 4 * y ^ 2 + 4 * e * y + 4 * e ^ 2 - g₂ := by nlinarith [sq_nonneg (2 * y + e)]
      have hfac : P y = (y - e) * (4 * y ^ 2 + 4 * e * y + 4 * e ^ 2 - g₂) := by
        simp only [h_p_def_2]; rw [h_g3_expr]; ring
      simp only [mem_ofPred_eq, mem_Ioi, hfac]
      rw [mul_pos_iff_of_pos_right hQ, sub_pos]
    have delta_nonpos : ¬ 0 < W.Δ := by
      rw [hΔ]; exact not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _))
    rw [hS, heq, ha_def]; simp only [delta_nonpos, ↓reduceIte]; ring
  · set s : ℝ := √(g₂ - 3 * e ^ 2) with h_sigma_over_sqrt_m
    have hs : 0 < s := Real.sqrt_pos.2 sqrt_pos_proof
    have pfaffian_as_determinant_of_submatrix : s ^ 2 = g₂ - 3 * e ^ 2 := Real.sq_sqrt sqrt_pos_proof.le
    set b : ℝ := -e / 2 + s / 2 with b_def_3
    set c : ℝ := -e / 2 - s / 2 with h_c_def_3
    have hfac : ∀ y, P y = 4 * (y - e) * (y - b) * (y - c) := by
      intro y; simp only [h_p_def_2, b_def_3, h_c_def_3]; rw [h_g3_expr]; linear_combination (y - e) * pfaffian_as_determinant_of_submatrix
    have hcb : c < b := by simp only [b_def_3, h_c_def_3]; linarith
    have hbe : b < e := by
      rcases lt_or_ge b e with h | h
      · exact h
      · exfalso
        rcases h.lt_or_eq with h' | h'
        · have := hpos b h'; rw [hfac] at this; simp at this
        · apply hne1
          have : 12 * e ^ 2 - g₂ = 4 * (e - b) * (e - c) := by
            simp only [b_def_3, h_c_def_3]; linear_combination pfaffian_as_determinant_of_submatrix
          rw [this, h']; ring
    have hS : {y | 0 < P y} = Ioo c b ∪ Ioi e := by
      ext y
      simp only [mem_ofPred_eq, mem_union, mem_Ioo, mem_Ioi, hfac]
      constructor
      · intro h
        by_contra hn
        push Not at hn
        rcases le_or_gt y c with h1 | h1
        · have := mul_nonneg (mul_nonneg (sub_nonneg.2 hn.2) (sub_nonneg.2 (h1.trans hcb.le)))
            (sub_nonneg.2 h1)
          nlinarith
        · have h2 := hn.1 h1
          have := mul_nonneg (mul_nonneg (sub_nonneg.2 hn.2) (sub_nonneg.2 h2))
            (sub_nonneg.2 h1.le)
          nlinarith
      · rintro (⟨h1, h2⟩ | h)
        · have := mul_pos (mul_pos (sub_pos.2 (h2.trans hbe)) (sub_pos.2 h2)) (sub_pos.2 h1)
          nlinarith
        · have := mul_pos (mul_pos (sub_pos.2 h) (sub_pos.2 (hbe.trans h)))
            (sub_pos.2 ((hcb.trans hbe).trans h))
          nlinarith
    have h_sum_elim_eq : (fun y => (√(P y))⁻¹) = fun y => (√(4 * (y - e) * (y - b) * (y - c)))⁻¹ :=
      funext fun y => by rw [hfac]
    rw [h_sum_elim_eq] at hint heq
    obtain ⟨h_integrable_product, heq2⟩ := integral_cubic_sqrt_substitution hcb hbe hint
    have h_delta_abs_pos : 0 < W.Δ := by
      rw [hΔ]; exact mul_pos sqrt_pos_proof (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne1).symm)
    rw [hS, h_sum_elim_eq, setIntegral_union _ measurableSet_Ioi h_integrable_product hint, heq2, heq, ha_def]
    · simp only [h_delta_abs_pos, ↓reduceIte]; ring
    · exact Set.disjoint_left.2 fun y hy hy' => by
        simp only [mem_Ioo, mem_Ioi] at hy hy'; linarith [hy.2]

end valuation_height_bounds_4
