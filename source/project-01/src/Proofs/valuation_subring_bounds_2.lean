import Proofs.transcendence_valuation_cover

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open Polynomial E291425

noncomputable section

theorem A.valuation_subring_mul_lt_one (O : ValuationSubring dual_algebraic_closure_Q) {a b : O.ValueGroup} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem A.valuation_subring_member_le_one (O : ValuationSubring dual_algebraic_closure_Q) {x : dual_algebraic_closure_Q} (hx : x ∈ O) : O.valuation x ≤ 1 :=
  (O.valuation_le_one_iff x).2 hx

theorem A.valuation_coprime_to_p_is_one (O : ValuationSubring dual_algebraic_closure_Q) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : dual_algebraic_closure_Q) < 1) {n : ℕ}
    (hn : ¬ p ∣ n) : O.valuation (n : dual_algebraic_closure_Q) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have h1 : (u : dual_algebraic_closure_Q) * p + (w : dual_algebraic_closure_Q) * n = 1 := by exact_mod_cast huw
  refine le_antisymm (A.valuation_subring_member_le_one O (natCast_mem O n)) (not_lt.1 fun hlt => ?_)
  have h2 : O.valuation ((u : dual_algebraic_closure_Q) * p + (w : dual_algebraic_closure_Q) * n) < 1 := by
    refine O.valuation.map_add_lt ?_ ?_
    · rw [O.valuation.map_mul, mul_comm]; exact A.valuation_subring_mul_lt_one O h (A.valuation_subring_member_le_one O (intCast_mem O u))
    · rw [O.valuation.map_mul, mul_comm]; exact A.valuation_subring_mul_lt_one O hlt (A.valuation_subring_member_le_one O (intCast_mem O w))
  rw [h1, O.valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem A.valuation_is_power_of_p_valuation (O : ValuationSubring dual_algebraic_closure_Q) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : dual_algebraic_closure_Q) < 1) {n : ℕ}
    (hn : n ≠ 0) : ∃ e : ℕ, O.valuation (n : dual_algebraic_closure_Q) = O.valuation (p : dual_algebraic_closure_Q) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  exact ⟨e, by rw [Nat.cast_mul, Nat.cast_pow, O.valuation.map_mul, O.valuation.map_pow,
    A.valuation_coprime_to_p_is_one   O hp h hn', mul_one]⟩

theorem A.valuation_of_integer_is_power_of_prime (O : ValuationSubring dual_algebraic_closure_Q) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : dual_algebraic_closure_Q) < 1) {N : ℤ}
    (hN : N ≠ 0) : ∃ e : ℕ, O.valuation (N : dual_algebraic_closure_Q) = O.valuation (p : dual_algebraic_closure_Q) ^ e := by
  obtain ⟨e, he⟩ := A.valuation_is_power_of_p_valuation O hp h (Int.natAbs_ne_zero.2 hN)
  refine ⟨e, ?_⟩
  rcases Int.natAbs_eq N with h' | h'
  · rw [h', Int.cast_natCast]; exact he
  · rw [h', Int.cast_neg, Int.cast_natCast, O.valuation.map_neg]; exact he

theorem A.aeval_of_ring_element_stays_in_ring (O : ValuationSubring dual_algebraic_closure_Q) {y : dual_algebraic_closure_Q} (hy : y ∈ O) (Q : ℤ[X]) : aeval y Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => zsmul_mem (pow_mem hy i) _

theorem A.valuation_of_ring_element_bounded_below (O : ValuationSubring dual_algebraic_closure_Q) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : dual_algebraic_closure_Q) < 1) {y : dual_algebraic_closure_Q}
    (hy : y ∈ O) (hy0 : y ≠ 0) : ∃ K : ℕ, O.valuation (p : dual_algebraic_closure_Q) ^ K ≤ O.valuation y := by
  obtain ⟨P, hP0, h_deriv_approx⟩ : IsAlgebraic ℤ y :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ dual_algebraic_closure_Q).2 (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero] at hPQ hQ
  rw [X_dvd_iff] at hQ
  have q_in_witt_ideal : aeval y Q = 0 := by
    rw [hPQ, map_mul, map_pow, aeval_X] at h_deriv_approx
    exact (mul_eq_zero.1 h_deriv_approx).resolve_left (pow_ne_zero _ hy0)
  have key : ((Q.coeff 0 : ℤ) : dual_algebraic_closure_Q) = -(y * aeval y Q.divX) := by
    have h3 := congrArg (aeval y) (X_mul_divX_add Q)
    rw [map_add, map_mul, aeval_X, aeval_C, q_in_witt_ideal, eq_intCast] at h3
    linear_combination h3
  obtain ⟨e, he⟩ := A.valuation_of_integer_is_power_of_prime O hp h hQ
  refine ⟨e, ?_⟩
  rw [← he, key, O.valuation.map_neg, O.valuation.map_mul]
  exact mul_le_of_le_one_right' (A.valuation_subring_member_le_one O (A.aeval_of_ring_element_stays_in_ring O hy _))

theorem A.root_of_monic_poly_with_ring_coeffs_in_ring (O : ValuationSubring dual_algebraic_closure_Q) {χ : dual_algebraic_closure_Q[X]} (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ O) {a : dual_algebraic_closure_Q}
    (ha : χ.eval a = 0) : a ∈ O := by
  by_contra hao
  have h1 : 1 < O.valuation a := not_le.1 fun h' => hao ((O.valuation_le_one_iff a).1 h')
  have hsum := ha
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hsum
  rcases Nat.eq_zero_or_pos χ.natDegree with h0 | h0
  · rw [h0, Finset.sum_range_zero, pow_zero, zero_add] at hsum; exact one_ne_zero hsum
  have hb : O.valuation (∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i) ≤
      O.valuation a ^ (χ.natDegree - 1) := by
    refine O.valuation.map_sum_le fun i hi => ?_
    rw [O.valuation.map_mul, O.valuation.map_pow]
    rw [Finset.mem_range] at hi
    exact (mul_le_of_le_one_left' (A.valuation_subring_member_le_one O (hc i))).trans (pow_le_pow_right₀ h1.le (by omega))
  have he : a ^ χ.natDegree = -∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i := by
    linear_combination hsum
  have h2 : O.valuation a ^ (χ.natDegree - 1) * O.valuation a ≤ O.valuation a ^ (χ.natDegree - 1) * 1 := by
    rw [mul_one, ← pow_succ, Nat.sub_add_cancel h0, ← O.valuation.map_pow, he, O.valuation.map_neg]; exact hb
  have kernel_nonzero : O.valuation a ^ (χ.natDegree - 1) ≠ 0 := pow_ne_zero _ (lt_trans zero_lt_one h1).ne'
  exact absurd (le_of_mul_le_mul_left h2 (zero_lt_iff.2 kernel_nonzero)) (not_le.2 h1)

def A.valuation_values_are_powers (O : ValuationSubring dual_algebraic_closure_Q) (p : ℕ) (E : Subfield dual_algebraic_closure_Q) : Prop :=
  ∀ x ∈ E, x ≠ 0 → ∃ k : ℤ, O.valuation x = O.valuation (p : dual_algebraic_closure_Q) ^ k

def A.intersection_subring (O : ValuationSubring dual_algebraic_closure_Q) (E : Subfield dual_algebraic_closure_Q) : Subring dual_algebraic_closure_Q := E.toSubring ⊓ O.toSubring

theorem A.mem_intersection_iff_x (O : ValuationSubring dual_algebraic_closure_Q) {E : Subfield dual_algebraic_closure_Q} {x : dual_algebraic_closure_Q} : x ∈ A.intersection_subring O E ↔ x ∈ E ∧ x ∈ O :=
  Subring.mem_inf

def A.eval_poly_at_element (O : ValuationSubring dual_algebraic_closure_Q) (E : Subfield dual_algebraic_closure_Q) (a : dual_algebraic_closure_Q) (g : (A.intersection_subring O E)[X]) : dual_algebraic_closure_Q :=
  g.eval₂ (A.intersection_subring O E).subtype a

theorem A.eval_poly_in_ring_if_element_in_ring (O : ValuationSubring dual_algebraic_closure_Q) {E : Subfield dual_algebraic_closure_Q} {a : dual_algebraic_closure_Q} (ha : a ∈ O) (g : (A.intersection_subring O E)[X]) :
    A.eval_poly_at_element O E a g ∈ O := by
  rw [A.eval_poly_at_element, eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((A.mem_intersection_iff_x O).1 (g.coeff i).2).2 (pow_mem ha i)

theorem A.div_by_small_prime_stays_in_intersection (O : ValuationSubring dual_algebraic_closure_Q) {p : ℕ} (hp : p.Prime) (h_selector_def : O.valuation (p : dual_algebraic_closure_Q) < 1)
    {E : Subfield dual_algebraic_closure_Q} (hE : A.valuation_values_are_powers O p E) {x : dual_algebraic_closure_Q} (hx : x ∈ A.intersection_subring O E) (ratio_le_sum_cross : O.valuation x < 1) :
    x / p ∈ A.intersection_subring O E := by
  rw [A.mem_intersection_iff_x] at hx ⊢
  refine ⟨div_mem hx.1 (natCast_mem E p), ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, zero_div]; exact O.zero_mem
  obtain ⟨k, hk⟩ := hE x hx.1 hx0
  have hp0 : O.valuation (p : dual_algebraic_closure_Q) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have h_val_le_one_2 : O.valuation (p : dual_algebraic_closure_Q) ≤ 1 := A.valuation_subring_member_le_one O (natCast_mem O p)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at hk
    rcases m with _ | m
    · rw [pow_zero] at hk; rw [hk] at ratio_le_sum_cross; exact absurd ratio_le_sum_cross (lt_irrefl _)
    · apply (O.valuation_le_one_iff _).1
      rw [map_div₀, hk, pow_succ, mul_div_cancel_right₀ _ hp0]
      exact pow_le_one₀ zero_le' h_val_le_one_2
  · exfalso
    rw [zpow_neg, zpow_natCast] at hk
    have h1 : O.valuation x * O.valuation (p : dual_algebraic_closure_Q) ^ m = 1 := by rw [hk, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
    exact absurd h1 (ne_of_lt (A.valuation_subring_mul_lt_one O ratio_le_sum_cross (pow_le_one₀ zero_le' h_val_le_one_2)))

theorem A.poly_coefficients_small_divisible_by_p (O : ValuationSubring dual_algebraic_closure_Q) {p : ℕ} (hp : p.Prime) (h_selector_def : O.valuation (p : dual_algebraic_closure_Q) < 1)
    {E : Subfield dual_algebraic_closure_Q} (hE : A.valuation_values_are_powers O p E) (g : (A.intersection_subring O E)[X]) (hg : ∀ i, O.valuation (g.coeff i : dual_algebraic_closure_Q) < 1) :
    ∃ r : (A.intersection_subring O E)[X], g = C (p : A.intersection_subring O E) * r := by
  refine ⟨∑ i ∈ g.support, monomial i ⟨(g.coeff i : dual_algebraic_closure_Q) / p, A.div_by_small_prime_stays_in_intersection O hp h_selector_def hE (g.coeff i).2 (hg i)⟩, ?_⟩
  conv_lhs => rw [g.as_sum_support]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul_monomial]
  congr 1
  apply Subtype.ext
  show (g.coeff i : dual_algebraic_closure_Q) = (p : dual_algebraic_closure_Q) * ((g.coeff i : dual_algebraic_closure_Q) / p)
  have hp0 : (p : dual_algebraic_closure_Q) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  field_simp

theorem A.minimal_degree_poly_coefficients_small (O : ValuationSubring dual_algebraic_closure_Q) {E : Subfield dual_algebraic_closure_Q} {a : dual_algebraic_closure_Q} (ha : a ∈ O)
    (μ : (A.intersection_subring O E)[X])
    (exists_orthogonal_nilpotent_element : ∀ μ' : (A.intersection_subring O E)[X], μ'.Monic → O.valuation (A.eval_poly_at_element O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (ρ : (A.intersection_subring O E)[X]) (h_rho_cond : ρ.natDegree < μ.natDegree) (h_scaled_variance : O.valuation (A.eval_poly_at_element O E a ρ) < 1) :
    ∀ i, O.valuation (ρ.coeff i : dual_algebraic_closure_Q) < 1 := by
  classical
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  obtain ⟨i₀, hi₀⟩ := kernel_nonzero
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = ρ.support.filter fun i => O.valuation (ρ.coeff i : dual_algebraic_closure_Q) = 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, t = ρ.support.filter fun i => ¬ O.valuation (ρ.coeff i : dual_algebraic_closure_Q) = 1 := ⟨_, rfl⟩
  obtain ⟨sigma_tendsto_at_top, h_det_norm_lower_bound⟩ : ∃ b : (A.intersection_subring O E)[X], b = ∑ i ∈ s, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  obtain ⟨bounded_cover_monotone, h_b_eq_monomial_sum⟩ : ∃ b : (A.intersection_subring O E)[X], b = ∑ i ∈ t, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  have hsplit : ρ = sigma_tendsto_at_top + bounded_cover_monotone := by
    rw [h_det_norm_lower_bound, h_b_eq_monomial_sum, hs, ht, Finset.sum_filter_add_sum_filter_not]; exact ρ.as_sum_support
  have h_deg : ∀ n, sigma_tendsto_at_top.coeff n = if n ∈ s then ρ.coeff n else 0 := by
    intro n; rw [h_det_norm_lower_bound, finset_sum_coeff]; simp only [coeff_monomial]; exact Finset.sum_ite_eq' s n _
  have h_coeff_valuation : ∀ i ∈ s, ρ.coeff i ≠ 0 ∧ O.valuation (ρ.coeff i : dual_algebraic_closure_Q) = 1 := fun i hi => by
    rw [hs, Finset.mem_filter, mem_support_iff] at hi; exact hi
  have h_i0_in_s : i₀ ∈ s := by
    have h1 : O.valuation (ρ.coeff i₀ : dual_algebraic_closure_Q) = 1 :=
      le_antisymm (A.valuation_subring_member_le_one O ((A.mem_intersection_iff_x O).1 (ρ.coeff i₀).2).2) hi₀
    rw [hs, Finset.mem_filter, mem_support_iff]
    refine ⟨fun h0 => ?_, h1⟩
    rw [h0] at h1; simp at h1
  have sigma_ne_zero_2 : sigma_tendsto_at_top ≠ 0 := fun h0 => by
    have h2 := h_deg i₀
    rw [h0, coeff_zero, if_pos h_i0_in_s] at h2
    exact (h_coeff_valuation i₀ h_i0_in_s).1 h2.symm
  have hd : sigma_tendsto_at_top.natDegree ∈ s := by
    by_contra hn
    have h2 := h_deg sigma_tendsto_at_top.natDegree
    rw [if_neg hn] at h2
    exact (leadingCoeff_ne_zero.2 sigma_ne_zero_2) h2
  have hlc : sigma_tendsto_at_top.leadingCoeff = ρ.coeff sigma_tendsto_at_top.natDegree := by rw [leadingCoeff, h_deg, if_pos hd]
  obtain ⟨-, h_mem_result⟩ := h_coeff_valuation _ hd
  have hc0 : (ρ.coeff sigma_tendsto_at_top.natDegree : dual_algebraic_closure_Q) ≠ 0 := fun h0 => by
    rw [h0, O.valuation.map_zero] at h_mem_result; exact zero_ne_one h_mem_result
  have hu : (ρ.coeff sigma_tendsto_at_top.natDegree : dual_algebraic_closure_Q)⁻¹ ∈ A.intersection_subring O E :=
    (A.mem_intersection_iff_x O).2 ⟨inv_mem ((A.mem_intersection_iff_x O).1 (ρ.coeff sigma_tendsto_at_top.natDegree).2).1,
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h_mem_result, inv_one])⟩
  have h_nat_degree_bound_3 : (C (⟨_, hu⟩ : A.intersection_subring O E) * sigma_tendsto_at_top).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc]; exact Subtype.ext (inv_mul_cancel₀ hc0))
  have valuation_lt_one_3 : O.valuation (A.eval_poly_at_element O E a bounded_cover_monotone) < 1 := by
    rw [h_b_eq_monomial_sum, A.eval_poly_at_element, eval₂_finset_sum]
    refine O.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [eval₂_monomial, O.valuation.map_mul]
    have is_match_at : ¬ O.valuation (ρ.coeff i : dual_algebraic_closure_Q) = 1 := by rw [ht, Finset.mem_filter] at hi; exact hi.2
    have h1 : O.valuation (ρ.coeff i : dual_algebraic_closure_Q) < 1 :=
      lt_of_le_of_ne (A.valuation_subring_member_le_one O ((A.mem_intersection_iff_x O).1 (ρ.coeff i).2).2) is_match_at
    exact A.valuation_subring_mul_lt_one O h1 (A.valuation_subring_member_le_one O (pow_mem ha i))
  have valuation_lt_one_2 : O.valuation (A.eval_poly_at_element O E a sigma_tendsto_at_top) < 1 := by
    have he : A.eval_poly_at_element O E a sigma_tendsto_at_top = A.eval_poly_at_element O E a ρ - A.eval_poly_at_element O E a bounded_cover_monotone := by
      rw [eq_sub_iff_add_eq, A.eval_poly_at_element, A.eval_poly_at_element, A.eval_poly_at_element, ← eval₂_add, ← hsplit]
    rw [he]; exact lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt h_scaled_variance valuation_lt_one_3)
  have hv' : O.valuation (A.eval_poly_at_element O E a (C (⟨_, hu⟩ : A.intersection_subring O E) * sigma_tendsto_at_top)) < 1 := by
    rw [A.eval_poly_at_element, eval₂_mul, eval₂_C, O.valuation.map_mul, mul_comm]
    exact A.valuation_subring_mul_lt_one O valuation_lt_one_2 (A.valuation_subring_member_le_one O ((A.mem_intersection_iff_x O).1 hu).2)
  have total_coeff_degree : (C (⟨_, hu⟩ : A.intersection_subring O E) * sigma_tendsto_at_top).natDegree < μ.natDegree := by
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt ?_ h_rho_cond)
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [h_deg]; split_ifs
    · exact coeff_eq_zero_of_natDegree_lt hN
    · rfl
  exact absurd (exists_orthogonal_nilpotent_element _ h_nat_degree_bound_3 hv') (not_le.2 total_coeff_degree)

theorem A.division_with_p_remainder (O : ValuationSubring dual_algebraic_closure_Q) {p : ℕ} (hp : p.Prime) (h_selector_def : O.valuation (p : dual_algebraic_closure_Q) < 1)
    {E : Subfield dual_algebraic_closure_Q} (hE : A.valuation_values_are_powers O p E) {a : dual_algebraic_closure_Q} (ha : a ∈ O) (μ : (A.intersection_subring O E)[X]) (hμ : μ.Monic)
    (h_val_lt_one_10 : O.valuation (A.eval_poly_at_element O E a μ) < 1)
    (exists_orthogonal_nilpotent_element : ∀ μ' : (A.intersection_subring O E)[X], μ'.Monic → O.valuation (A.eval_poly_at_element O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (g : (A.intersection_subring O E)[X]) (hg : O.valuation (A.eval_poly_at_element O E a g) < 1) :
    ∃ q r : (A.intersection_subring O E)[X], g = μ * q + C (p : A.intersection_subring O E) * r := by
  have hμ1 : μ ≠ 1 := by
    rintro rfl
    rw [A.eval_poly_at_element, eval₂_one, O.valuation.map_one] at h_val_lt_one_10; exact lt_irrefl _ h_val_lt_one_10
  have hrv : O.valuation (A.eval_poly_at_element O E a (g %ₘ μ)) < 1 := by
    have he : A.eval_poly_at_element O E a (g %ₘ μ) = A.eval_poly_at_element O E a g - A.eval_poly_at_element O E a μ * A.eval_poly_at_element O E a (g /ₘ μ) := by
      rw [eq_sub_iff_add_eq, A.eval_poly_at_element, A.eval_poly_at_element, A.eval_poly_at_element, A.eval_poly_at_element, ← eval₂_mul, ← eval₂_add, modByMonic_add_div g μ]
    rw [he]
    refine lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt hg ?_)
    rw [O.valuation.map_mul]; exact A.valuation_subring_mul_lt_one O h_val_lt_one_10 (A.valuation_subring_member_le_one O (A.eval_poly_in_ring_if_element_in_ring O ha _))
  obtain ⟨r, hr⟩ := A.poly_coefficients_small_divisible_by_p O hp h_selector_def hE (g %ₘ μ)
    (A.minimal_degree_poly_coefficients_small O ha μ exists_orthogonal_nilpotent_element (g %ₘ μ) (natDegree_modByMonic_lt g hμ hμ1) hrv)
  exact ⟨g /ₘ μ, r, by rw [← hr, add_comm]; exact (modByMonic_add_div g μ).symm⟩

theorem A.valuation_of_nonzero_eval_is_power_of_p (O : ValuationSubring dual_algebraic_closure_Q) {p : ℕ} (hp : p.Prime) (h_selector_def : O.valuation (p : dual_algebraic_closure_Q) < 1)
    {E : Subfield dual_algebraic_closure_Q} (hE : A.valuation_values_are_powers O p E) {a : dual_algebraic_closure_Q} (ha : a ∈ O) (χ : (A.intersection_subring O E)[X]) (hχ : χ.Monic)
    (h_chi_3 : A.eval_poly_at_element O E a χ = 0) (hχ' : O.valuation (A.eval_poly_at_element O E a (derivative χ)) = 1)
    (g : (A.intersection_subring O E)[X]) (hg : A.eval_poly_at_element O E a g ≠ 0) :
    ∃ k : ℕ, O.valuation (A.eval_poly_at_element O E a g) = O.valuation (p : dual_algebraic_closure_Q) ^ k := by
  classical
  have hex : ∃ n, ∃ μ : (A.intersection_subring O E)[X], μ.Monic ∧ O.valuation (A.eval_poly_at_element O E a μ) < 1 ∧ μ.natDegree = n :=
    ⟨_, χ, hχ, by rw [h_chi_3, O.valuation.map_zero]; exact zero_lt_one, rfl⟩
  obtain ⟨μ, hμm, h_val_lt_one_10, h_mu_prop_2⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ μ' : (A.intersection_subring O E)[X], μ'.Monic → O.valuation (A.eval_poly_at_element O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree :=
    fun μ' h1 h2 => h_mu_prop_2 ▸ Nat.find_min' hex ⟨μ', h1, h2, rfl⟩
  have log_height_division_bound := A.division_with_p_remainder O hp h_selector_def hE ha μ hμm h_val_lt_one_10 exists_orthogonal_nilpotent_element
  obtain ⟨h, r₂, hχs⟩ := log_height_division_bound χ (by rw [h_chi_3, O.valuation.map_zero]; exact zero_lt_one)
  have aeval_homogeneous_scaling_independence_valuation : ∀ f₁ f₂ : (A.intersection_subring O E)[X], A.eval_poly_at_element O E a (f₁ * f₂) = A.eval_poly_at_element O E a f₁ * A.eval_poly_at_element O E a f₂ :=
    fun _ _ => by unfold A.eval_poly_at_element; simp only [eval₂_mul]
  have h_remainder_11 : ∀ f₁ f₂ : (A.intersection_subring O E)[X], A.eval_poly_at_element O E a (f₁ + f₂) = A.eval_poly_at_element O E a f₁ + A.eval_poly_at_element O E a f₂ :=
    fun _ _ => by unfold A.eval_poly_at_element; simp only [eval₂_add]
  have transcendence_linear_dependence_from_unique_derivation : ∀ f₁ f₂ : (A.intersection_subring O E)[X], A.eval_poly_at_element O E a (f₁ - f₂) = A.eval_poly_at_element O E a f₁ - A.eval_poly_at_element O E a f₂ :=
    fun _ _ => by unfold A.eval_poly_at_element; simp only [eval₂_sub]
  have valued_unique_under_divisibility : A.eval_poly_at_element O E a (C (p : A.intersection_subring O E)) = p := by rw [A.eval_poly_at_element, eval₂_C, map_natCast]
  have hp0 : O.valuation (p : dual_algebraic_closure_Q) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hh : O.valuation (A.eval_poly_at_element O E a h) = 1 := by
    refine le_antisymm (A.valuation_subring_member_le_one O (A.eval_poly_in_ring_if_element_in_ring O ha h)) (not_lt.1 fun hlt => ?_)
    have hd : derivative χ = derivative μ * h + μ * derivative h + C (p : A.intersection_subring O E) * derivative r₂ := by
      conv_lhs => rw [hχs]
      rw [derivative_add, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [hd, h_remainder_11, h_remainder_11, aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation, valued_unique_under_divisibility] at hχ'
    have h1 : O.valuation (A.eval_poly_at_element O E a (derivative μ) * A.eval_poly_at_element O E a h) < 1 := by
      rw [O.valuation.map_mul, mul_comm]; exact A.valuation_subring_mul_lt_one O hlt (A.valuation_subring_member_le_one O (A.eval_poly_in_ring_if_element_in_ring O ha _))
    have h2 : O.valuation (A.eval_poly_at_element O E a μ * A.eval_poly_at_element O E a (derivative h)) < 1 := by
      rw [O.valuation.map_mul]; exact A.valuation_subring_mul_lt_one O h_val_lt_one_10 (A.valuation_subring_member_le_one O (A.eval_poly_in_ring_if_element_in_ring O ha _))
    have h3 : O.valuation ((p : dual_algebraic_closure_Q) * A.eval_poly_at_element O E a (derivative r₂)) < 1 := by
      rw [O.valuation.map_mul]; exact A.valuation_subring_mul_lt_one O h_selector_def (A.valuation_subring_member_le_one O (A.eval_poly_in_ring_if_element_in_ring O ha _))
    have h4 := O.valuation.map_add_lt (O.valuation.map_add_lt h1 h2) h3
    rw [hχ'] at h4; exact lt_irrefl _ h4
  have key : ∀ K : ℕ, ∀ g : (A.intersection_subring O E)[X], A.eval_poly_at_element O E a g ≠ 0 →
      O.valuation (p : dual_algebraic_closure_Q) ^ K ≤ O.valuation (A.eval_poly_at_element O E a g) →
      ∃ k : ℕ, O.valuation (A.eval_poly_at_element O E a g) = O.valuation (p : dual_algebraic_closure_Q) ^ k := by
    intro K
    induction K with
    | zero =>
      intro g _ hK
      refine ⟨0, ?_⟩
      rw [pow_zero] at hK ⊢
      exact le_antisymm (A.valuation_subring_member_le_one O (A.eval_poly_in_ring_if_element_in_ring O ha g)) hK
    | succ K ih =>
      intro g hg0 hK
      by_cases h1 : O.valuation (A.eval_poly_at_element O E a g) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have hlt : O.valuation (A.eval_poly_at_element O E a g) < 1 := lt_of_le_of_ne (A.valuation_subring_member_le_one O (A.eval_poly_in_ring_if_element_in_ring O ha g)) h1
      obtain ⟨q, r₁, hgs⟩ := log_height_division_bound g hlt
      have H1 : A.eval_poly_at_element O E a g = A.eval_poly_at_element O E a μ * A.eval_poly_at_element O E a q + (p : dual_algebraic_closure_Q) * A.eval_poly_at_element O E a r₁ := by
        conv_lhs => rw [hgs]
        rw [h_remainder_11, aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation, valued_unique_under_divisibility]
      have H2 : (0 : dual_algebraic_closure_Q) = A.eval_poly_at_element O E a μ * A.eval_poly_at_element O E a h + (p : dual_algebraic_closure_Q) * A.eval_poly_at_element O E a r₂ := by
        rw [← h_chi_3]; conv_lhs => rw [hχs]
        rw [h_remainder_11, aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation, valued_unique_under_divisibility]
      have H : A.eval_poly_at_element O E a g * A.eval_poly_at_element O E a h = (p : dual_algebraic_closure_Q) * A.eval_poly_at_element O E a (r₁ * h - r₂ * q) := by
        rw [transcendence_linear_dependence_from_unique_derivation, aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation]; linear_combination A.eval_poly_at_element O E a h * H1 - A.eval_poly_at_element O E a q * H2
      have ratio_le_sum_cross : O.valuation (A.eval_poly_at_element O E a g) =
          O.valuation (p : dual_algebraic_closure_Q) * O.valuation (A.eval_poly_at_element O E a (r₁ * h - r₂ * q)) := by
        have h5 := congrArg O.valuation H
        rwa [O.valuation.map_mul, O.valuation.map_mul, hh, mul_one] at h5
      have hr0 : A.eval_poly_at_element O E a (r₁ * h - r₂ * q) ≠ 0 := by
        intro h0; rw [h0, O.valuation.map_zero, mul_zero] at ratio_le_sum_cross; exact hg0 (O.valuation.zero_iff.1 ratio_le_sum_cross)
      have hK' : O.valuation (p : dual_algebraic_closure_Q) ^ K ≤ O.valuation (A.eval_poly_at_element O E a (r₁ * h - r₂ * q)) := by
        rw [ratio_le_sum_cross, pow_succ'] at hK; exact le_of_mul_le_mul_left hK (zero_lt_iff.2 hp0)
      obtain ⟨k, hk⟩ := ih _ hr0 hK'
      exact ⟨k + 1, by rw [ratio_le_sum_cross, hk, pow_succ']⟩
  obtain ⟨K, hK⟩ := A.valuation_of_ring_element_bounded_below O hp h_selector_def (A.eval_poly_in_ring_if_element_in_ring O ha g) hg
  exact key K g hg hK

theorem A.high_power_of_prime_times_subfield_element_in_ring (O : ValuationSubring dual_algebraic_closure_Q) {p : ℕ} (hp : p.Prime) {E : Subfield dual_algebraic_closure_Q} (hE : A.valuation_values_are_powers O p E)
    {x : dual_algebraic_closure_Q} (hx : x ∈ E) : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → (p : dual_algebraic_closure_Q) ^ j * x ∈ O := by
  have h_val_le_one_2 : O.valuation (p : dual_algebraic_closure_Q) ≤ 1 := A.valuation_subring_member_le_one O (natCast_mem O p)
  have w_pow_in_ring : ∀ j : ℕ, (p : dual_algebraic_closure_Q) ^ j ∈ O := fun j => pow_mem (natCast_mem O p) j
  have hp0 : O.valuation (p : dual_algebraic_closure_Q) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  by_cases hx0 : x = 0
  · exact ⟨0, fun j _ => by rw [hx0, mul_zero]; exact O.zero_mem⟩
  obtain ⟨k, hk⟩ := hE x hx hx0
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨0, fun j _ => mul_mem (w_pow_in_ring j) ((O.valuation_le_one_iff x).1 ?_)⟩
    rw [hk, zpow_natCast]; exact pow_le_one₀ zero_le' h_val_le_one_2
  · refine ⟨n, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have he : (p : dual_algebraic_closure_Q) ^ (n + i) * x = (p : dual_algebraic_closure_Q) ^ i * ((p : dual_algebraic_closure_Q) ^ n * x) := by ring
    rw [he]
    refine mul_mem (w_pow_in_ring i) ((O.valuation_le_one_iff _).1 (le_of_eq ?_))
    rw [O.valuation.map_mul, O.valuation.map_pow, hk, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hp0)]

theorem existence_of_special_subfield (O : ValuationSubring dual_algebraic_closure_Q) (p : ℕ) (hp : p.Prime) (h : O.valuation (p : dual_algebraic_closure_Q) < 1) :
    ∃ E : Subfield dual_algebraic_closure_Q, (∀ a ∈ E, O.valuation a < 1 → O.valuation a ≤ O.valuation (p : dual_algebraic_closure_Q)) ∧
      ∀ (χ : Polynomial dual_algebraic_closure_Q) (a : dual_algebraic_closure_Q), χ.Monic → (∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) → χ.eval a = 0 →
        O.valuation (χ.derivative.eval a) = 1 → a ∈ E := by
  classical
  have hpQ : (p : dual_algebraic_closure_Q) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hp0 : O.valuation (p : dual_algebraic_closure_Q) ≠ 0 := O.valuation.ne_zero_iff.2 hpQ
  have hchain : ∀ c ⊆ {E : Subfield dual_algebraic_closure_Q | A.valuation_values_are_powers O p E}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {E : Subfield dual_algebraic_closure_Q | A.valuation_values_are_powers O p E}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro x hx hx0
    obtain ⟨z, hz, hxz⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
    exact (hc hz : A.valuation_values_are_powers O p z) x hxz hx0
  have hbase : (⊥ : IntermediateField ℚ dual_algebraic_closure_Q).toSubfield ∈ {E : Subfield dual_algebraic_closure_Q | A.valuation_values_are_powers O p E} := by
    intro x hx hx0
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    have hq : q ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
    obtain ⟨e₁, he₁⟩ := A.valuation_of_integer_is_power_of_prime O hp h (Rat.num_ne_zero.2 hq)
    obtain ⟨e₂, he₂⟩ := A.valuation_is_power_of_p_valuation O hp h q.den_nz
    refine ⟨(e₁ : ℤ) - e₂, ?_⟩
    rw [eq_ratCast, Rat.cast_def, map_div₀, he₁, he₂, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  obtain ⟨E, -, he_exists⟩ := zorn_le_nonempty₀ _ hchain _ hbase
  have hE : A.valuation_values_are_powers O p E := he_exists.1
  refine ⟨E, fun x hx ratio_le_sum_cross => ?_, fun χ a hm hc hr hd => ?_⟩
  · by_cases hx0 : x = 0
    · rw [hx0, O.valuation.map_zero]; exact zero_le'
    have h_x_ne_zero : x ∈ O := (O.valuation_le_one_iff x).1 ratio_le_sum_cross.le
    have h1 := A.div_by_small_prime_stays_in_intersection O hp h hE ((A.mem_intersection_iff_x O).2 ⟨hx, h_x_ne_zero⟩) ratio_le_sum_cross
    have h2 : O.valuation (x / p) ≤ 1 := A.valuation_subring_member_le_one O ((A.mem_intersection_iff_x O).1 h1).2
    have h3 : x = x / p * p := (div_mul_cancel₀ x hpQ).symm
    rw [h3, O.valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  · have h_aeval_integral : a ∈ O := A.root_of_monic_poly_with_ring_coeffs_in_ring O hm (fun i => (hc i).2) hr
    have hsub : (χ.coeffs : Set dual_algebraic_closure_Q) ⊆ A.intersection_subring O E := fun c hc' => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc'
      exact (A.mem_intersection_iff_x O).2 (hc n)
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (χ.toSubring (A.intersection_subring O E) hsub).map (A.intersection_subring O E).subtype = χ := map_toSubring _ _ _
    have h_derivation_degree : (χ.toSubring (A.intersection_subring O E) hsub).Monic := (monic_toSubring _ _ _).2 hm
    have aeval_homogeneous_scaling_independence_valuation : ∀ f : (A.intersection_subring O E)[X], A.eval_poly_at_element O E a f = (f.map (A.intersection_subring O E).subtype).eval a :=
      fun f => (eval_map _ _).symm
    have h_chi_3 : A.eval_poly_at_element O E a (χ.toSubring (A.intersection_subring O E) hsub) = 0 := by rw [aeval_homogeneous_scaling_independence_valuation, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]; exact hr
    have chi_differentiable_at : O.valuation (A.eval_poly_at_element O E a (derivative (χ.toSubring (A.intersection_subring O E) hsub))) = 1 := by
      rw [aeval_homogeneous_scaling_independence_valuation, ← derivative_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]; exact hd
    have hT : ∀ y ∈ Subring.closure (insert a (E : Set dual_algebraic_closure_Q)),
        ∃ g : (A.intersection_subring O E)[X], ∃ m : ℕ, (p : dual_algebraic_closure_Q) ^ m * y = A.eval_poly_at_element O E a g := by
      intro y hy
      induction hy using Subring.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨X, 0, by simp [A.eval_poly_at_element]⟩
        · obtain ⟨m, hm'⟩ := A.high_power_of_prime_times_subfield_element_in_ring O hp hE hx
          have hmem : (p : dual_algebraic_closure_Q) ^ m * x ∈ A.intersection_subring O E :=
            (A.mem_intersection_iff_x O).2 ⟨mul_mem (pow_mem (natCast_mem E p) m) hx, hm' m le_rfl⟩
          exact ⟨C ⟨_, hmem⟩, m, by simp [A.eval_poly_at_element]⟩
      | zero => exact ⟨0, 0, by simp [A.eval_poly_at_element]⟩
      | one => exact ⟨1, 0, by simp [A.eval_poly_at_element]⟩
      | add x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨C ((p : A.intersection_subring O E) ^ m₂) * g₁ + C ((p : A.intersection_subring O E) ^ m₁) * g₂, m₁ + m₂, ?_⟩
        simp only [A.eval_poly_at_element, eval₂_add, eval₂_mul, eval₂_pow, eval₂_natCast, eval₂_C, map_pow, map_natCast] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
      | neg x _ hx =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        refine ⟨-g₁, m₁, ?_⟩
        simp only [A.eval_poly_at_element, eval₂_neg] at h₁ ⊢
        rw [← h₁]; ring
      | mul x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨g₁ * g₂, m₁ + m₂, ?_⟩
        simp only [A.eval_poly_at_element, eval₂_mul] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
    have complex_sign_to_zmod2 : ∀ w ∈ Subring.closure (insert a (E : Set dual_algebraic_closure_Q)), w ≠ 0 →
        ∃ k : ℤ, O.valuation w = O.valuation (p : dual_algebraic_closure_Q) ^ k := by
      intro w hw hw0
      obtain ⟨g, m, hg⟩ := hT w hw
      have hg0 : A.eval_poly_at_element O E a g ≠ 0 := by rw [← hg]; exact mul_ne_zero (pow_ne_zero _ hpQ) hw0
      obtain ⟨k, hk⟩ := A.valuation_of_nonzero_eval_is_power_of_p O hp h hE h_aeval_integral _ h_derivation_degree h_chi_3 chi_differentiable_at g hg0
      refine ⟨(k : ℤ) - m, ?_⟩
      have h5 := congrArg O.valuation hg
      rw [O.valuation.map_mul, O.valuation.map_pow, hk] at h5
      rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, ← h5, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
    have h_height_bound_34 : A.valuation_values_are_powers O p (Subfield.closure (insert a (E : Set dual_algebraic_closure_Q))) := by
      intro x hx hx0
      obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
      have norm_nonneg_z : z ≠ 0 := by rintro rfl; exact hx0 (div_zero y)
      have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (zero_div z)
      obtain ⟨k₁, hk₁⟩ := complex_sign_to_zmod2 y hy hy0
      obtain ⟨k₂, hk₂⟩ := complex_sign_to_zmod2 z hz norm_nonneg_z
      exact ⟨k₁ - k₂, by rw [map_div₀, hk₁, hk₂, zpow_sub₀ hp0]⟩
    have hle : E ≤ Subfield.closure (insert a (E : Set dual_algebraic_closure_Q)) :=
      fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem a hx)
    exact he_exists.2 h_height_bound_34 hle (Subfield.subset_closure (Set.mem_insert a _))

end
end reduction_valuation_roth
