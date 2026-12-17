module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_4

open Finset

section Circle

variable {n : ℝ} [Fact (0 < n)]

private theorem add_circle_norm_eq_self {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ n / 2) :
    ‖(x : AddCircle n)‖ = x := by
  have hn : (0 : ℝ) < n := Fact.out
  rw [(AddCircle.norm_coe_eq_abs_iff n hn.ne').2 (by rwa [abs_of_nonneg h0, abs_of_pos hn]),
    abs_of_nonneg h0]

private theorem add_circle_norm_sub_eq_abs {t α : ℝ} (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ n / 2) (hα0 : 0 ≤ α)
    (hα : α ≤ n / 2) : ‖((t - α : ℝ) : AddCircle n)‖ = |t - α| := by
  have hn : (0 : ℝ) < n := Fact.out
  rw [AddCircle.norm_coe_eq_abs_iff n hn.ne', abs_of_pos hn, abs_le]
  constructor <;> linarith

private theorem add_circle_norm_add_eq_min {t α : ℝ} (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ n / 2) (hα0 : 0 ≤ α)
    (hα : α ≤ n / 2) : ‖((t + α : ℝ) : AddCircle n)‖ = min (t + α) (n - (t + α)) := by
  rcases le_or_gt (t + α) (n / 2) with h | h
  · rw [add_circle_norm_eq_self (by linarith) h, min_eq_left (by linarith)]
  · have hshift : ((t + α : ℝ) : AddCircle n) = ((-(n - (t + α)) : ℝ) : AddCircle n) := by
      rw [show -(n - (t + α)) = t + α - n by ring, AddCircle.coe_sub, AddCircle.coe_period,
        sub_zero]
    rw [hshift, AddCircle.coe_neg, norm_neg, add_circle_norm_eq_self (by linarith) (by linarith),
      min_eq_right (by linarith)]

private theorem add_circle_norm_shift_pair (x : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ n / 2) :
    ({‖((x + α : ℝ) : AddCircle n)‖, ‖((x - α : ℝ) : AddCircle n)‖} : Multiset ℝ) =
      {|‖(x : AddCircle n)‖ - α|,
        min (‖(x : AddCircle n)‖ + α) (n - (‖(x : AddCircle n)‖ + α))} := by
  have hn : (0 : ℝ) < n := Fact.out
  set y := x - round (n⁻¹ * x) * n with hy
  have hxy : (x : AddCircle n) = (y : AddCircle n) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨round (n⁻¹ * x), by rw [zsmul_eq_mul, hy]; ring⟩
  have hnorm : ‖(x : AddCircle n)‖ = |y| := AddCircle.norm_eq n
  have half_r_s_eq : |y| ≤ n / 2 := by
    simpa [hnorm, abs_of_pos hn] using
      AddCircle.norm_le_half_period n (x := (x : AddCircle n)) hn.ne'
  rw [hnorm, AddCircle.coe_add, AddCircle.coe_sub, hxy]
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h] at half_r_s_eq ⊢
    rw [← AddCircle.coe_add, ← AddCircle.coe_sub, add_circle_norm_add_eq_min h half_r_s_eq hα0 hα,
      add_circle_norm_sub_eq_abs h half_r_s_eq hα0 hα, Multiset.pair_comm]
  · rw [abs_of_neg h] at half_r_s_eq ⊢
    have h1 : (y : AddCircle n) + α = ((-(-y - α) : ℝ) : AddCircle n) := by
      rw [← AddCircle.coe_add]; congr 1; ring
    have h2 : (y : AddCircle n) - α = ((-(-y + α) : ℝ) : AddCircle n) := by
      rw [← AddCircle.coe_sub]; congr 1; ring
    rw [h1, h2, AddCircle.coe_neg, AddCircle.coe_neg, norm_neg, norm_neg,
      add_circle_norm_sub_eq_abs (by linarith) half_r_s_eq hα0 hα,
      add_circle_norm_add_eq_min (by linarith) half_r_s_eq hα0 hα]

end Circle

private theorem multiset_pair_eq_left {a b c : ℝ} (h : ({a, b} : Multiset ℝ) = {c, b}) : a = c := by
  rw [Multiset.pair_comm a, Multiset.pair_comm c] at h
  simpa using (Multiset.cons_inj_right b).1 h

private theorem sum_min_r_n_minus_r (q : ℕ) :
    ∑ r ∈ range (2 * q + 1), min r (2 * q + 1 - r) = q * (q + 1) := by
  have ideal_restriction_norm_bound : ∑ r ∈ range (q + 1), min r (2 * q + 1 - r) = ∑ r ∈ range (q + 1), r :=
    sum_congr rfl fun r hr => min_eq_left (by rw [mem_range] at hr; omega)
  have h_pow_bound_5 : ∑ r ∈ Ico (q + 1) (2 * q + 1), min r (2 * q + 1 - r) = ∑ r ∈ range (q + 1), r := by
    rw [sum_Ico_eq_sum_range, show 2 * q + 1 - (q + 1) = q by omega, sum_range_succ', add_zero]
    refine Eq.trans (sum_congr rfl fun k hk => ?_) (sum_range_reflect (fun k => k + 1) q)
    rw [mem_range] at hk
    omega
  rw [← sum_range_add_sum_Ico _ (by omega : q + 1 ≤ 2 * q + 1), ideal_restriction_norm_bound, h_pow_bound_5, ← two_mul,
    mul_comm, sum_range_id_mul_two]
  simp [mul_comm]

theorem additive_sequence_bound_conclusion : additive_sequence_bound := by
  intro n p i hn hp hp3 h0 hp0 h1 h_coeff_eq_10 hrec
  have : Fact (0 < n) := ⟨hn⟩
  have hd : ∀ k : ℕ, i k = ‖((k * i 1 : ℝ) : AddCircle n)‖ ∧
      i (k + 1) = ‖(((k + 1 : ℕ) * i 1 : ℝ) : AddCircle n)‖ := by
    intro k
    induction k with
    | zero => simpa [h0] using (add_circle_norm_eq_self h1 h_coeff_eq_10).symm
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have bound_add_diophantine_approximation_bounds_7 : ((k + 1 : ℕ) * i 1 + i 1 : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) * i 1 := by
        push_cast
        ring
      have hsub : ((k + 1 : ℕ) * i 1 - i 1 : ℝ) = k * i 1 := by
        push_cast
        ring
      have h := hrec k
      rw [ih.2, ← add_circle_norm_shift_pair _ h1 h_coeff_eq_10, bound_add_diophantine_approximation_bounds_7, hsub, ← ih.1] at h
      exact multiset_pair_eq_left h
  have hi : ∀ k : ℕ, i k = ‖((k * i 1 : ℝ) : AddCircle n)‖ := fun k => (hd k).1
  have h_has_fderiv_3 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff n).1 (norm_eq_zero.1 ((hi p).symm.trans hp0))
  rw [zsmul_eq_mul] at hz
  have norm_nonneg_z : (0 : ℝ) ≤ z := nonneg_of_mul_nonneg_left (hz ▸ by positivity) hn
  lift z to ℕ using by exact_mod_cast norm_nonneg_z with m
  push_cast at hz
  have hα : i 1 = m / p * n := by field_simp; linarith
  have module_hom : 2 * m ≤ p := by
    have : (2 * m : ℝ) * n ≤ p * n := by nlinarith
    exact_mod_cast le_of_mul_le_mul_right this hn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl fun k => by rw [hi, hα]; simp
  right
  have hmp : m < p := by omega
  have hik : ∀ k : ℕ, i k = n * ((min (k * m % p) (p - k * m % p) : ℕ) / p) := by
    intro k
    rw [hi, hα, ← AddCircle.norm_div_natCast]
    congr 2
    push_cast
    ring
  have hcop : Nat.gcd p m = 1 :=
    Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hm hmp))
  have hnd : ∀ k ∈ Ico 1 p, k * m % p ≠ 0 := by
    intro k hk h
    rw [mem_Ico] at hk
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 h'
    · exact Nat.not_dvd_of_pos_of_lt hm hmp h'
  obtain ⟨q, hq⟩ := hp.odd_of_ne_two (by omega)
  refine ⟨fun k hk => ?_, ?_⟩
  · have hr := hnd k hk
    have hlt : k * m % p < p := Nat.mod_lt _ hp.pos
    have hpos : (0 : ℝ) < (min (k * m % p) (p - k * m % p) : ℕ) := by
      exact_mod_cast (by omega : 0 < min (k * m % p) (p - k * m % p))
    have htwo : 2 * (min (k * m % p) (p - k * m % p) : ℕ) < (p : ℝ) := by
      exact_mod_cast (by omega : 2 * min (k * m % p) (p - k * m % p) < p)
    rw [hik k]
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_div_iff₀ h_has_fderiv_3 two_pos]
    nlinarith
  · have hinj : Set.InjOn (fun k => k * m % p) (Ico 1 p) := by
      intro x hx y hy h
      rw [coe_Ico, Set.mem_Ico] at hx hy
      have := Nat.ModEq.cancel_right_of_coprime hcop (h : x * m ≡ y * m [MOD p])
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hy.2] at this
    have h_zero_locus_prop : (Ico 1 p).image (fun k => k * m % p) = Ico 1 p := by
      refine eq_of_subset_of_card_le (fun r hr => ?_) (card_image_of_injOn hinj).ge
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hr
      exact mem_Ico.2 ⟨Nat.pos_of_ne_zero (hnd k hk), Nat.mod_lt _ hp.pos⟩
    have dg_deg_bot_eq : ∑ k ∈ Ico 1 p, min (k * m % p) (p - k * m % p) =
        ∑ r ∈ range p, min r (p - r) := by
      rw [← sum_image (f := fun r => min r (p - r)) hinj, h_zero_locus_prop, range_eq_Ico,
        sum_eq_sum_Ico_succ_bot hp.pos]
      simp
    simp_rw [hik]
    rw [← mul_sum, ← sum_div, ← Nat.cast_sum, dg_deg_bot_eq, hq, sum_min_r_n_minus_r]
    push_cast
    field_simp
    ring

end valuation_height_bounds_4
