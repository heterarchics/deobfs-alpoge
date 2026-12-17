module
public import Proofs.coprime_power_bound
public import Proofs.fifth_power_filter_bound
public import Proofs.radical_valuation_height
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Polynomial

def threshold_c (c : ℕ) : ℕ := max (2 ^ 100) (2 ^ 55 * c ^ 2 + 1)

theorem threshold_c_monotone : Monotone threshold_c := fun _ _ hab =>
  max_le_max le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 2)) 1)

theorem threshold_c_primrec : Primrec threshold_c :=
  (Primrec.nat_max.comp (Primrec.const (2 ^ 100))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (2 ^ 55)) (Primrec.nat_mul.comp Primrec.id Primrec.id))
      (Primrec.const 1))).of_eq fun c => by simp [threshold_c, sq]

private lemma radical_one_le_one_valuation_height_bounds_5_2 : radical_diophantine_approximation_height_bounds 1 ≤ 1 := by
  simp [radical_diophantine_approximation_height_bounds]

private lemma radical_submultiplicative_valuation_height_bounds_5_2 (x y : ℕ) : radical_diophantine_approximation_height_bounds (x * y) ≤ radical_diophantine_approximation_height_bounds x * radical_diophantine_approximation_height_bounds y := by
  have hpos : ∀ m : ℕ, 0 < radical_diophantine_approximation_height_bounds m := fun m =>
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h0 : radical_diophantine_approximation_height_bounds 0 = 1 := by simp [radical_diophantine_approximation_height_bounds]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero_mul, h0, one_mul]
    exact hpos y
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [mul_zero, h0, mul_one]
    exact hpos x
  have hu := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := fun p => p)
  have hi : 0 < ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_mul hx.ne' hy.ne', ← hu]
  exact Nat.le_mul_of_pos_right _ hi

theorem ap_product_cubic_bound {K : ℕ → ℕ → ℕ → ℕ} (hK : resultant_height_bound_variant K) {n d k y l : ℕ}
    (h : ap_product_is_perfect_power n d k y l) (hk : threshold_c (K 30 (600 ^ 30) 1) ≤ k) :
    arithmetic_progression_last_term n d k * arithmetic_progression_last_term n d k < k ^ 3 := by
  set C := K 30 (600 ^ 30) 1 with hC
  have ⟨hn, hd, hnd, _, _⟩ := h
  have h_field_le : 2 ^ 100 ≤ k := le_of_max_le_left hk
  have hb_cast_k : 2 ^ 55 * C ^ 2 + 1 ≤ k := le_of_max_le_right hk
  have from_membership : 1 ≤ k := le_trans (Nat.one_le_two_pow) h_field_le
  by_contra hlt
  rw [not_lt] at hlt
  set H := arithmetic_progression_last_term n d k with h_height_def
  have h_log_height_bound_10 : ∀ i < k, n + i * d ≤ H := fun i hi => by
    simp only [h_height_def, arithmetic_progression_last_term]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) n
  have scaled_k_pow8_eq : k ≤ H := by
    have : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right _ hd
    simp only [h_height_def, arithmetic_progression_last_term]
    omega
  set a := k - k / 2 with ha
  have hak : a + k / 2 = k := by omega
  set r : ℕ → ℕ := fun i => product_small_prime_factors k (n + i * d) with hr
  have finrank_pos_5 : ∀ i, 0 < r i := fun i =>
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
  have H_product_rule : ∏ i ∈ Finset.Ico a k, r i ≤ (k / 2) ^ (k / 2) * 4 ^ k := by
    have := product_bound_over_arithmetic_progression k a (k / 2) hnd
    rwa [hak] at this
  have hcard : (Finset.Ico a k).card = k / 2 := by
    rw [Nat.card_Ico]
    omega
  have cone_satisfaction := fifth_power_filter_card_bound h_field_le (Finset.Ico a k) r hcard (fun i _ => finrank_pos_5 i) H_product_rule
  set G := (Finset.Ico a k).filter (fun i => r i ^ 5 ≤ k ^ 6) with hG
  obtain ⟨j, hj, h_sup_shift⟩ := exists_sup_shift (G := G) (a := a) (b := k) (W := 600) (N := 30)
    (by norm_num) (Finset.filter_subset _ _) (by
      have : (k - a) / 600 = k / 1200 := by
        rw [show k - a = k / 2 by omega, Nat.div_div_eq_div_mul]
      rw [this]
      simpa using cone_satisfaction)
  obtain ⟨T, sub_mem_span, hTcard⟩ := Finset.exists_subset_card_eq h_sup_shift
  have hT : ∀ i ∈ T, i < k ∧ r i ^ 5 ≤ k ^ 6 ∧ j ≤ i ∧ i < j + 600 := by
    intro i hi
    have := sub_mem_span hi
    simp only [hG, Finset.mem_filter, Finset.mem_Ico] at this
    exact ⟨this.1.1.2, this.1.2, this.2⟩
  set s := T.image (fun i => i - j) with hs
  have hinj : Set.InjOn (fun i => i - j) T := by
    intro x hx z hz hxz
    have := (hT x hx).2.2.1
    have := (hT z hz).2.2.1
    simp only at hxz
    omega
  have hscard : s.card = 30 := by
    rw [hs, Finset.card_image_of_injOn hinj, hTcard]
  have h_log_sum_bound_2 : s ⊆ Finset.range 600 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    have := hT i hi
    rw [Finset.mem_range]
    omega
  set a' := n + j * d with ha'
  have a_pos_2 : 0 < a' := by omega
  have hcop : a'.Coprime d := (Nat.coprime_add_mul_right_left n d j).2 hnd
  have ideal_restriction_norm_bound := max_ab_power_bound_via_K_product hK 600 1 h_log_sum_bound_2 a_pos_2 hcop
  have h_prod_eq_3 : ∏ t ∈ s, (a' + t * d) = ∏ i ∈ T, (n + i * d) := by
    rw [hs, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := (hT i hi).2.2.1
    rw [ha', add_assoc, ← add_mul, Nat.add_sub_cancel' this]
  set R := radical_diophantine_approximation_height_bounds (∏ i ∈ T, (n + i * d)) with hR
  have delta_bound_hypothesis : ∀ i ∈ T, radical_diophantine_approximation_height_bounds (n + i * d) ^ 10 ≤ k ^ 6 * H ^ 5 := by
    intro i hi
    obtain ⟨hik, hri, -, -⟩ := hT i hi
    have hsq := powerful_number_radical_bound (K := k) (m := n + i * d) (by omega)
      (fun p hp hkp hpd => prime_squared_divides_progression_term h hp hkp hik hpd)
    calc radical_diophantine_approximation_height_bounds (n + i * d) ^ 10 = (radical_diophantine_approximation_height_bounds (n + i * d) ^ 2) ^ 5 := by ring
      _ ≤ (r i * H) ^ 5 := Nat.pow_le_pow_left (hsq.trans (Nat.mul_le_mul_left _ (h_log_height_bound_10 i hik))) 5
      _ = r i ^ 5 * H ^ 5 := by ring
      _ ≤ k ^ 6 * H ^ 5 := Nat.mul_le_mul_right _ hri
  have hP : (∏ i ∈ T, radical_diophantine_approximation_height_bounds (n + i * d)) ^ 10 ≤ (k ^ 6 * H ^ 5) ^ 30 := by
    rw [← Finset.prod_pow, ← hTcard, ← Finset.prod_const]
    exact Finset.prod_le_prod delta_bound_hypothesis
  have hR1 : R ≤ ∏ i ∈ T, radical_diophantine_approximation_height_bounds (n + i * d) :=
    Finset.le_prod_of_submultiplicative radical_diophantine_approximation_height_bounds radical_one_le_one_valuation_height_bounds_5_2 radical_submultiplicative_valuation_height_bounds_5_2 T _
  have h_k_pow_le_h_pow : k ^ 180 ≤ H ^ 120 :=
    calc k ^ 180 = (k ^ 3) ^ 60 := by ring
      _ ≤ (H * H) ^ 60 := Nat.pow_le_pow_left hlt 60
      _ = H ^ 120 := by ring
  have bound_monotone_exponent : R ^ 10 ≤ (H ^ 27) ^ 10 :=
    calc R ^ 10 ≤ (∏ i ∈ T, radical_diophantine_approximation_height_bounds (n + i * d)) ^ 10 := Nat.pow_le_pow_left hR1 10
      _ ≤ (k ^ 6 * H ^ 5) ^ 30 := hP
      _ = k ^ 180 * H ^ 150 := by ring
      _ ≤ H ^ 120 * H ^ 150 := Nat.mul_le_mul_right _ h_k_pow_le_h_pow
      _ = (H ^ 27) ^ 10 := by ring
  have h_poly_identity : R ≤ H ^ 27 := le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) bound_monotone_exponent
  have exp_nilpotent_intertiner : ((30 : ℕ) : ℝ) - 2 - 1 / (((1 : ℕ) : ℝ) + 1) = (55 / 2 : ℝ) := by norm_num
  rw [hscard, exp_nilpotent_intertiner, h_prod_eq_3, ← hC] at ideal_restriction_norm_bound
  set M := max (a' : ℝ) (d : ℝ) with hM
  have omega1_relation : (0 : ℝ) ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hsq : (M ^ (55 / 2 : ℝ)) ^ 2 = M ^ 55 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul omega1_relation]
    norm_num
  have h_size_bound_5 : (R : ℝ) ≤ (H : ℝ) ^ 27 := by exact_mod_cast h_poly_identity
  have h1 : M ^ 55 ≤ (C : ℝ) ^ 2 * (H : ℝ) ^ 54 := by
    have hlhs : 0 ≤ M ^ (55 / 2 : ℝ) := Real.rpow_nonneg omega1_relation _
    have := pow_le_pow_left₀ hlhs (ideal_restriction_norm_bound.trans (mul_le_mul_of_nonneg_left h_size_bound_5 (Nat.cast_nonneg _))) 2
    calc M ^ 55 = (M ^ (55 / 2 : ℝ)) ^ 2 := hsq.symm
      _ ≤ ((C : ℝ) * (H : ℝ) ^ 27) ^ 2 := this
      _ = (C : ℝ) ^ 2 * (H : ℝ) ^ 54 := by ring
  have h_abs_bound_3 : H ≤ 2 * a' := by
    have := Nat.mul_le_mul_right d (show k - 1 ≤ 2 * j by omega)
    simp only [h_height_def, arithmetic_progression_last_term, ha']
    nlinarith
  have h_le_two_m : (H : ℝ) ≤ 2 * M := by
    have : (H : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast h_abs_bound_3
    linarith [le_max_left (a' : ℝ) (d : ℝ)]
  have h2 : (H : ℝ) ^ 55 ≤ (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg H) h_le_two_m 55
    calc (H : ℝ) ^ 55 ≤ (2 * M) ^ 55 := this
      _ = 2 ^ 55 * M ^ 55 := by ring
      _ ≤ 2 ^ 55 * ((C : ℝ) ^ 2 * (H : ℝ) ^ 54) := by gcongr
      _ = (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 := by ring
  have h_h_pos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have h3 : (H : ℝ) ≤ 2 ^ 55 * (C : ℝ) ^ 2 := by
    have hp : (0 : ℝ) < (H : ℝ) ^ 54 := by positivity
    have : (H : ℝ) * (H : ℝ) ^ 54 ≤ (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 :=
      calc (H : ℝ) * (H : ℝ) ^ 54 = (H : ℝ) ^ 55 := by ring
        _ ≤ _ := h2
    exact le_of_mul_le_mul_right this hp
  have h4 : H ≤ 2 ^ 55 * C ^ 2 := by exact_mod_cast h3
  omega

end valuation_height_bounds_4
