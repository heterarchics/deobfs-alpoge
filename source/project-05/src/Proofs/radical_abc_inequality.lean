module
public import Proofs.vojta_height_conjectures

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Polynomial diophantine_approximation_height_bounds

private lemma euler_phi_positive_via_radical (a : ℕ) : 0 < radical_diophantine_approximation_height_bounds a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radix_le_self {a : ℕ} (ha : 0 < a) : radical_diophantine_approximation_height_bounds a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma submultiplicative_valuation_height_bounds_5_2 (a b : ℕ) : radical_diophantine_approximation_height_bounds (a * b) ≤ radical_diophantine_approximation_height_bounds a * radical_diophantine_approximation_height_bounds b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (euler_phi_positive_via_radical b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (euler_phi_positive_via_radical a)
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma radical_le_of_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : radical_diophantine_approximation_height_bounds a ≤ radical_diophantine_approximation_height_bounds b :=
  Nat.le_of_dvd (euler_phi_positive_via_radical b) (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hb))

private lemma radical_pow_le_base {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : radical_diophantine_approximation_height_bounds (a ^ k) ≤ a := by
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_pow a hk]
  exact radix_le_self ha

private lemma radical_mul_pow_le_mul {u v k : ℕ} (hu : 0 < u) (boolean_component_weight : 0 < v) (hk : k ≠ 0) :
    radical_diophantine_approximation_height_bounds (u * v ^ k) ≤ u * v :=
  (submultiplicative_valuation_height_bounds_5_2 _ _).trans (Nat.mul_le_mul (radix_le_self hu) (radical_pow_le_base boolean_component_weight hk))

private lemma abc_inequality_with_K {K : ℕ} (hK : abc_inequality (1 / 20) K) : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ K ^ 20 * (radical_diophantine_approximation_height_bounds A * B * radical_diophantine_approximation_height_bounds C) ^ 21 := by
  intro A B C hA hB hC
  have hg0 : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B hA
  obtain ⟨a, hAa⟩ := Nat.gcd_dvd_left A B
  obtain ⟨b, h_extra_bound_4⟩ := Nat.gcd_dvd_right A B
  set g := Nat.gcd A B with hg
  have hcop : Nat.Coprime a b := by
    have := Nat.coprime_div_gcd_div_gcd (m := A) (n := B) hg0
    rwa [← hg, hAa, h_extra_bound_4, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  have ha : 0 < a := Nat.pos_of_mul_pos_left (hAa ▸ hA)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (h_extra_bound_4 ▸ hB)
  have h_divisibility : C = g * (a + b) := by rw [← hC, hAa, h_extra_bound_4, mul_add]
  have h := hK a b (a + b) ha hb hcop rfl
  set r : ℝ := (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) < (a + b : ℕ) := by exact_mod_cast Nat.add_pos_left ha b
  have h_pow_le_pow_6 : ((a + b : ℕ) : ℝ) ^ 20 ≤ (K : ℝ) ^ 20 * r ^ 21 := by
    calc ((a + b : ℕ) : ℝ) ^ 20 ≤ ((K : ℝ) * r ^ (1 + 1 / 20 : ℝ)) ^ 20 := pow_le_pow_left₀ hc0.le h 20
      _ = (K : ℝ) ^ 20 * r ^ 21 := by
        rw [mul_pow, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0]
        norm_num
  have hR : radical_diophantine_approximation_height_bounds (a * b * (a + b)) ≤ radical_diophantine_approximation_height_bounds A * b * radical_diophantine_approximation_height_bounds C := by
    calc radical_diophantine_approximation_height_bounds (a * b * (a + b)) ≤ radical_diophantine_approximation_height_bounds a * radical_diophantine_approximation_height_bounds b * radical_diophantine_approximation_height_bounds (a + b) :=
          (submultiplicative_valuation_height_bounds_5_2 _ _).trans (Nat.mul_le_mul_right _ (submultiplicative_valuation_height_bounds_5_2 _ _))
      _ ≤ radical_diophantine_approximation_height_bounds A * b * radical_diophantine_approximation_height_bounds C := by
          gcongr
          · exact radical_le_of_dvd ⟨g, by rw [hAa, mul_comm]⟩ hA.ne'
          · exact radix_le_self hb
          · exact radical_le_of_dvd ⟨g, by rw [h_divisibility, mul_comm]⟩ (by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have key : ((C ^ 20 : ℕ) : ℝ) ≤ ((K ^ 20 * (radical_diophantine_approximation_height_bounds A * B * radical_diophantine_approximation_height_bounds C) ^ 21 : ℕ) : ℝ) := by
    calc ((C ^ 20 : ℕ) : ℝ) = (g : ℝ) ^ 20 * ((a + b : ℕ) : ℝ) ^ 20 := by rw [h_divisibility]; push_cast; ring
      _ ≤ (g : ℝ) ^ 20 * ((K : ℝ) ^ 20 * r ^ 21) := by gcongr
      _ ≤ (g : ℝ) ^ 20 * ((K : ℝ) ^ 20 * ((radical_diophantine_approximation_height_bounds A * b * radical_diophantine_approximation_height_bounds C : ℕ) : ℝ) ^ 21) := by
          gcongr
          rw [hr]; exact_mod_cast hR
      _ ≤ (g : ℝ) ^ 21 * ((K : ℝ) ^ 20 * ((radical_diophantine_approximation_height_bounds A * b * radical_diophantine_approximation_height_bounds C : ℕ) : ℝ) ^ 21) := by
          gcongr
          norm_num
      _ = ((K ^ 20 * (radical_diophantine_approximation_height_bounds A * B * radical_diophantine_approximation_height_bounds C) ^ 21 : ℕ) : ℝ) := by rw [h_extra_bound_4]; push_cast; ring
  exact_mod_cast key

private lemma pow_cancel_le {b f k Q : ℕ} (hb : 1 ≤ b) (h : b ^ (f + k) ≤ Q * b ^ f) : b ^ k ≤ Q := by
  rw [pow_add, mul_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

private lemma lt_pow_self_2 {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : k < b ^ k :=
  (Nat.lt_pow_self (by omega : 1 < 2)).trans_le (Nat.pow_le_pow_left hb k)

private lemma geometric_sum_times_a_plus_one {x a : ℕ} (ha : x = a + 1) (k : ℕ) : (∑ i ∈ Finset.range k, x ^ i) * a + 1 = x ^ k := by
  subst ha; exact geom_sum_mul_add a k

private lemma pow_le_geom_sum {x i k : ℕ} (hi : i < k) : x ^ i ≤ ∑ j ∈ Finset.range k, x ^ j :=
  Finset.single_le_sum (f := fun j => x ^ j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

def bound_large_n (P : ℕ) : ℕ :=
  (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) + 2 ^ 22 * (P + 1) ^ (85 + P) + (85 + P)

private lemma bound_large_n_monotone {P P' : ℕ} (h : P ≤ P') :
    bound_large_n P ≤ bound_large_n P' := by
  unfold bound_large_n
  gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma bound_large_n_case {M : ℕ} (hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ M * (radical_diophantine_approximation_height_bounds A * B * radical_diophantine_approximation_height_bounds C) ^ 21) {x y m n : ℕ} (hs : geometric_series_equality x y m n) (hn : 4 ≤ n) :
    x ≤ bound_large_n (M * 2 ^ 42) ∧ y ≤ bound_large_n (M * 2 ^ 42) ∧
      m ≤ bound_large_n (M * 2 ^ 42) ∧
      n ≤ bound_large_n (M * 2 ^ 42) := by
  unfold bound_large_n
  obtain ⟨hx2, hxy, -, hnm, hsum⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨d, hy⟩ : ∃ d, y = a + d + 1 := ⟨y - x, by omega⟩
  have imaginary_part_inequality : 1 ≤ a := by omega
  have moller_column_decomposition : 1 ≤ d := by omega
  set S := ∑ i ∈ Finset.range n, y ^ i with hS
  have hxS : S * a + 1 = x ^ m := by rw [← hsum]; exact geometric_sum_times_a_plus_one ha m
  have hyS : S * (a + d) + 1 = y ^ n := geometric_sum_times_a_plus_one (by rw [hy]) n
  have hAC : a * y ^ n + d = (a + d) * x ^ m := by rw [← hxS, ← hyS]; ring
  have habc := hM (a * y ^ n) d ((a + d) * x ^ m) (Nat.mul_pos (by omega) (pow_pos (by omega) n)) (by omega) hAC
  have hR : radical_diophantine_approximation_height_bounds (a * y ^ n) * d * radical_diophantine_approximation_height_bounds ((a + d) * x ^ m) ≤ (2 * a) ^ 2 * y ^ 3 := by
    calc radical_diophantine_approximation_height_bounds (a * y ^ n) * d * radical_diophantine_approximation_height_bounds ((a + d) * x ^ m) ≤ (a * y) * d * ((a + d) * x) := by
          gcongr
          · exact radical_mul_pow_le_mul (by omega) (by omega) (by omega)
          · exact radical_mul_pow_le_mul (by omega) (by omega) (by omega)
      _ ≤ (2 * a) * y * y * (y * (2 * a)) := by gcongr <;> omega
      _ = (2 * a) ^ 2 * y ^ 3 := by ring
  have hC : a * y ^ n ≤ (a + d) * x ^ m := by rw [← hAC]; exact Nat.le_add_right _ _
  have opaque_proposition_forwarding : (a * y ^ n) ^ 20 ≤ M * ((2 * a) ^ 2 * y ^ 3) ^ 21 :=
    (Nat.pow_le_pow_left hC 20).trans (habc.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hR 21)))
  have cross_product_proportionality : y ^ (20 * n) ≤ M * 2 ^ 42 * (a ^ 22 * y ^ 63) := by
    have : a ^ 20 * y ^ (20 * n) ≤ a ^ 20 * (M * 2 ^ 42 * (a ^ 22 * y ^ 63)) := by
      calc a ^ 20 * y ^ (20 * n) = (a * y ^ n) ^ 20 := by ring
        _ ≤ M * ((2 * a) ^ 2 * y ^ 3) ^ 21 := opaque_proposition_forwarding
        _ = a ^ 20 * (M * 2 ^ 42 * (a ^ 22 * y ^ 63)) := by ring
    exact le_of_mul_le_mul_left this (pow_pos imaginary_part_inequality 20)
  generalize M * 2 ^ 42 = P at cross_product_proportionality ⊢
  have h_pow_le_bound : y ^ (20 * n) ≤ P * y ^ 85 := by
    refine cross_product_proportionality.trans ?_
    have : a ^ 22 ≤ y ^ 22 := Nat.pow_le_pow_left (by omega) 22
    calc P * (a ^ 22 * y ^ 63) ≤ P * (y ^ 22 * y ^ 63) := by gcongr
      _ = P * y ^ 85 := by ring
  have hnN : n ≤ 85 + P := by
    by_contra h
    have h1 : y ^ (85 + (P + 1)) ≤ P * y ^ 85 :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans h_pow_le_bound
    have h2 : P + 1 ≤ y ^ (P + 1) := (lt_pow_self_2 (by omega) _).le
    rw [pow_add] at h1
    have h3 : y ^ 85 * (P + 1) ≤ y ^ 85 * y ^ (P + 1) := Nat.mul_le_mul_left _ h2
    have h4 : 0 < y ^ 85 := pow_pos (by omega) _
    nlinarith
  have x_pow_le_sum : x ^ n ≤ S := by rw [← hsum]; exact pow_le_geom_sum hnm
  have graded_eigenvector_fixed : x ^ n * y ≤ 2 * y ^ n := by
    have h1 : S * y ≤ 2 * (S * (a + d)) := by
      rw [hy]
      have := Nat.le_mul_of_pos_right S (by omega : 0 < a + d)
      nlinarith
    calc x ^ n * y ≤ S * y := Nat.mul_le_mul_right _ x_pow_le_sum
      _ ≤ 2 * (S * (a + d)) := h1
      _ ≤ 2 * y ^ n := by omega
  have h_y_exists_3 : y ≤ 2 ^ 22 * (P) ^ n := by
    have bounded_rational_projection_from_linear_map : y ^ (85 * n) * y ≤ y ^ (20 * n * n + 22) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    have bounded_height_and_index_main_implication : y ^ (20 * n * n + 22) ≤ y ^ (85 * n) * (2 ^ 22 * (P) ^ n) := by
      calc y ^ (20 * n * n + 22) = (y ^ (20 * n)) ^ n * y ^ 22 := by ring
        _ ≤ (P * (a ^ 22 * y ^ 63)) ^ n * y ^ 22 := by gcongr
        _ = (P) ^ n * y ^ (63 * n) * ((a ^ n) ^ 22 * y ^ 22) := by ring
        _ ≤ (P) ^ n * y ^ (63 * n) * ((x ^ n) ^ 22 * y ^ 22) := by
            gcongr; omega
        _ = (P) ^ n * y ^ (63 * n) * (x ^ n * y) ^ 22 := by ring
        _ ≤ (P) ^ n * y ^ (63 * n) * (2 * y ^ n) ^ 22 := by gcongr
        _ = y ^ (85 * n) * (2 ^ 22 * (P) ^ n) := by ring
    exact le_of_mul_le_mul_left (bounded_rational_projection_from_linear_map.trans bounded_height_and_index_main_implication) (pow_pos (by omega) _)
  have term_emchir : y ≤ 2 ^ 22 * (P + 1) ^ (85 + P) := by
    refine h_y_exists_3.trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) n).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hnN)
  have h_mem_filter_3 : x ^ (m - 1) ≤ S := by rw [← hsum]; exact pow_le_geom_sum (by omega)
  have h_im_bound : S ≤ y ^ n := by
    have := Nat.le_mul_of_pos_right S (by omega : 0 < a + d)
    omega
  have h_y_pow_ne_zero : y ^ n ≤ (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) :=
    (Nat.pow_le_pow_left term_emchir n).trans (Nat.pow_le_pow_right (by omega) hnN)
  have hm : m - 1 < x ^ (m - 1) := lt_pow_self_2 hx2 _
  refine ⟨by omega, by omega, by omega, by omega⟩

private lemma geom_sum_three (y : ℕ) : ∑ i ∈ Finset.range 3, y ^ i = 1 + y + y ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

def bound_small_n (M : ℕ) : ℕ :=
  4 * (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) + (M ^ 2 * 1024 ^ 21 + 105)

private lemma bound_small_n_monotone {M M' : ℕ} (h : M ≤ M') :
    bound_small_n (M + 1) ≤ bound_small_n (M' + 1) := by
  unfold bound_small_n
  gcongr
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma bound_small_n_case {M : ℕ} (hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ M * (radical_diophantine_approximation_height_bounds A * B * radical_diophantine_approximation_height_bounds C) ^ 21) {x y m n : ℕ} (hs : geometric_series_equality x y m n) (hn : n = 3)
    (hm : 6 ≤ m) :
    x ≤ bound_small_n M ∧ y ≤ bound_small_n M ∧ m ≤ bound_small_n M ∧
      n ≤ bound_small_n M := by
  unfold bound_small_n
  subst hn
  obtain ⟨hx2, hxy, -, -, hsum⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  have imaginary_part_inequality : 1 ≤ a := by omega
  have hxS : (1 + y + y ^ 2) * a + 1 = x ^ m := by rw [← geom_sum_three, ← hsum]; exact geometric_sum_times_a_plus_one ha m
  have fiber_product_construction : a * (2 * y + 1) ^ 2 + (3 * x + 1) = 4 * x ^ m := by rw [← hxS, ha]; ring
  have habc := hM (a * (2 * y + 1) ^ 2) (3 * x + 1) (4 * x ^ m) (by positivity) (by omega) fiber_product_construction
  have hR : radical_diophantine_approximation_height_bounds (a * (2 * y + 1) ^ 2) * (3 * x + 1) * radical_diophantine_approximation_height_bounds (4 * x ^ m) ≤
      a * (2 * y + 1) * (3 * x + 1) * (4 * x) := by
    have h1 := radical_mul_pow_le_mul (u := a) (v := 2 * y + 1) (k := 2) (by omega) (by omega) (by omega)
    have h2 := radical_mul_pow_le_mul (u := 4) (v := x) (k := m) (by omega) (by omega) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
  have hsq : (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2 ≤ 1024 * x ^ (m + 5) := by
    have morphism_evaluation_at_points : a * (2 * y + 1) ^ 2 ≤ 4 * x ^ m := by omega
    calc (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2 =
        a * (a * (2 * y + 1) ^ 2) * (3 * x + 1) ^ 2 * (16 * x ^ 2) := by ring
      _ ≤ x * (4 * x ^ m) * (4 * x) ^ 2 * (16 * x ^ 2) := by gcongr <;> omega
      _ = 1024 * x ^ (m + 5) := by ring
  have key : x ^ (21 * m + 105 + (19 * m - 105)) ≤ M ^ 2 * 1024 ^ 21 * x ^ (21 * m + 105) := by
    have e : 21 * m + 105 + (19 * m - 105) = 40 * m := by omega
    rw [e]
    calc x ^ (40 * m) ≤ 4 ^ 40 * x ^ (40 * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = ((4 * x ^ m) ^ 20) ^ 2 := by ring
      _ ≤ (M * (radical_diophantine_approximation_height_bounds (a * (2 * y + 1) ^ 2) * (3 * x + 1) * radical_diophantine_approximation_height_bounds (4 * x ^ m)) ^ 21) ^ 2 := by gcongr
      _ ≤ (M * (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 21) ^ 2 := by gcongr
      _ = M ^ 2 * ((a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2) ^ 21 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ M ^ 2 * (1024 * x ^ (m + 5)) ^ 21 := by gcongr
      _ = M ^ 2 * 1024 ^ 21 * x ^ (21 * m + 105) := by ring
  have hk := pow_cancel_le (by omega) key
  have hxQ : x ≤ M ^ 2 * 1024 ^ 21 := (le_self_pow (by omega) (by omega)).trans hk
  have h_m_ne_zero_2 : 19 * m - 105 < M ^ 2 * 1024 ^ 21 := (lt_pow_self_2 hx2 _).trans_le hk
  have hxm : x ^ m ≤ (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) :=
    (Nat.pow_le_pow_left hxQ m).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hy : y ≤ 4 * x ^ m := by
    have : 2 * y + 1 ≤ (2 * y + 1) ^ 2 := le_self_pow (by omega) (by omega)
    have : (2 * y + 1) ^ 2 ≤ a * (2 * y + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩

def unified_bound (K : ℕ → ℕ) : ℕ :=
  max (bound_large_n ((K 19 ^ 20 + 1) * 2 ^ 42)) (bound_small_n (K 19 ^ 20 + 1))

theorem bounded_by_K_function {K : ℕ → ℕ} (hK : ∀ t : ℕ, abc_inequality (1 / ((t : ℝ) + 1)) (K t)) {x y m n : ℕ}
    (hs : geometric_series_equality x y m n) (hn : 4 ≤ n ∨ (n = 3 ∧ 6 ≤ m)) :
    x ≤ unified_bound K ∧ y ≤ unified_bound K ∧ m ≤ unified_bound K ∧
      n ≤ unified_bound K := by
  have e : (1 : ℝ) / (((19 : ℕ) : ℝ) + 1) = 1 / 20 := by norm_num
  have h_pow_le_pow_6 := hK 19
  rw [e] at h_pow_le_pow_6
  have hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
      C ^ 20 ≤ (K 19 ^ 20 + 1) * (radical_diophantine_approximation_height_bounds A * B * radical_diophantine_approximation_height_bounds C) ^ 21 :=
    fun A B C hA hB hC => (abc_inequality_with_K h_pow_le_pow_6 A B C hA hB hC).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  unfold unified_bound
  rcases hn with hn | ⟨hn, hm⟩
  · obtain ⟨h1, h2, h3, h4⟩ := bound_large_n_case hM hs hn
    exact ⟨le_max_of_le_left h1, le_max_of_le_left h2, le_max_of_le_left h3, le_max_of_le_left h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := bound_small_n_case hM hs hn hm
    exact ⟨le_max_of_le_right h1, le_max_of_le_right h2, le_max_of_le_right h3, le_max_of_le_right h4⟩

theorem bound_monotone_in_K {K K' : ℕ → ℕ} (h : ∀ t, K t ≤ K' t) :
    unified_bound K ≤ unified_bound K' := by
  have u_pow_pos : K 19 ^ 20 ≤ K' 19 ^ 20 := Nat.pow_le_pow_left (h 19) 20
  exact max_le_max (bound_large_n_monotone (Nat.mul_le_mul_right _ (Nat.succ_le_succ u_pow_pos)))
    (bound_small_n_monotone u_pow_pos)

end valuation_height_bounds_4
