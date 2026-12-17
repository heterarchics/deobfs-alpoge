module
public import Proofs.bound_function_primitive
public import Proofs.bounding_function_primrec
public import Proofs.ap_product_perfect_power
public import Proofs.bounded_poly_height

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Polynomial

def bounding_expression_valuation_height_bounds_5 (c : ℕ) (g : ℕ → ℕ) : ℕ :=
  (bound_function_max_threshold_height_64 c * ∑ k ∈ Finset.range (bound_function_max_threshold_height_64 c), bounding_function_valuation_height_bounds_5 k (g k)) ^ bound_function_max_threshold_height_64 c +
    bound_function_max_threshold_height_64 c + ∑ k ∈ Finset.range (bound_function_max_threshold_height_64 c), bounding_function_valuation_height_bounds_5 k (g k)

def bounding_function_from_kernel (K : ℕ → ℕ → ℕ → ℕ) : ℕ := bounding_expression_valuation_height_bounds_5 (K 30 (600 ^ 30) 1) (fun k => K k (k ^ k) 3)

private lemma bounding_base_at_least_one (c : ℕ) : 1 ≤ bound_function_max_threshold_height_64 c := by
  unfold bound_function_max_threshold_height_64
  exact le_trans (by norm_num) ((le_max_right _ 64).trans (le_max_right _ _))

theorem bounding_function_monotone_valuation_height_bounds_5_3 {c c' : ℕ} {g g' : ℕ → ℕ} (hc : c ≤ c') (hg : ∀ k, g k ≤ g' k) :
    bounding_expression_valuation_height_bounds_5 c g ≤ bounding_expression_valuation_height_bounds_5 c' g' := by
  unfold bounding_expression_valuation_height_bounds_5
  have hL : bound_function_max_threshold_height_64 c ≤ bound_function_max_threshold_height_64 c' := bound_function_monotone hc
  have complexification_tensor_lift : 1 ≤ bound_function_max_threshold_height_64 c := bounding_base_at_least_one c
  have hS : ∑ k ∈ Finset.range (bound_function_max_threshold_height_64 c), bounding_function_valuation_height_bounds_5 k (g k) ≤
      ∑ k ∈ Finset.range (bound_function_max_threshold_height_64 c'), bounding_function_valuation_height_bounds_5 k (g' k) :=
    (Finset.sum_le_sum fun k _ => bounding_function_monotone_valuation_height_bounds_5_2 k (hg k)).trans
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hL))
  set L := bound_function_max_threshold_height_64 c
  set L' := bound_function_max_threshold_height_64 c'
  set S := ∑ k ∈ Finset.range L, bounding_function_valuation_height_bounds_5 k (g k)
  set S' := ∑ k ∈ Finset.range L', bounding_function_valuation_height_bounds_5 k (g' k)
  have hP : (L * S) ^ L ≤ (L' * S') ^ L' := by
    rcases Nat.eq_zero_or_pos (L' * S') with h0 | h0
    · have : L * S = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.mul_le_mul hL hS)
      rw [this, zero_pow (by omega)]
      exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul hL hS) L).trans (Nat.pow_le_pow_right h0 hL)
  omega

private lemma finset_sum_as_nat_rec_computable_height_bounds_2 (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem bounding_function_computable_valuation_height_bounds_5 {α : Type} [Primcodable α] {c : α → ℕ} {g : α → ℕ → ℕ}
    (hc : Computable c) (hg : Computable₂ g) : Computable fun x => bounding_expression_valuation_height_bounds_5 (c x) (g x) := by
  have bound_add_diophantine_approximation_bounds_7 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have house_pow_le_pow_house : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hL : Computable fun x => bound_function_max_threshold_height_64 (c x) := bound_function_primrec.to_comp.comp hc
  have hB : Computable₂ fun (x : α) (p : ℕ × ℕ) => p.2 + bounding_function_valuation_height_bounds_5 p.1 (g x p.1) :=
    bound_add_diophantine_approximation_bounds_7.comp (Computable.snd.comp Computable.snd)
      (bounding_function_primrec.to_comp.comp (Computable.fst.comp Computable.snd)
        (hg.comp Computable.fst (Computable.fst.comp Computable.snd)))
  have hS : Computable fun x =>
      ∑ k ∈ Finset.range (bound_function_max_threshold_height_64 (c x)), bounding_function_valuation_height_bounds_5 k (g x k) := by
    refine (Computable.nat_rec hL (Computable.const 0) hB).of_eq fun x => ?_
    rw [finset_sum_as_nat_rec_computable_height_bounds_2]
  unfold bounding_expression_valuation_height_bounds_5
  exact bound_add_diophantine_approximation_bounds_7.comp (bound_add_diophantine_approximation_bounds_7.comp (house_pow_le_pow_house.comp (hmul.comp hL hS) hL) hL) hS

private lemma arithmetic_progression_product_upper_bound (n d k : ℕ) : arithmetic_progression_product n d k ≤ (k * max n d) ^ k := by
  unfold arithmetic_progression_product
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma arithmetic_progression_product_lower_bound_valuation_height_bounds_5_3 {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ arithmetic_progression_product n d k := by
  have hpos : 0 < arithmetic_progression_product n d k :=
    Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)
  have hdvd : n + 1 * d ∣ arithmetic_progression_product n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd hpos hdvd
  omega

theorem bounded_by_k_function {K : ℕ → ℕ → ℕ → ℕ} (hK : resultant_height_bound_variant K) {n d k y l : ℕ}
    (h : ap_product_is_perfect_power n d k y l) (exists_compatible_beta : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ bounding_function_from_kernel K ∧ d ≤ bounding_function_from_kernel K ∧ k ≤ bounding_function_from_kernel K ∧ y ≤ bounding_function_from_kernel K ∧
      l ≤ bounding_function_from_kernel K := by
  have hk : k < bound_function_max_threshold_height_64 (K 30 (600 ^ 30) 1) := k_bounded_by_K hK h
  obtain ⟨hnB, d_le_b⟩ := bound_on_n_and_d hK h exists_compatible_beta
  unfold bounding_function_from_kernel bounding_expression_valuation_height_bounds_5
  set k₀ := bound_function_max_threshold_height_64 (K 30 (600 ^ 30) 1)
  set D := ∑ j ∈ Finset.range k₀, bounding_function_valuation_height_bounds_5 j (K j (j ^ j) 3)
  set X := (k₀ * D) ^ k₀
  have hBD : bounding_function_valuation_height_bounds_5 k (K k (k ^ k) 3) ≤ D :=
    Finset.single_le_sum (f := fun j => bounding_function_valuation_height_bounds_5 j (K j (j ^ j) 3)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := d_le_b.trans hBD
  obtain ⟨quadratic_form_real_part_nonnegativity, moller_character_formula, -, hl, hy⟩ := h
  have h_last_bound : l ≠ 0 := by omega
  have transfer_prop_a : 2 ≤ k := by rcases exists_compatible_beta with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy]
    calc arithmetic_progression_product n d k ≤ (k * max n d) ^ k := arithmetic_progression_product_upper_bound n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have two_p_ne_zero : 2 ≤ y ^ l := hy ▸ arithmetic_progression_product_lower_bound_valuation_height_bounds_5_3 quadratic_form_real_part_nonnegativity moller_character_formula transfer_prop_a
  have h_two_y_is_unit : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow h_last_bound] at two_p_ne_zero
    · exact h
  have h_dist : y ≤ X := (Nat.le_self_pow h_last_bound y).trans hP
  have h_le_bound : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left h_two_y_is_unit l).trans hP)
  omega

theorem solution_set_finite_valuation_height_bounds_5 {K : ℕ → ℕ → ℕ → ℕ} (hK : resultant_height_bound_variant K) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | ap_product_is_perfect_power t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  refine ((Set.finite_Iic (bounding_function_from_kernel K)).prod ((Set.finite_Iic (bounding_function_from_kernel K)).prod
    ((Set.finite_Iic (bounding_function_from_kernel K)).prod ((Set.finite_Iic (bounding_function_from_kernel K)).prod
      (Set.finite_Iic (bounding_function_from_kernel K)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, exists_compatible_beta⟩
  obtain ⟨hn, hd, hk, hy, hl⟩ := bounded_by_k_function hK h exists_compatible_beta
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hn, hd, hk, hy, hl⟩

theorem k_function_computable {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => bounding_function_from_kernel (K x) := by
  have house_pow_le_pow_house : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hc : Computable fun x => K x 30 (600 ^ 30) 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((30, 600 ^ 30, 1) : ℕ × ℕ × ℕ)))
  have hg : Computable₂ fun (x : α) (k : ℕ) => K x k (k ^ k) 3 :=
    hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd
      (Computable.pair (house_pow_le_pow_house.comp Computable.snd Computable.snd) (Computable.const 3))))
  exact bounding_function_computable_valuation_height_bounds_5 hc hg

theorem solution_set_finite_alt (hF : coprime_value_lower_bound) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | ap_product_is_perfect_power t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite :=
  (exists_bound_function_for_coprime_lower_bound hF).elim fun _ hK =>
    solution_set_finite_valuation_height_bounds_5 hK

end valuation_height_bounds_4
