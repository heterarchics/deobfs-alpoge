module
public import Proofs.hasse_derivative_valuation

@[expose] public section

namespace bounded_height_framework.V.height_bound_roth_theorem

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}

omit [CharZero Ω] in
private theorem valuation_add_lt_one_height_bound_roth_theorem {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb

omit [CharZero Ω] in
private theorem valuation_sub_lt_one_height_bound_roth_theorem {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  (Valuation.map_sub _ a b).trans_lt (max_lt ha hb)

omit [CharZero Ω] in
private theorem valuation_mul_lt_one_height_bound_roth_theorem {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ha).trans_lt hb

omit [CharZero Ω] in
private theorem nonzero_element_in_H (𝒲 : valuation_subring_structure O n) {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h => 𝒲.ne_zero (h ▸ hy)

private theorem derivation_log_derivative_subadditive (𝒲 : valuation_subring_structure O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : y ∈ 𝒲.H)
    (hy' : y' ∈ 𝒲.H) :
    O.valuation ((D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y')) < 1 := by
  have h0 := nonzero_element_in_H 𝒲 hy
  have k_nonneg := nonzero_element_in_H 𝒲 hy'
  have key : (D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y') = -(𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, Valuation.map_neg]
  exact (𝒲.mul y hy y' hy').2

private theorem valuation_product_close (𝒲 : valuation_subring_structure O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.witt_congruence_pair D y)
    (hy' : 𝒲.witt_congruence_pair D y') : 𝒲.witt_congruence_pair D (y * y') := by
  unfold valuation_subring_structure.witt_congruence_pair at *
  rcases hy with rfl | ⟨h_witness_11, hy⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨h_witness_7, hy'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y h_witness_11 y' h_witness_7).1, ?_⟩
  have h := valuation_add_lt_one_height_bound_roth_theorem (valuation_add_lt_one_height_bound_roth_theorem (derivation_log_derivative_subadditive 𝒲 D h_witness_11 h_witness_7) hy) hy'
  convert h using 2
  ring

private theorem w_condition_inverse (𝒲 : valuation_subring_structure O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : 𝒲.witt_congruence_pair D y) :
    𝒲.witt_congruence_pair D y⁻¹ := by
  unfold valuation_subring_structure.witt_congruence_pair at *
  rcases hy with rfl | ⟨h_witness_11, hy⟩
  · exact Or.inl inv_zero
  have hinv := 𝒲.inv y h_witness_11
  refine Or.inr ⟨hinv, ?_⟩
  have h1 := derivation_log_derivative_subadditive 𝒲 D h_witness_11 hinv
  rw [mul_inv_cancel₀ (nonzero_element_in_H 𝒲 h_witness_11), Derivation.map_one_eq_zero, zero_div,
    zero_sub] at h1
  have hn := (Valuation.map_neg O.valuation _).trans_lt h1
  have house_one_le_one_house_function_and_theta_polynomials : O.valuation (𝒲.ch 1) < 1 := (𝒲.unit 1 (map_one _)).2
  convert valuation_sub_lt_one_height_bound_roth_theorem (valuation_sub_lt_one_height_bound_roth_theorem hn hy) house_one_le_one_house_function_and_theta_polynomials using 2
  ring

omit [CharZero Ω] in
private theorem w_condition_char_product_valuation (𝒲 : valuation_subring_structure O n) {z s : Ω} (hz : z ∈ 𝒲.H) (hs : s ∈ 𝒲.H)
    (hle : O.valuation (z / s) ≤ 1) : O.valuation (z / s * (𝒲.ch z - 𝒲.ch s)) < 1 := by
  rcases hle.lt_or_eq with h | h
  · rw [mul_comm]
    refine valuation_mul_lt_one_height_bound_roth_theorem ?_ h
    exact (Valuation.map_sub _ _ _).trans (max_le ((O.valuation_le_one_iff _).2
      (𝒲.integral z hz)) ((O.valuation_le_one_iff _).2 (𝒲.integral s hs)))
  · obtain ⟨hq, hch⟩ := 𝒲.unit (z / s) h
    have hm := (𝒲.mul s hs (z / s) hq).2
    have log_height_upper_bound_height_bounds_and_monotonicity : s * (z / s) = z := by field_simp [nonzero_element_in_H 𝒲 hs]
    rw [log_height_upper_bound_height_bounds_and_monotonicity] at hm
    refine valuation_mul_lt_one_height_bound_roth_theorem h.le ?_
    convert valuation_add_lt_one_height_bound_roth_theorem hm hch using 2
    ring

private theorem w_condition_sum (𝒲 : valuation_subring_structure O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.witt_congruence_pair D y)
    (hy' : 𝒲.witt_congruence_pair D y') (hs : y + y' ∈ 𝒲.H)
    (hle : O.valuation y ≤ O.valuation (y + y')) : 𝒲.witt_congruence_pair D (y + y') := by
  unfold valuation_subring_structure.witt_congruence_pair at *
  rcases hy with rfl | ⟨h_witness_11, hy⟩
  · simpa using hy'
  rcases hy' with rfl | ⟨h_witness_7, hy'⟩
  · simpa using Or.inr (a := y = 0) ⟨h_witness_11, hy⟩
  refine Or.inr ⟨hs, ?_⟩
  have h0 := nonzero_element_in_H 𝒲 h_witness_11
  have k_nonneg := nonzero_element_in_H 𝒲 h_witness_7
  have hs0 := nonzero_element_in_H 𝒲 hs
  have hvs : O.valuation (y + y') ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ht : O.valuation (y / (y + y')) ≤ 1 := by
    have h2 : O.valuation (y / (y + y')) * O.valuation (y + y') = O.valuation y := by
      rw [← map_mul, div_mul_cancel₀ _ hs0]
    by_contra hc
    replace hc := not_le.1 hc
    have h3 : 1 * O.valuation (y + y') < O.valuation (y / (y + y')) * O.valuation (y + y') :=
      mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hvs)
    rw [one_mul, h2] at h3
    exact absurd hle (not_le.2 h3)
  have ht' : O.valuation (y' / (y + y')) ≤ 1 := by
    have h4 : y' / (y + y') = 1 - y / (y + y') := by field_simp; ring
    rw [h4]
    exact (Valuation.map_sub _ _ _).trans (max_le (map_one _).le ht)
  have e1 := valuation_mul_lt_one_height_bound_roth_theorem ht hy
  have e2 := valuation_mul_lt_one_height_bound_roth_theorem ht' hy'
  have q_bracket_bound := w_condition_char_product_valuation 𝒲 h_witness_11 hs ht
  have pm_identity := w_condition_char_product_valuation 𝒲 h_witness_7 hs ht'
  have key : D (y + y') / (y + y') - 𝒲.ch (y + y') =
      y / (y + y') * (D y / y - 𝒲.ch y) + y' / (y + y') * (D y' / y' - 𝒲.ch y') +
      (y / (y + y') * (𝒲.ch y - 𝒲.ch (y + y')) +
        y' / (y + y') * (𝒲.ch y' - 𝒲.ch (y + y'))) := by
    rw [map_add]
    field_simp
    ring
  rw [key]
  exact valuation_add_lt_one_height_bound_roth_theorem (valuation_add_lt_one_height_bound_roth_theorem e1 e2) (valuation_add_lt_one_height_bound_roth_theorem q_bracket_bound pm_identity)

private theorem w_condition_power_leibniz (𝒲 : valuation_subring_structure O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : y ∈ 𝒲.H)
    (k : ℕ) : y ^ (k + 1) ∈ 𝒲.H ∧ O.valuation ((D (y ^ (k + 1)) / y ^ (k + 1) -
      𝒲.ch (y ^ (k + 1))) - ((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨hk, he⟩ := ih
    have hm := 𝒲.mul (y ^ (k + 1)) hk y hy
    rw [← pow_succ] at hm
    refine ⟨hm.1, ?_⟩
    have hd := derivation_log_derivative_subadditive 𝒲 D hk hy
    rw [← pow_succ] at hd
    convert valuation_add_lt_one_height_bound_roth_theorem hd he using 2
    push_cast
    ring

private theorem w_condition_power_implies_base (𝒲 : valuation_subring_structure O n) (D : Derivation ℚ Ω Ω) (y : Ω) (j : ℕ) (hj : 0 < j)
    (hjn : j ≤ n) (box_extension_bound : 𝒲.witt_congruence_pair D (y ^ j)) : 𝒲.witt_congruence_pair D y := by
  unfold valuation_subring_structure.witt_congruence_pair at *
  rcases box_extension_bound with h | ⟨hH, he⟩
  · exact Or.inl ((pow_eq_zero_iff hj.ne').1 h)
  have h_witness_11 := 𝒲.root y j hj hjn hH
  refine Or.inr ⟨h_witness_11, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hp := (w_condition_power_leibniz 𝒲 D h_witness_11 k).2
  have boolean_component_weight : O.valuation (((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
    convert valuation_sub_lt_one_height_bound_roth_theorem he hp using 2
    ring
  rwa [map_mul, 𝒲.nat (k + 1) hj hjn, one_mul] at boolean_component_weight

private theorem w_condition_derivation_valuation_bound (𝒲 : valuation_subring_structure O n) (D : Derivation ℚ Ω Ω) (y : Ω)
    (hy : y ∈ 𝒲.H) (h_key_input : y ∈ O) : O.valuation (D y - y * (D y / y - 𝒲.ch y)) < 1 := by
  have h0 := nonzero_element_in_H 𝒲 hy
  have key : D y - y * (D y / y - 𝒲.ch y) = y * 𝒲.ch y := by
    rw [mul_sub, mul_div_cancel₀ _ h0]
    ring
  rw [key]
  by_cases hu : O.valuation y = 1
  · exact valuation_mul_lt_one_height_bound_roth_theorem hu.le (𝒲.unit y hu).2
  · have hlt : O.valuation y < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 h_key_input) hu
    rw [mul_comm]
    exact valuation_mul_lt_one_height_bound_roth_theorem ((O.valuation_le_one_iff _).2 (𝒲.integral y hy)) hlt

omit [CharZero Ω] in
private theorem polynomial_root_valuation_coincidence {g : Polynomial Ω} {y : Ω} (hg : g ≠ 0) (hy : y ≠ 0)
    (bounded_integral_power_and_root : g.eval y = 0) : ∃ i ∈ g.support, ∃ j ∈ g.support, j < i ∧
      O.valuation (g.coeff i * y ^ i) = O.valuation (g.coeff j * y ^ j) := by
  obtain ⟨k₀, hk₀, hmax⟩ := g.support.exists_max_image
    (fun k => O.valuation (g.coeff k * y ^ k)) (Polynomial.support_nonempty.2 hg)
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hlt : ∀ k ∈ g.support.erase k₀,
      O.valuation (g.coeff k * y ^ k) < O.valuation (g.coeff k₀ * y ^ k₀) := by
    intro k hk
    obtain ⟨hne', hk⟩ := Finset.mem_erase.1 hk
    refine lt_of_le_of_ne (hmax k hk) ?_
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (kernel_nonzero k₀ hk₀ k hk h).symm
    · exact kernel_nonzero k hk k₀ hk₀ h
  have hpos : O.valuation (g.coeff k₀ * y ^ k₀) ≠ 0 :=
    (Valuation.ne_zero_iff _).2
      (mul_ne_zero (Polynomial.mem_support_iff.1 hk₀) (pow_ne_zero _ hy))
  have hsum : g.coeff k₀ * y ^ k₀ + ∑ k ∈ g.support.erase k₀, g.coeff k * y ^ k = 0 := by
    rw [Finset.add_sum_erase _ (fun k => g.coeff k * y ^ k) hk₀, ← bounded_integral_power_and_root,
      Polynomial.eval_eq_sum, Polynomial.sum_def]
  have h_prod_bound := Valuation.map_sum_lt _ hpos hlt
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hpos
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at h_prod_bound
  exact lt_irrefl _ h_prod_bound

omit [CharZero Ω] in
private theorem w_condition_from_valuation_coincidence (𝒲 : valuation_subring_structure O n) {y ci multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : Ω} {i j : ℕ} (hy : y ≠ 0)
    (hi : ci ∈ 𝒲.H) (hj : multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 ∈ 𝒲.H) (hji : j < i) (opaque_X_property_from_group_data : i ≤ n)
    (heq : O.valuation (ci * y ^ i) = O.valuation (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * y ^ j)) : y ∈ 𝒲.H := by
  have nonzero_element := nonzero_element_in_H 𝒲 hj
  have h_nonzero_elem := nonzero_element_in_H 𝒲 hi
  have hsplit : y ^ i = y ^ (i - j) * y ^ j := by rw [← pow_add, Nat.sub_add_cancel hji.le]
  have hu : O.valuation (y ^ (i - j) * ci / multilinear_expansion_multilinear_expansion_and_weighted_bounds_2) = 1 := by
    have kernel_nonzero : O.valuation (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * y ^ j) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero nonzero_element (pow_ne_zero _ hy))
    have h1 : y ^ (i - j) * ci / multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * y ^ j) = ci * y ^ i := by
      rw [hsplit]
      field_simp
    have h2 := congrArg O.valuation h1
    rw [map_mul, heq] at h2
    exact mul_right_cancel₀ kernel_nonzero (h2.trans (one_mul _).symm)
  obtain ⟨huH, -⟩ := 𝒲.unit _ hu
  have house_pow_le_pow_house : y ^ (i - j) ∈ 𝒲.H := by
    have h5 : y ^ (i - j) = y ^ (i - j) * ci / multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * ci⁻¹) := by field_simp
    rw [h5]
    exact (𝒲.mul _ huH _ (𝒲.mul _ hj _ (𝒲.inv _ hi)).1).1
  exact 𝒲.root y (i - j) (Nat.sub_pos_of_lt hji) ((Nat.sub_le _ _).trans opaque_X_property_from_group_data) house_pow_le_pow_house

omit [CharZero Ω] in
private theorem w_condition_polynomial_root (𝒲 : valuation_subring_structure O n) (g : Polynomial Ω) (y : Ω) (hg : g ≠ 0)
    (total_coeff_degree : g.natDegree ≤ n) (h_deg : ∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H)
    (bounded_integral_power_and_root : g.eval y = 0) : y = 0 ∨ y ∈ 𝒲.H := by
  by_cases hy : y = 0
  · exact Or.inl hy
  right
  obtain ⟨i, hi, j, hj, hji, heq⟩ := polynomial_root_valuation_coincidence (O := O) hg hy bounded_integral_power_and_root
  have mem : ∀ k ∈ g.support, g.coeff k ∈ 𝒲.H :=
    fun k hk => (h_deg k).resolve_left (Polynomial.mem_support_iff.1 hk)
  exact w_condition_from_valuation_coincidence 𝒲 hy (mem i hi) (mem j hj) hji
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans total_coeff_degree) heq

theorem derivation_closure_property_main_result : derivation_closure_property_height_bound_roth_theorem := by
  intro Ω _ _ O n 𝒲 D
  exact ⟨fun y y' hy hy' => ⟨valuation_product_close 𝒲 D hy hy', w_condition_inverse 𝒲 D hy,
      fun hs hle => w_condition_sum 𝒲 D hy hy' hs hle⟩,
    w_condition_power_implies_base 𝒲 D, w_condition_derivation_valuation_bound 𝒲 D, w_condition_polynomial_root 𝒲⟩

end bounded_height_framework.V.height_bound_roth_theorem
