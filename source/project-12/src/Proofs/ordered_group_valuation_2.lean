import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace ordered_group_valuation

def mk (a : ℝ) (b : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_mk_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (log_cubed_bound x) (-valuation_int_part x) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, log_cubed_bound, valuation_int_part]

theorem gamma_mk_ne_zero (a : ℝ) (b : ℤ) : mk a b ≠ 0 := WithZero.coe_ne_zero

theorem gamma_mk_mul_gamma_ordered_group_construction (a a' : ℝ) (b b' : ℤ) : mk a b * mk a' b' = mk (a + a') (b + b') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem inv_mk_2 (a : ℝ) (b : ℤ) : (mk a b)⁻¹ = mk (-a) (-b) := by
  simp [mk]; rfl

theorem int_part_mk (a : ℝ) (b : ℤ) : valuation_int_part (mk a b) = -b := by simp [mk, valuation_int_part]
theorem real_part_mk (a : ℝ) (b : ℤ) : log_cubed_bound (mk a b) = a := by simp [mk, log_cubed_bound]

theorem gamma_mk_le_iff_gamma_ordered_group_construction (a a' : ℝ) (b b' : ℤ) : mk a b ≤ mk a' b' ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  simp only [mk, WithZero.coe_le_coe]
  exact Prod.Lex.le_iff

theorem gamma_one_eq_mk_zero_zero : (1 : Γ) = mk 0 0 := by simp [mk]; rfl

theorem one_valuation_int_part_algebraic_laws : valuation_int_part 1 = 0 := by rw [gamma_one_eq_mk_zero_zero, int_part_mk]; rfl
theorem log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound 1 = 0 := by rw [gamma_one_eq_mk_zero_zero, real_part_mk]

theorem second_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, gamma_mk_mul_gamma_ordered_group_construction, int_part_mk, int_part_mk, int_part_mk]; ring

theorem log_valuation_inv {x : Γ} (hx : x ≠ 0) : valuation_int_part x⁻¹ = -valuation_int_part x := by
  rw [eq_mk_of_ne_zero hx, inv_mk_2, int_part_mk, int_part_mk]

theorem valuation_div_ordered_group_valuation {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x / y) = valuation_int_part x - valuation_int_part y := by
  rw [div_eq_mul_inv, second_component_multiplicative hx (inv_ne_zero hy), log_valuation_inv hy]; ring

theorem residue_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ n ih => rw [pow_succ, second_component_multiplicative (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem valuation_finset_prod_ordered_group_valuation {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, f i ≠ 0) :
    valuation_int_part (∏ i ∈ s, f i) = ∑ i ∈ s, valuation_int_part (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [one_valuation_int_part_algebraic_laws]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, second_component_multiplicative (hf a) (Finset.prod_ne_zero_iff.mpr
      fun i _ => hf i), ih]

theorem gamma_order_anti_lex {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y ≤ valuation_int_part x) := by
  conv_lhs => rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy]
  rw [gamma_mk_le_iff_gamma_ordered_group_construction]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;>
    first | exact Or.inl h | exact Or.inr ⟨h1, by omega⟩

theorem lt_iff_ordering {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x) := by
  rw [← not_le, gamma_order_anti_lex hy hx]
  constructor
  · intro h
    rcases lt_trichotomy (log_cubed_bound x) (log_cubed_bound y) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by by_contra h2; exact h (Or.inr ⟨h1.symm, by omega⟩)⟩
    · exact absurd (Or.inl h1) h
  · rintro (h | ⟨h1, h2⟩) (h' | ⟨h_coeff_eq_9, h2'⟩) <;> linarith

end ordered_group_valuation

namespace ordered_group_valuation

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)

theorem valuation_mk_zero {g : F} (hg : g ≠ 0) : S.base_valuation g = mk (log_cubed_bound (S.base_valuation g)) 0 := by
  conv_lhs => rw [eq_mk_of_ne_zero ((Valuation.ne_zero_iff _).mpr hg)]
  rw [S.valuation_int_zero]; rfl

theorem valuation_lt_iff_leading_term_lt {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    S.base_valuation x < S.base_valuation y ↔ log_cubed_bound (S.base_valuation x) < log_cubed_bound (S.base_valuation y) := by
  rw [lt_iff_ordering ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.valuation_int_zero, S.valuation_int_zero]
  simp

theorem valuation_eq_one_iff_leading_term_eq_zero {x : F} (hx : x ≠ 0) : S.base_valuation x = 1 ↔ log_cubed_bound (S.base_valuation x) = 0 := by
  constructor
  · intro h; rw [h, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  · intro h; rw [valuation_mk_zero S hx, h, gamma_one_eq_mk_zero_zero]

theorem valuation_monotone_lt {x y : F} (h : S.base_valuation x < S.base_valuation y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx; rw [map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  rw [valuation_lt_iff_leading_term_lt S hx hy] at h
  rw [lt_iff_ordering ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.size, S.size]
  exact Or.inl h

theorem valuation_sub_lt_implies_eq_val {x y : F} (h : S.base_valuation (x - y) < S.base_valuation y) (d : S.Dir) :
    valuation_int_part (S.w d x) = valuation_int_part (S.w d y) := by
  have := valuation_monotone_lt S h d
  rw [Valuation.map_eq_of_sub_lt (S.w d) this]

theorem valuation_le_one_iff_nonneg_ordered_group_valuation {g : F} (hg : S.base_valuation g = 1) (d : S.Dir) : S.w d g ≤ 1 ↔ 0 ≤ valuation_int_part (S.w d g) := by
  have permuted_u_nonzero : g ≠ 0 := by rintro rfl; simp at hg
  rw [gamma_order_anti_lex ((Valuation.ne_zero_iff _).mpr permuted_u_nonzero) one_ne_zero, one_valuation_int_part_algebraic_laws, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, S.size, hg, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  simp

theorem valuation_lt_one_iff_pos {g : F} (hg : S.base_valuation g = 1) (d : S.Dir) : S.w d g < 1 ↔ 0 < valuation_int_part (S.w d g) := by
  have permuted_u_nonzero : g ≠ 0 := by rintro rfl; simp at hg
  rw [lt_iff_ordering ((Valuation.ne_zero_iff _).mpr permuted_u_nonzero) one_ne_zero, one_valuation_int_part_algebraic_laws, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, S.size, hg, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  simp

theorem valuation_algebra_map_le_one_ordered_group_valuation {c : K} (hc : S.base_valuation (algebraMap K F c) ≤ 1) (d : S.Dir) :
    S.w d (algebraMap K F c) ≤ 1 := by
  by_cases c0 : c = 0
  · simp [c0]
  have h0 : algebraMap K F c ≠ 0 := by simpa using c0
  have hc' : log_cubed_bound (S.base_valuation (algebraMap K F c)) ≤ 0 := by
    rw [gamma_order_anti_lex ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at hc
    rcases hc with h | h
    · exact h.le
    · exact h.1.le
  rw [gamma_order_anti_lex ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, one_valuation_int_part_algebraic_laws, S.size, S.const]
  rcases hc'.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem valuation_algebra_map_eq_one_ordered_group_valuation {c : K} (hc : S.base_valuation (algebraMap K F c) = 1) (d : S.Dir) :
    S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by rintro h; rw [h] at hc; simp at hc
  rw [eq_mk_of_ne_zero ((Valuation.ne_zero_iff _).mpr h0), S.size, S.const, hc, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, gamma_one_eq_mk_zero_zero]; rfl

theorem valuation_strict_inequality_ordered_group_valuation {g : F} (hg : S.base_valuation g = 1) {d : S.Dir} (hd : valuation_int_part (S.w d g) < 0) {c : K}
    (hc : S.base_valuation (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) < S.w d g := by
  have h1 : 1 < S.w d g := by
    rw [← not_le, valuation_le_one_iff_nonneg_ordered_group_valuation S hg]; omega
  exact lt_of_le_of_lt (valuation_algebra_map_le_one_ordered_group_valuation S hc d) h1

end ordered_group_valuation

namespace ordered_group_valuation

theorem key_inequality_bound_ordered_group_valuation (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (hk : ∀ i, 0 < k i) (hl : 0 < l) (X : Prop)
    (o h_gamma_bound_5 : ℤ) (search_elimination : Fin r → ℤ) (degree_bound_eq_2 : o < 0 → ∀ i, search_elimination i = o) (hnon : 0 ≤ o → ∀ i, 0 ≤ search_elimination i)
    (huniq : ∀ i j, 0 < search_elimination i → 0 < search_elimination j → i = j) (c1 : o - 1 ≤ h_gamma_bound_5) (c2 : 0 ≤ o → 0 ≤ h_gamma_bound_5)
    (matrix_divisibility_implies_subspace_preservation : X → o ≤ h_gamma_bound_5) (search_elim_bound : ∀ i, search_elimination i - 1 ≤ h_gamma_bound_5) (h_search_elim_bound : X → ∀ i, search_elimination i ≤ h_gamma_bound_5)
    (monomial_weight : ¬X → (o < 0 → (l : ℤ) ∣ o) ∧ ∀ i, 0 < search_elimination i → (k i : ℤ) ∣ search_elimination i) :
    ((r : ℚ) - 1) * ((max 0 (-o) : ℤ) : ℚ) - ((max 0 (-o) : ℤ) : ℚ) / l -
      ∑ i, ((max 0 (search_elimination i) : ℤ) : ℚ) / k i ≤ ((h_gamma_bound_5 - ∑ i, search_elimination i : ℤ) : ℚ) := by
  have hlq : (0 : ℚ) < l := by exact_mod_cast hl
  rcases lt_or_ge o 0 with ho | ho
  · have open_immersion_iso := degree_bound_eq_2 ho
    have morphism_evaluation_at_points : ∀ i, ((max 0 (search_elimination i) : ℤ) : ℚ) / k i = 0 := fun i => by
      rw [open_immersion_iso i, max_eq_left ho.le]; simp
    rw [Finset.sum_eq_zero (fun i _ => morphism_evaluation_at_points i)]
    simp only [open_immersion_iso, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [max_eq_right (by omega)]
    push_cast
    by_cases hX : X
    · have := matrix_divisibility_implies_subspace_preservation hX
      have : (0 : ℚ) ≤ (-(o : ℚ)) / l :=
        div_nonneg (by exact_mod_cast (by omega : (0:ℤ) ≤ -o)) hlq.le
      have : (o : ℚ) ≤ h_gamma_bound_5 := by exact_mod_cast matrix_divisibility_implies_subspace_preservation hX
      nlinarith
    · have hd := (monomial_weight hX).1 ho
      have hle : (l : ℤ) ≤ -o := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hd)
      have : (1 : ℚ) ≤ (-(o : ℚ)) / l := by
        rw [le_div_iff₀ hlq, one_mul]; exact_mod_cast hle
      have : (o : ℚ) - 1 ≤ h_gamma_bound_5 := by exact_mod_cast c1
      nlinarith
  · rw [max_eq_left (by omega)]
    simp only [Int.cast_zero, mul_zero, zero_div, zero_sub]
    by_cases hex : ∃ i, 0 < search_elimination i
    · obtain ⟨i, hi⟩ := hex
      have hj : ∀ j, j ≠ i → search_elimination j = 0 := fun j hji => by
        have := hnon ho j
        by_contra h0
        exact hji (huniq j i (by omega) hi)
      have hs : ∑ j, search_elimination j = search_elimination i := Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp)
      have hs' : ∑ j, ((max 0 (search_elimination j) : ℤ) : ℚ) / k j = (search_elimination i : ℚ) / k i := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji]; simp) (by simp),
          max_eq_right hi.le]
      rw [hs, hs']
      have nat_degree_le_k : (0 : ℚ) < k i := by exact_mod_cast hk i
      push_cast
      by_cases hX : X
      · have : (search_elimination i : ℚ) ≤ h_gamma_bound_5 := by exact_mod_cast h_search_elim_bound hX i
        have : (0 : ℚ) ≤ (search_elimination i : ℚ) /      k i := div_nonneg (by exact_mod_cast hi.le) nat_degree_le_k.le
        linarith
      · have hd := (monomial_weight hX).2 i hi
        have hle : (k i : ℤ) ≤ search_elimination i := Int.le_of_dvd hi hd
        have : (1 : ℚ) ≤ (search_elimination i : ℚ) / k i := by
          rw [le_div_iff₀ nat_degree_le_k, one_mul]; exact_mod_cast hle
        have : (search_elimination i : ℚ) - 1 ≤ h_gamma_bound_5 := by exact_mod_cast search_elim_bound i
        linarith
    · push Not at hex
      have h0 : ∀ i, search_elimination i = 0 := fun i => le_antisymm (hex i) (hnon ho i)
      simp only [h0, max_self, Int.cast_zero, zero_div, Finset.sum_const_zero, sub_zero, neg_zero]
      exact_mod_cast c2 ho

end ordered_group_valuation

namespace ordered_group_valuation

theorem direction_sum_bound {Dir : Type} (s : Finset Dir) (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (P H : Dir → ℚ)
    (Z : Fin r → Dir → ℚ) (hP : ∀ d, 0 ≤ P d) (d0 : Dir) (moller_character_formula : d0 ∈ s) (hP0 : 0 < P d0)
    (hH : ∑ d ∈ s, H d = 0) (morphism_evaluation_at_points : ∀ i, ∑ d ∈ s, Z i d = ∑ d ∈ s, P d)
    (existence_special_eigenvector : ∀ d, ((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i ≤ H d) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  set N := ∑ d ∈ s, P d with hN
  have h_pos_n : 0 < N := lt_of_lt_of_le hP0 (Finset.single_le_sum (fun d _ => hP d) moller_character_formula)
  have E : ∑ d ∈ s, (((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i) =
      N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) := by
    have h1 : ∑ d ∈ s, ((r : ℚ) - 1) * P d = ((r : ℚ) - 1) * N := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ d ∈ s, P d / l = N / l := (Finset.sum_div _ _ _).symm
    have h3 : ∑ d ∈ s, ∑ i, Z i d / k i = ∑ i, N / k i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_div, morphism_evaluation_at_points]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    have h4 : N * ∑ i, (1 : ℚ) / k i = ∑ i, N / k i := by
      rw [Finset.mul_sum]; simp only [mul_one_div]
    linear_combination h4
  have hle : N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) ≤ 0 := by
    rw [← E, ← hH]; exact Finset.sum_le_sum fun d _ => existence_special_eigenvector d
  by_contra hq
  have : 0 < (r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i := by linarith
  have := mul_pos h_pos_n this
  linarith

end ordered_group_valuation

namespace ordered_group_valuation

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)

def is_good_element_ordered_group_valuation (X : Set S.Dir) (t : F) : Prop := alg_indep_data_algebraic_independence_bounding S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.base_valuation (D g * t) = S.base_valuation g * S.base_valuation (D t) →
    ∀ d, valuation_int_part (S.w d g) - 1 ≤ valuation_int_part (S.w d (D g)) ∧ (0 ≤ valuation_int_part (S.w d g) → 0 ≤ valuation_int_part (S.w d (D g))) ∧
      (d ∈ X → valuation_int_part (S.w d g) ≤ valuation_int_part (S.w d (D g)))

theorem valuation_subtraction_preserves_one {g : F} (hg : S.base_valuation g = 1) {d0 : S.Dir} (moller_character_formula : valuation_int_part (S.w d0 g) < 0) {c : K}
    (hc : S.base_valuation (algebraMap K F c) ≤ 1) : S.base_valuation (g - algebraMap K F c) = 1 := by
  have e : S.w d0 (g - algebraMap K F c) = S.w d0 g := by
    apply Valuation.map_eq_of_sub_lt
    rw [show g - algebraMap K F c - g = -algebraMap K F c by ring, Valuation.map_neg]
    exact valuation_strict_inequality_ordered_group_valuation S hg moller_character_formula hc
  have permuted_u_nonzero : S.w d0 g ≠ 0 := by
    intro h0; rw [h0, valuation_int_part] at moller_character_formula; simp at moller_character_formula
  have h0 : g - algebraMap K F c ≠ 0 := by
    intro h; rw [h, map_zero] at e; exact permuted_u_nonzero e.symm
  rw [valuation_eq_one_iff_leading_term_eq_zero S h0, ← S.size d0, e, S.size, hg, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]

theorem combined_construction (X : Set S.Dir) {t : F} (hT : is_good_element_ordered_group_valuation S X t) {g : F} (hg : S.base_valuation g = 1) {d0 : S.Dir}
    (moller_character_formula : valuation_int_part (S.w d0 g) < 0) {r : ℕ} (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ)
    (hk : ∀ i, Odd (k i)) (hl : Odd l)
    (hc : ∀ i, S.base_valuation (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.base_valuation (algebraMap K F (c i - c j)) = 1)
    (log_height_division_bound : ∀ d, d ∉ X → (valuation_int_part (S.w d g) < 0 → (l : ℤ) ∣ valuation_int_part (S.w d g)) ∧ ∀ i,
      0 < valuation_int_part (S.w d (g - algebraMap K F (c i))) → (k i : ℤ) ∣ valuation_int_part (S.w d (g - algebraMap K F (c i))))
    (h_base_case : S.base_valuation (D g * t) = S.base_valuation g * S.base_valuation (D t)) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  obtain ⟨_, ht, h_t_remainder⟩ := hT
  have permuted_u_nonzero : g ≠ 0 := by rintro rfl; simp at hg
  set gi : Fin r → F := fun i => g - algebraMap K F (c i) with hgi
  have h_delta_index_eq_one : ∀ i, S.base_valuation (gi i) = 1 := fun i => valuation_subtraction_preserves_one S hg moller_character_formula (hc i).1
  have gi_ne_zero : ∀ i, gi i ≠ 0 := fun i h => by have := h_delta_index_eq_one i; rw [h] at this; simp at this
  have h_d_gi : ∀ i, D (gi i) = D g := fun i => by simp [hgi]
  have h_smooth_map : S.base_valuation (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have h_dg_ne_zero : D g ≠ 0 := by
    intro h0; rw [h0, zero_mul, map_zero, hg, one_mul] at h_base_case; exact h_smooth_map h_base_case.symm
  have cg := h_t_remainder g permuted_u_nonzero h_base_case
  have valuation_int_part_bound : ∀ i d, valuation_int_part (S.w d (gi i)) - 1 ≤ valuation_int_part (S.w d (D g)) ∧
      (0 ≤ valuation_int_part (S.w d (gi i)) → 0 ≤ valuation_int_part (S.w d (D g))) ∧
      (d ∈ X → valuation_int_part (S.w d (gi i)) ≤ valuation_int_part (S.w d (D g))) := fun i d => by
    have := h_t_remainder (gi i) (gi_ne_zero i) (by rw [h_d_gi i, h_delta_index_eq_one i, ← hg]; exact h_base_case) d
    rwa [h_d_gi i] at this
  set h := D g / ∏ i, gi i with hh
  have proj_onto_special_set : ∏ i, gi i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => gi_ne_zero i
  have h0 : h ≠ 0 := div_ne_zero h_dg_ne_zero proj_onto_special_set
  have nz : ∀ d {x : F}, x ≠ 0 → S.w d x ≠ 0 := fun d x hx => (Valuation.ne_zero_iff _).mpr hx
  have h_o_le_h : ∀ d, valuation_int_part (S.w d h) = valuation_int_part (S.w d (D g)) - ∑ i, valuation_int_part (S.w d (gi i)) := by
    intro d
    rw [hh, map_div₀, valuation_div_ordered_group_valuation (nz d h_dg_ne_zero) (nz d proj_onto_special_set), map_prod, valuation_finset_prod_ordered_group_valuation _ _ fun i => nz d (gi_ne_zero i)]
  have pole : ∀ d, valuation_int_part (S.w d g) < 0 → ∀ i, valuation_int_part (S.w d (gi i)) = valuation_int_part (S.w d g) := by
    intro d hd i
    congr 1
    apply Valuation.map_eq_of_sub_lt
    rw [show gi i - g = -algebraMap K F (c i) by simp [hgi], Valuation.map_neg]
    exact valuation_strict_inequality_ordered_group_valuation S hg hd (hc i).1
  have h_valuation_nonneg : ∀ d, 0 ≤ valuation_int_part (S.w d g) → ∀ i, 0 ≤ valuation_int_part (S.w d (gi i)) := by
    intro d hd i
    rw [← valuation_le_one_iff_nonneg_ordered_group_valuation S (h_delta_index_eq_one i)]
    have h1 := (valuation_le_one_iff_nonneg_ordered_group_valuation S hg d).mpr hd
    have h2 := valuation_algebra_map_le_one_ordered_group_valuation S (hc i).1 d
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h2)
  have uniq : ∀ d i j, 0 < valuation_int_part (S.w d (gi i)) → 0 < valuation_int_part (S.w d (gi j)) → i = j := by
    intro d i j hi hj
    by_contra hij
    rw [← valuation_lt_one_iff_pos S (h_delta_index_eq_one i)] at hi
    rw [← valuation_lt_one_iff_pos S (h_delta_index_eq_one j)] at hj
    have e : gi j - gi i = algebraMap K F (c i - c j) := by simp [hgi]
    have h3 := valuation_algebra_map_eq_one_ordered_group_valuation S ((hc i).2 j hij) d
    rw [← e] at h3
    have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hj hi)
    rw [h3] at this
    exact lt_irrefl _ this
  have kpos : ∀ i, 0 < k i := fun i => (hk i).pos
  have positive_scale_bound : 0 < l := hl.pos
  set s : Finset S.Dir := (S.fin h).toFinset ∪ (S.fin g).toFinset ∪
    Finset.univ.biUnion fun i => (S.fin (gi i)).toFinset with hs
  have hsum : ∀ x : F, (x = h ∨ x = g ∨ ∃ i, x = gi i) → ∑ d ∈ s, valuation_int_part (S.w d x) = 0 := by
    intro x hx
    rw [← finsum_eq_sum_of_support_subset _ ?_]
    · exact S.sum x
    intro d hd
    have hd' : d ∈ {d | valuation_int_part (S.w d x) ≠ 0} := hd
    simp only [hs, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
      Set.iUnion_true, Set.mem_union, Set.mem_iUnion, Set.Finite.coe_toFinset]
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Or.inl hd')
    · exact Or.inl (Or.inr hd')
    · exact Or.inr ⟨i, hd'⟩
  have rel : ∀ d i, max 0 (valuation_int_part (S.w d (gi i))) = valuation_int_part (S.w d (gi i)) + max 0 (-valuation_int_part (S.w d g)) := by
    intro d i
    rcases lt_or_ge (valuation_int_part (S.w d g)) 0 with ho | ho
    · rw [pole d ho i]; omega
    · have := h_valuation_nonneg d ho i; omega
  have h_d0_in_s : d0 ∈ s := by
    simp only [hs, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr (show valuation_int_part (S.w d0 g) ≠ 0 by omega))
  refine direction_sum_bound s r k l (fun d => ((max 0 (-valuation_int_part (S.w d g)) : ℤ) : ℚ)) (fun d => (valuation_int_part (S.w d h) : ℚ))
    (fun i d => ((max 0 (valuation_int_part (S.w d (gi i))) : ℤ) : ℚ)) (fun d => by exact_mod_cast le_max_left _ _)
    d0 h_d0_in_s (by exact_mod_cast (show 0 < max 0 (-valuation_int_part (S.w d0 g)) by omega)) ?_ ?_ ?_
  · have := hsum h (Or.inl rfl)
    exact_mod_cast this
  · intro i
    have := hsum (gi i) (Or.inr (Or.inr ⟨i, rfl⟩))
    simp only [rel]
    push_cast
    rw [Finset.sum_add_distrib]
    have h' : ∑ d ∈ s, (valuation_int_part (S.w d (gi i)) : ℚ) = 0 := by exact_mod_cast this
    rw [h', zero_add]
  · intro d
    have := key_inequality_bound_ordered_group_valuation r k l kpos positive_scale_bound (d ∈ X) (valuation_int_part (S.w d g)) (valuation_int_part (S.w d (D g)))
      (fun i => valuation_int_part (S.w d (gi i))) (pole d) (h_valuation_nonneg d) (uniq d) (cg d).1 (cg d).2.1 (cg d).2.2
      (fun i => (valuation_int_part_bound i d).1) (fun hX i => (valuation_int_part_bound i d).2.2 hX) (fun hX => log_height_division_bound d hX)
    rw [← h_o_le_h d] at this
    exact this

end ordered_group_valuation

namespace ordered_group_valuation

theorem odd_divides_two_mul {n : ℕ} (hn : Odd n) {m : ℤ} (h : (n : ℤ) ∣ 2 * m) : (n : ℤ) ∣ m :=
  (Int.isCoprime_two_right.mpr (by exact_mod_cast hn.natCast)).dvd_of_dvd_mul_left h

theorem square_le_one_implies_le_one {x : Γ} (h : x ^ 2 ≤ 1) : x ≤ 1 := by
  by_contra h1
  have h1 : 1 < x := lt_of_not_ge h1
  have : 1 * x ≤ x * x := mul_le_mul_left h1.le x
  rw [one_mul, ← sq] at this
  exact absurd (lt_of_lt_of_le h1 this) (not_lt.mpr h)

theorem square_eq_one_implies_eq_one {x : Γ} (h : x ^ 2 = 1) : x = 1 := by
  refine le_antisymm (square_le_one_implies_le_one h.le) ?_
  by_contra h1
  have h1 : x < 1 := lt_of_not_ge h1
  have : x * x ≤ x * 1 := mul_le_mul_right h1.le x
  rw [mul_one, ← sq, h] at this
  exact absurd (lt_of_le_of_lt this h1) (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)

theorem derivative_component_bound : S.base_valuation (2 : F) < 1 := by
  have := S.small; simpa using this

theorem valuation_two_mul_lt_one {x : F} (hx : S.base_valuation x ≤ 1) : S.base_valuation (2 * x) < 1 := by
  rw [map_mul]
  calc S.base_valuation 2 * S.base_valuation x ≤ S.base_valuation 2 * 1 := mul_le_mul_right hx _
    _ = S.base_valuation 2 := mul_one _
    _ < 1 := derivative_component_bound S

theorem lemma_cardinality_bound {X : Set S.Dir} {t : F} (hT : is_good_element_ordered_group_valuation S X t) {g : F} (hg : S.base_valuation g = 1)
    (hna : S.base_valuation (D g * t) ≠ S.base_valuation g * S.base_valuation (D t)) : ∃ a, S.base_valuation (g - a ^ 2) < 1 := by
  obtain ⟨⟨⟨_, hnorm, happ⟩, h_obtain_mid⟩, ht, _⟩ := hT
  obtain ⟨a, b, he⟩ := happ g
  rw [hg, mul_one] at he
  have he1 := lt_of_le_of_lt he (derivative_component_bound S)
  set e := g - a ^ 2 - t * b ^ 2 with e_def
  have hs1 : S.base_valuation (a ^ 2 + t * b ^ 2) = 1 := by
    rw [← hg]; apply Valuation.map_eq_of_sub_lt
    rw [show a ^ 2 + t * b ^ 2 - g = -e by rw [e_def]; ring, Valuation.map_neg, hg]; exact he1
  rw [hnorm] at hs1
  have main_implication_one_holds_number_theoretic_transfer : S.base_valuation a ^ 2 ≤ 1 := hs1 ▸ le_max_left _ _
  have hb2 : S.base_valuation t * S.base_valuation b ^ 2 ≤ 1 := hs1 ▸ le_max_right _ _
  have imaginary_part_inequality := square_le_one_implies_le_one main_implication_one_holds_number_theoretic_transfer
  have kernel_vanishes_on_range_complement : S.base_valuation (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have delta_index_pos_2 : 0 < S.base_valuation (D t) := zero_lt_iff.mpr kernel_vanishes_on_range_complement
  have product_valuation_bound_relation_valuation_construction : S.base_valuation (t * b ^ 2) < 1 := by
    by_contra independent_on_Z
    have h1 : S.base_valuation (t * b ^ 2) = 1 := by
      rw [map_mul, map_pow] at independent_on_Z ⊢; exact le_antisymm hb2 (not_lt.mp independent_on_Z)
    apply hna
    rw [hg, one_mul]
    have h_valuation_bound_7 : D g * t = (D e * t + 2 * a * (D a * t) + 2 * (t * b) * (D b * t)) +
        (t * b ^ 2) * D t := by
      have : g = e + a ^ 2 + t * b ^ 2 := by rw [e_def]; ring
      rw [this, map_add, map_add, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul]
      ring
    rw [h_valuation_bound_7, Valuation.map_add_eq_of_lt_right, map_mul, h1, one_mul]
    rw [map_mul, h1, one_mul]
    have h_lower_bound_3 : ∀ y : Γ, y ≤ S.base_valuation 2 * S.base_valuation (D t) → y < S.base_valuation (D t) := fun y hy =>
      lt_of_le_of_lt hy (by
        calc S.base_valuation 2 * S.base_valuation (D t) < 1 * S.base_valuation (D t) := mul_lt_mul_of_pos_right (derivative_component_bound S) delta_index_pos_2
          _ = S.base_valuation (D t) := one_mul _)
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · calc S.base_valuation (D e * t) ≤ S.base_valuation e * S.base_valuation (D t) := h_obtain_mid e
        _ < 1 * S.base_valuation (D t) := mul_lt_mul_of_pos_right he1 delta_index_pos_2
        _ = S.base_valuation (D t) := one_mul _
    · apply h_lower_bound_3
      rw [map_mul, map_mul]
      calc S.base_valuation 2 * S.base_valuation a * S.base_valuation (D a * t) ≤ S.base_valuation 2 * S.base_valuation a * (S.base_valuation a * S.base_valuation (D t)) :=
            mul_le_mul_right (h_obtain_mid a) _
        _ = S.base_valuation 2 * (S.base_valuation a ^ 2 * S.base_valuation (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.base_valuation 2 * (1 * S.base_valuation (D t)) := mul_le_mul_right (mul_le_mul_left main_implication_one_holds_number_theoretic_transfer _) _
        _ = S.base_valuation 2 * S.base_valuation (D t) := by rw [one_mul]
    · apply h_lower_bound_3
      rw [map_mul, map_mul, map_mul]
      calc S.base_valuation 2 * (S.base_valuation t * S.base_valuation b) * S.base_valuation (D b * t) ≤
            S.base_valuation 2 * (S.base_valuation t * S.base_valuation b) * (S.base_valuation b * S.base_valuation (D t)) := mul_le_mul_right (h_obtain_mid b) _
        _ = S.base_valuation 2 * ((S.base_valuation t * S.base_valuation b ^ 2) * S.base_valuation (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.base_valuation 2 * (1 * S.base_valuation (D t)) := mul_le_mul_right (mul_le_mul_left hb2 _) _
        _ = S.base_valuation 2 * S.base_valuation (D t) := by rw [one_mul]
  refine ⟨a, ?_⟩
  rw [show g - a ^ 2 = e + t * b ^ 2 by rw [e_def]; ring]
  exact Valuation.map_add_lt _ he1 product_valuation_bound_relation_valuation_construction

end ordered_group_valuation

namespace ordered_group_valuation

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)

theorem valuation_square_relation {x y : F} (hx : S.base_valuation x = 1) (h : S.base_valuation (x - y ^ 2) < 1) :
    S.base_valuation y = 1 ∧ ∀ d, valuation_int_part (S.w d x) = 2 * valuation_int_part (S.w d y) := by
  have h2 : S.base_valuation (y ^ 2) = 1 := by
    rw [← hx]; apply Valuation.map_eq_of_sub_lt
    rw [show y ^ 2 - x = -(x - y ^ 2) by ring, Valuation.map_neg, hx]; exact h
  have parameter_y_at_least_one : S.base_valuation y = 1 := square_eq_one_implies_eq_one (by rw [← map_pow]; exact h2)
  have residual_vector : y ≠ 0 := by rintro rfl; simp at parameter_y_at_least_one
  refine ⟨parameter_y_at_least_one, fun d => ?_⟩
  rw [valuation_sub_lt_implies_eq_val S (by rw [h2]; exact h) d, map_pow,
    residue_pow ((Valuation.ne_zero_iff _).mpr residual_vector) 2]
  push_cast; ring

theorem valuation_subtraction_chain {a A g : F} (hA : S.base_valuation A ≤ 1) (ha : S.base_valuation a ≤ 1) (hga : S.base_valuation (g - a ^ 2) < 1) :
    S.base_valuation (g - A ^ 2 - (a - A) ^ 2) < 1 := by
  rw [show g - A ^ 2 - (a - A) ^ 2 = (g - a ^ 2) + 2 * (A * (a - A)) by ring]
  refine Valuation.map_add_lt _ hga (valuation_two_mul_lt_one S ?_)
  rw [map_mul]
  calc S.base_valuation A * S.base_valuation (a - A) ≤ S.base_valuation A * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le ha hA)) _
    _ = S.base_valuation A := mul_one _
    _ ≤ 1 := hA

theorem valuation_difference_of_squares {B C : F} (hB : S.base_valuation B ≤ 1) (hC : S.base_valuation C ≤ 1) (h : S.base_valuation (B ^ 2 - C ^ 2) = 1) :
    S.base_valuation (B - C) = 1 := by
  apply square_eq_one_implies_eq_one
  rw [← map_pow, ← h]
  apply Valuation.map_eq_of_sub_lt
  rw [show (B - C) ^ 2 - (B ^ 2 - C ^ 2) = 2 * (C * (C - B)) by ring, h]
  refine valuation_two_mul_lt_one S ?_
  rw [map_mul]
  calc S.base_valuation C * S.base_valuation (C - B) ≤ S.base_valuation C * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le hC hB)) _
    _ = S.base_valuation C := mul_one _
    _ ≤ 1 := hC

theorem ite_one_zero [IsAlgClosed K] (X : Set S.Dir) {t : F} (hT : is_good_element_ordered_group_valuation S X t) {r : ℕ} (k : Fin r → ℕ)
    (l : ℕ) (hk : ∀ i, Odd (k i)) (hl : Odd l) (d0 : S.Dir) (n : ℕ) :
    ∀ (g : F) (c : Fin r → K), S.base_valuation g = 1 → valuation_int_part (S.w d0 g) = -(n : ℤ) → 0 < n →
    (∀ i, S.base_valuation (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.base_valuation (algebraMap K F (c i - c j)) = 1) →
    (∀ d, d ∉ X → (valuation_int_part (S.w d g) < 0 → (l : ℤ) ∣ valuation_int_part (S.w d g)) ∧ ∀ i,
      0 < valuation_int_part (S.w d (g - algebraMap K F (c i))) →
        (k i : ℤ) ∣ valuation_int_part (S.w d (g - algebraMap K F (c i)))) →
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g c hg hn norm_self_positive hc log_height_division_bound
  by_cases h_base_case : S.base_valuation (D g * t) = S.base_valuation g * S.base_valuation (D t)
  · exact combined_construction S X hT hg (d0 := d0) (by omega) c k l hk hl hc log_height_division_bound h_base_case
  obtain ⟨a, ha⟩ := lemma_cardinality_bound S hT hg h_base_case
  obtain ⟨a1, hga⟩ := valuation_square_relation S hg ha
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (n := 2) two_pos
  have h_chart_def : ∀ i, algebraMap K F (c i) = algebraMap K F (s i) ^ 2 := fun i => by
    rw [← hs i, map_pow]
  have hA1 : ∀ i, S.base_valuation (algebraMap K F (s i)) ≤ 1 := fun i =>
    square_le_one_implies_le_one (by rw [← map_pow, ← h_chart_def]; exact (hc i).1)
  have alg_elem_in_bot_over_alg_closed : ∀ i d, valuation_int_part (S.w d (g - algebraMap K F (c i))) =
      2 * valuation_int_part (S.w d (a - algebraMap K F (s i))) := fun i d => by
    have hu := valuation_subtraction_preserves_one S hg (show valuation_int_part (S.w d0 g) < 0 by omega) (hc i).1
    rw [h_chart_def i] at hu ⊢
    exact (valuation_square_relation S hu (valuation_subtraction_chain S (hA1 i) a1.le ha)).2 d
  have hm : valuation_int_part (S.w d0 a) = -((n / 2 : ℕ) : ℤ) := by have := hga d0; omega
  have h0 := hga d0
  refine ih (n / 2) (by omega) a s a1 hm (by omega) ?_ ?_
  · intro i
    refine ⟨hA1 i, fun j hij => ?_⟩
    rw [map_sub]
    apply valuation_difference_of_squares S (hA1 i) (hA1 j)
    rw [← h_chart_def, ← h_chart_def, ← map_sub]
    exact (hc i).2 j hij
  · intro d hd
    obtain ⟨h1, h2⟩ := log_height_division_bound d hd
    refine ⟨fun hneg => odd_divides_two_mul hl ?_, fun i hpos => odd_divides_two_mul (hk i) ?_⟩
    · rw [← hga d]; exact h1 (by rw [hga d]; omega)
    · rw [← alg_elem_in_bot_over_alg_closed i d]; exact h2 i (by rw [alg_elem_in_bot_over_alg_closed i d]; omega)

end ordered_group_valuation

theorem ordered_group_valuation : rational_sum_bound := by
  intro K F _ _ _ _ _ D u _ S X g r c k l hC hg hnc hk hl hc _ log_height_division_bound
  obtain ⟨t, hT⟩ := hC
  obtain ⟨d0, moller_character_formula⟩ : ∃ d0, valuation_int_part (S.w d0 g) < 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := S.regular g fun d => (ordered_group_valuation.valuation_le_one_iff_nonneg_ordered_group_valuation S hg d).mpr (h d)
    exact hnc a ha
  exact ordered_group_valuation.ite_one_zero S X hT k l hk hl d0 (-valuation_int_part (S.w d0 g)).toNat g c hg (by omega) (by omega) hc
    log_height_division_bound

end bounded_height_framework.valuation_dichotomy_main
