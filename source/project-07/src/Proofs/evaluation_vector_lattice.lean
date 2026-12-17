module

public import Proofs.lattice_point_conjectures

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data bounded_height_framework.divisor_bound_lattice_geometry.pair_nonvanishing_indexed_family

namespace evaluation_vector_indices


def offset_high_indices (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![4, 5, 6] i)

def offset_low_indices (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![1, 2, 3] i)

def offset_high_plus_one_indices (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![7, 8, 9] i)

def cross_product_2x3 (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) : ℚ := d 0 i * d 1 j - d 0 j * d 1 i

theorem base_index_in_left (c : Fin 3) (t : Fin 2) : variable_type_map c (pair_index_map_lattice_point_cardinality_bounds c t) = .inl t := by
  fin_cases c <;> fin_cases t <;> rfl

theorem eval_at_base_index (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : evaluation_vector_lattice_point_cardinality_bounds c x x₀ (variable_type_map c i) = x i := by
  fin_cases c <;> fin_cases i <;> simp [evaluation_vector_lattice_point_cardinality_bounds, variable_type_map, pair_index_map_lattice_point_cardinality_bounds]

theorem eval_at_offset_high (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : evaluation_vector_lattice_point_cardinality_bounds c x x₀ (offset_high_indices i) = x i + 1 := by
  fin_cases i <;> simp [evaluation_vector_lattice_point_cardinality_bounds, offset_high_indices]

theorem eval_at_offset_low (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : evaluation_vector_lattice_point_cardinality_bounds c x x₀ (offset_low_indices i) = x i - x₀ i := by
  fin_cases i <;> simp [evaluation_vector_lattice_point_cardinality_bounds, offset_low_indices]

theorem eval_at_offset_high_plus_one (c i : Fin 3) (x x₀ : Fin 3 → ℤ) :
    evaluation_vector_lattice_point_cardinality_bounds c x x₀ (offset_high_plus_one_indices i) = x i - x₀ i + 1 := by
  fin_cases i <;> simp [evaluation_vector_lattice_point_cardinality_bounds, offset_high_plus_one_indices]

section Tangent
variable {c : Fin 3} {z : Fin 4 → ℚ} {X : Fin 2 ⊕ Fin 10 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ}

theorem offset_indices_agree (h : implicit_point_condition (polynomial_system c) z X v) (s : Fin 2) (i : Fin 3) :
    v s (offset_high_indices i) = v s (variable_type_map c i) ∧ v s (offset_low_indices i) = v s (variable_type_map c i) ∧
      v s (offset_high_plus_one_indices i) = v s (variable_type_map c i) := by
  have e1 := h.2.2.2 s 1; have e2 := h.2.2.2 s 2; have eval_rename_sum_inr_eq_aeval_map := h.2.2.2 s 3
  have bounded_rational_projection_from_linear_map := h.2.2.2 s 4; have bounded_height_and_index_main_implication := h.2.2.2 s 5; have nonzero_weight_existence_main_implication_chains_2 := h.2.2.2 s 6
  have h_weight_2 := h.2.2.2 s 7; have opaque_ten_hypothesis_implication_chain := h.2.2.2 s 8; have bilinear_vanishing_main_implication := h.2.2.2 s 9
  simp [polynomial_system, pderiv_X, Pi.single_apply, mul_sub, Finset.sum_sub_distrib] at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 h_weight_2 opaque_ten_hypothesis_implication_chain bilinear_vanishing_main_implication
  fin_cases i <;> simp [offset_high_indices, offset_low_indices, offset_high_plus_one_indices] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem weighted_sum_at_base_zero (h : implicit_point_condition (polynomial_system c) z X v) (s : Fin 2) :
    ∑ i, X (variable_type_map c i) * v s (variable_type_map c i) = 0 := by
  have := h.2.2.2 s 0
  fin_cases c <;> simp [polynomial_system, variable_type_map, pderiv_X, Pi.single_apply, Fintype.sum_sum_type,
    Fin.sum_univ_succ] at this ⊢ <;> linarith

end Tangent

theorem det_product_y_relation (c : Fin 3) (y : Fin 3 → ℚ) (d : Fin 2 → Fin 3 → ℚ)
    (h_generic : ∀ s t, d s (pair_index_map_lattice_point_cardinality_bounds c t) = if s = t then 1 else 0) (hsum : ∀ s, ∑ i, y i * d s i = 0) (k : Fin 3) :
    cross_product_2x3 d (pair_index_map_lattice_point_cardinality_bounds k 0) (pair_index_map_lattice_point_cardinality_bounds k 1) * y c = y k ∨ cross_product_2x3 d (pair_index_map_lattice_point_cardinality_bounds k 0) (pair_index_map_lattice_point_cardinality_bounds k 1) * y c = -y k := by
  have h0 := hsum 0
  have h1 := hsum 1
  have pair_product_none_none_is_one := h_generic 0 0
  have field_element_is_zero_or_one := h_generic 0 1
  have pair_product_some_none_is_coord := h_generic 1 0
  have h_coeff_eq_3 := h_generic 1 1
  simp only [Fin.sum_univ_three] at h0 h1
  fin_cases c <;> fin_cases k <;> simp [pair_index_map_lattice_point_cardinality_bounds] at pair_product_none_none_is_one field_element_is_zero_or_one pair_product_some_none_is_coord h_coeff_eq_3 ⊢ <;>
    simp only [cross_product_2x3, pair_product_none_none_is_one, field_element_is_zero_or_one, pair_product_some_none_is_coord, h_coeff_eq_3] at h0 h1 ⊢ <;>
    first
    | (left; linear_combination h0) | (left; linear_combination -h0) | (left; linear_combination h1)
    | (left; linear_combination -h1) | (right; linear_combination h0) | (right; linear_combination -h0)
    | (right; linear_combination h1) | (right; linear_combination -h1) | (left; ring)

theorem cross_ratio_formula_evaluation_vector_indices (X : Fin 2 ⊕ Fin 10 → ℚ) (v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ) (p q : Fin 2 ⊕ Fin 10)
    (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) (hp : ∀ s, v s p = d s i) (hq : ∀ s, v s q = d s j) :
    cauchy_determinant X v ![p, q] = cross_product_2x3 d i j / (X p * X q) := by
  simp [cauchy_determinant, Matrix.det_fin_two, hp, hq, cross_product_2x3]
  ring



theorem neg_log_padic_norm_equals_factorization {n : ℤ} (hn : n ≠ 0) (q : Nat.Primes) :
    -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = (n.natAbs.factorization q : ℝ) * Real.log q := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat.of_int, padicValInt, Nat.factorization_def _ q.2]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

theorem sum_neg_log_padic_norm_equals_log_abs {n : ℤ} (hn : n ≠ 0) :
    ∑ᶠ q : Nat.Primes, -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = Real.log |(n : ℝ)| := by
  rw [finsum_congr (neg_log_padic_norm_equals_factorization hn)]
  set F : ℕ → ℝ := fun p => (n.natAbs.factorization p : ℝ) * Real.log p with hF
  have hprimes : ∑ᶠ q : Nat.Primes, F q = ∑ᶠ p : ℕ, F p := by
    rw [show (∑ᶠ q : Nat.Primes, F q) = ∑ᶠ q : {p : ℕ | p.Prime}, F q from rfl, finsum_subtype_eq_finsum_cond]
    refine finsum_congr fun p => ?_
    by_cases hp : p.Prime
    · simp [hp]
    · simp [hp, hF, Nat.factorization_eq_zero_of_not_prime _ hp]
  have nonvanishing_log_representation : Real.log (n.natAbs : ℝ) = ∑ᶠ p : ℕ, F p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum,
      finsum_eq_sum_of_support_subset _ (s := n.natAbs.factorization.support)]
    intro p hp
    simp only [Function.mem_support, ne_eq, hF] at hp
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hp (by simp [h])
  rw [hprimes, ← nonvanishing_log_representation, Nat.cast_natAbs, Int.cast_abs]

theorem log_bound_max_coordinate (x : Fin 3 → ℤ) (c : Fin 3) (m : ℕ) (hm : 0 < m) (hnorm : squared_norm x = m)
    (hmax : ∀ i, |x i| ≤ |x c|) (hc : x c ≠ 0) : Real.log m / 2 - 1 ≤ Real.log |(x c : ℝ)| := by
  have hsq : (m : ℤ) ≤ 3 * x c ^ 2 := by
    have h0 := sq_le_sq.mpr (hmax 0)
    have h1 := sq_le_sq.mpr (hmax 1)
    have h2 := sq_le_sq.mpr (hmax 2)
    simp only [squared_norm, dotProduct, Fin.sum_univ_three] at hnorm
    nlinarith
  have h_sq_le_iter : (m : ℝ) ≤ 3 * |(x c : ℝ)| ^ 2 := by
    rw [sq_abs]
    exact_mod_cast hsq
  have habs : 0 < |(x c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have nonvanishing_log_representation := Real.log_le_log (by exact_mod_cast hm) h_sq_le_iter
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at nonvanishing_log_representation
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  push_cast at nonvanishing_log_representation
  linarith


theorem nonvanishing_minor_log_bound {c : Fin 3} {x x₀ : Fin 3 → ℤ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (h_approx_bound_6 : ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (hcols : ∀ s i, v s (offset_low_indices i) = d s i ∧ v s (offset_high_plus_one_indices i) = d s i) {i j : Fin 3}
    (hD : cross_product_2x3 d i j = 1 ∨ cross_product_2x3 d i j = -1) :
    ∃ I, cauchy_determinant (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v I ≠ 0 ∧
      -(2 * Real.log ρ) ≤ Real.log |((cauchy_determinant (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v I : ℚ) : ℝ)| := by
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ (evaluation_vector_lattice_point_cardinality_bounds c x x₀ p : ℚ) ≠ 0 ∧
      |((evaluation_vector_lattice_point_cardinality_bounds c x x₀ p : ℚ) : ℝ)| ≤ ρ := by
    intro i
    by_cases h : x i - x₀ i = 0
    · refine ⟨offset_high_plus_one_indices i, fun s => (hcols s i).2, ?_, ?_⟩
      · rw [eval_at_offset_high_plus_one, h]; norm_num
      · rw [eval_at_offset_high_plus_one, h]; norm_num; exact hρ
    · refine ⟨offset_low_indices i, fun s => (hcols s i).1, ?_, ?_⟩
      · rw [eval_at_offset_low]; exact_mod_cast h
      · rw [eval_at_offset_low, Rat.cast_intCast]; exact h_approx_bound_6 i
  obtain ⟨p, hp, hp0, prime_lift_2⟩ := entry i
  obtain ⟨p', hp', h_pos_log_nonneg, entry_witness⟩ := entry j
  refine ⟨![p, p'], ?_, ?_⟩
  · rw [cross_ratio_formula_evaluation_vector_indices _ _ p p' d i j hp hp']
    refine div_ne_zero ?_ (mul_ne_zero hp0 h_pos_log_nonneg)
    rcases hD with h | h <;> rw [h] <;> norm_num
  · rw [cross_ratio_formula_evaluation_vector_indices _ _ p p' d i j hp hp', Rat.cast_div, Rat.cast_mul, abs_div, abs_mul]
    have hm : |((cross_product_2x3 d i j : ℚ) : ℝ)| = 1 := by rcases hD with h | h <;> rw [h] <;> norm_num
    have ha : 0 < |((evaluation_vector_lattice_point_cardinality_bounds c x x₀ p : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hp0)
    have hb : 0 < |((evaluation_vector_lattice_point_cardinality_bounds c x x₀ p' : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast h_pos_log_nonneg)
    rw [hm, one_div, Real.log_inv, neg_le_neg_iff]
    calc Real.log (|((evaluation_vector_lattice_point_cardinality_bounds c x x₀ p : ℚ) : ℝ)| * |((evaluation_vector_lattice_point_cardinality_bounds c x x₀ p' : ℚ) : ℝ)|)
        ≤ Real.log (ρ * ρ) := Real.log_le_log (mul_pos ha hb) (mul_le_mul prime_lift_2 entry_witness hb.le (by linarith))
      _ = 2 * Real.log ρ := by rw [Real.log_mul (by positivity) (by positivity)]; ring

theorem p_adic_nonvanishing_minor {c : Fin 3} {x x₀ : Fin 3 → ℤ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (q : Nat.Primes) (hcols : ∀ s i, v s (variable_type_map c i) = d s i ∧ v s (offset_high_indices i) = d s i) {i j k : Fin 3}
    (hk : ¬ (q : ℤ) ∣ x k) (hD : cross_product_2x3 d i j * x c = x k ∨ cross_product_2x3 d i j * x c = -x k) :
    ∃ J, cauchy_determinant (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (evaluation_vector_lattice_point_cardinality_bounds c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (cauchy_determinant (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ padicNorm q (evaluation_vector_lattice_point_cardinality_bounds c x x₀ p : ℚ) = 1 := by
    intro i
    by_cases h : (q : ℤ) ∣ x i
    · refine ⟨offset_high_indices i, fun s => (hcols s i).2, ?_⟩
      rw [eval_at_offset_high, padicNorm.int_eq_one_iff]
      intro h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ((Int.dvd_add_right h).mp h1)
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    · exact ⟨variable_type_map c i, fun s => (hcols s i).1, by rw [eval_at_base_index, padicNorm.int_eq_one_iff]; exact h⟩
  have kernel_nonzero : ∀ r : ℚ, padicNorm q r = 1 → r ≠ 0 := fun r hr h0 => by simp [h0] at hr
  have from_membership : padicNorm q (x k : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hk
  have h_det_formula : padicNorm q (cross_product_2x3 d i j) * padicNorm q (x c : ℚ) = 1 := by
    rw [← padicNorm.mul]
    rcases hD with h | h <;> rw [h]
    · exact from_membership
    · rw [padicNorm.neg]; exact from_membership
  have hm0 : cross_product_2x3 d i j ≠ 0 := fun h0 => by simp [h0] at h_det_formula
  obtain ⟨p, hp, hp1⟩ := entry i
  obtain ⟨p', hp', eval_cone_eq_one⟩ := entry j
  refine ⟨![p, p'], ?_, ?_, ?_⟩
  · rw [cross_ratio_formula_evaluation_vector_indices _ _ p p' d i j hp hp']
    exact div_ne_zero hm0 (mul_ne_zero (kernel_nonzero _ hp1) (kernel_nonzero _ eval_cone_eq_one))
  · intro s
    fin_cases s
    · exact hp1
    · exact eval_cone_eq_one
  · rw [cross_ratio_formula_evaluation_vector_indices _ _ p p' d i j hp hp', padicNorm.div, padicNorm.mul, hp1, eval_cone_eq_one, mul_one, div_one]
    exact h_det_formula

theorem log_padic_norm_product_one (q : Nat.Primes) {a b : ℚ} (hb : b ≠ 0) (h : padicNorm q a * padicNorm q b = 1) :
    Real.log ((padicNorm q a : ℚ) : ℝ) = -Real.log ((padicNorm q b : ℚ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have ha : ((padicNorm q a : ℚ) : ℝ) ≠ 0 := by
    intro h0
    have : padicNorm q a = 0 := by exact_mod_cast h0
    simp [this] at h
  have hb' : ((padicNorm q b : ℚ) : ℝ) ≠ 0 := by
    have : padicNorm q b ≠ 0 := fun h0 => hb (padicNorm.zero_of_padicNorm_eq_zero h0)
    exact_mod_cast this
  rw [eq_neg_iff_add_eq_zero, ← Real.log_mul ha hb', ← Rat.cast_mul, h, Rat.cast_one, Real.log_one]

end evaluation_vector_indices

open evaluation_vector_indices in
theorem main_theorem_lattice_point_cardinality_bounds : evaluation_vector_indices := by
  intro c m x x₀ ρ hm hρ hnorm hcont hmax h_approx_bound_6 v boolean_component_weight
  set d : Fin 2 → Fin 3 → ℚ := fun s i => v s (variable_type_map c i) with hd
  have h_generic : ∀ s t, d s (pair_index_map_lattice_point_cardinality_bounds c t) = if s = t then 1 else 0 := fun s t => by
    simp only [hd, base_index_in_left]
    exact boolean_component_weight.2.2.1 s t
  have hsum : ∀ s, ∑ i, (x i : ℚ) * d s i = 0 := fun s => by
    simpa [hd, eval_at_base_index] using weighted_sum_at_base_zero boolean_component_weight s
  have hc : x c ≠ 0 := by
    intro h0
    have hz : ∀ i, x i = 0 := fun i => abs_nonpos_iff.mp (by simpa [h0] using hmax i)
    simp [squared_norm, dotProduct, hz] at hnorm
    omega
  have hcols : ∀ s i, v s (variable_type_map c i) = d s i ∧ v s (offset_high_indices i) = d s i ∧ v s (offset_low_indices i) = d s i ∧
      v s (offset_high_plus_one_indices i) = d s i := fun s i => by
    obtain ⟨h1, h2, h3⟩ := offset_indices_agree boolean_component_weight s i
    exact ⟨rfl, h1, h2, h3⟩
  have hdc_2 := det_product_y_relation c (fun i => (x i : ℚ)) d h_generic hsum c
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hD1 : cross_product_2x3 d (pair_index_map_lattice_point_cardinality_bounds c 0) (pair_index_map_lattice_point_cardinality_bounds c 1) = 1 ∨ cross_product_2x3 d (pair_index_map_lattice_point_cardinality_bounds c 0) (pair_index_map_lattice_point_cardinality_bounds c 1) = -1 := by
    rcases hdc_2 with h | h
    · exact Or.inl ((mul_eq_right₀ hc').mp h)
    · exact Or.inr (mul_right_cancel₀ hc' (by rw [h]; ring))
  obtain ⟨I, hI0, hI⟩ := nonvanishing_minor_log_bound hρ h_approx_bound_6 (fun s i => ⟨(hcols s i).2.2.1, (hcols s i).2.2.2⟩) hD1
  have hprime : ∀ q : Nat.Primes, ∃ J, cauchy_determinant (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (evaluation_vector_lattice_point_cardinality_bounds c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (cauchy_determinant (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
    intro q
    obtain ⟨k, hk⟩ : ∃ k, ¬ (q : ℤ) ∣ x k := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      have h1 : (q : ℤ) ∣ vector_gcd x := Finset.dvd_gcd fun k _ => cubic_diophantine_bound_for_helper_fn k
      rw [hcont] at h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    have hD := det_product_y_relation c (fun i => (x i : ℚ)) d h_generic hsum k
    exact p_adic_nonvanishing_minor q (fun s i => ⟨(hcols s i).1, (hcols s i).2.1⟩) hk hD
  choose b corollary_Q choice_fn h_final_witness using hprime
  refine ⟨I, b, hI0, corollary_Q, ?_⟩
  have hnot : ∀ q : Nat.Primes, ¬ ∃ s, padicNorm q (evaluation_vector_lattice_point_cardinality_bounds c x x₀ (b q s) : ℚ) ≠ 1 :=
    fun q ⟨s, hs⟩ => hs (choice_fn q s)
  have log_height_bound_2 : ∀ q : Nat.Primes, Real.log ((padicNorm q (cauchy_determinant (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v (b q))
      : ℚ) : ℝ) = -Real.log ((padicNorm q (x c : ℚ) : ℚ) : ℝ) := fun q => log_padic_norm_product_one q hc' (h_final_witness q)
  simp only [height_bound_expression_height_bound_equivalence, hnot, and_false, ite_false, sub_zero, log_height_bound_2]
  rw [sum_neg_log_padic_norm_equals_log_abs hc]
  have := log_bound_max_coordinate x c m hm hnorm hmax hc
  linarith

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
