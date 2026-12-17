import Proofs.valuation_subring_props
import Proofs.valuation_geometric_conditions_2

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions.derivation_valuation_bounds
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main Equiv

macro "mon" : tactic => `(tactic| (apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))

theorem power_2 {a b : Γ} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ zero_le' h n

theorem drop {a b c : Γ} (e : c = a * b) (h : b ≤ 1) : c ≤ a := e ▸ mul_le_of_le_one_right' h

theorem le_of_pow7_le_pow7 {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h

theorem Top_H_cancel {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem low {a t τ Θ μ : Γ} (ha : a ≤ 1) (hτ : τ ≤ 1) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ)
    (h : a * t ^ 7 ≤ max (τ ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7)) {n : ℕ} (hn : n ≤ 7) : a * t ^ n ≤ 1 := by
  rcases le_total t 1 with z | z
  · exact mul_le_one' ha (pow_le_one₀ zero_le' z)
  refine (mul_le_mul' le_rfl (pow_le_pow_right₀ z hn)).trans (h.trans (max_le (div_le_one_of_le₀ ?_ zero_le')
    (pow_le_one₀ zero_le' h1)))
  exact (drop (mul_comm _ _) (pow_le_one₀ zero_le' hτ)).trans ((drop (pow_succ Θ 3) h1).trans (power_2 h2 3))

theorem quartic_mixed_bound {τ Θ μ L y l : Γ} (h0 : Θ ≠ 0) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ) (hl : l ≤ L)
    (h : μ ^ 2 * y ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7) : μ ^ 2 * (τ * l * y ^ 2) ^ 4 ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := by
  have q : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le' h1
  have hy : y ≤ τ * L := le_of_pow7_le_pow7 (Top_H_cancel (pow_ne_zero 2 h0) (((mul_le_mul' le_rfl (power_2 h2 2)).trans_eq
    (mul_comm _ _)).trans (h.trans (drop (by mon) q))))
  calc μ ^ 2 * (τ * l * y ^ 2) ^ 4 = τ ^ 4 * l ^ 4 * (μ ^ 2 * y ^ 7) * y := by mon
    _ ≤ τ ^ 4 * L ^ 4 * (τ ^ 7 * Θ ^ 4 * L ^ 7) * (τ * L) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (power_2 hl 4)) h) hy
    _ ≤ _ := drop (by mon) q

theorem quartic_linear_bound {a τ Θ L k z : Γ} (hk : k ≤ L) (h : a * z ^ 4 ≤ L ^ 4) :
    a * Θ ^ 2 * (τ * L * k * z) ^ 4 ≤ τ ^ 4 * Θ ^ 2 * L ^ 12 :=
  calc a * Θ ^ 2 * (τ * L * k * z) ^ 4 = τ ^ 4 * Θ ^ 2 * L ^ 4 * k ^ 4 * (a * z ^ 4) := by mon
    _ ≤ τ ^ 4 * Θ ^ 2 * L ^ 4 * L ^ 4 * L ^ 4 := mul_le_mul' (mul_le_mul' le_rfl (power_2 hk 4)) h
    _ = _ := by mon

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
  (b : Fin 4 → F) (κ : F)
def one_le_I1 : F := derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)
def test_polynomial (c : F) : F :=
  lam D b ^ 2 * one_le_I1 D b + (lam D b * D (one_le_I1 D b) - one_le_I1 D b * D (lam D b)) + c * lam D b * one_le_I1 D b ^ 2
def wt : F := b 0 / b 1 * ((b 1 / b 3) ^ 2 / (b 2 / b 3) ^ 3)
def scaled_lambda : F := 6 / 7 * lam D b * (one_le_I1 D b + κ) ^ 2
def main_test_function : F := wt b * test_polynomial D b 1 ^ 4
def monomial_product_eval_multilinear_expansion_and_weighted_bounds : F := wt b * (test_polynomial D b 1 - scaled_lambda D b κ) ^ 4
def lam_sq_over_56 : F := lam D b * one_le_I1 D b ^ 2 / 56
def ratio_to_the_seventh : F := b 0 / b 3 * (b 1 / b 3) / (b 2 / b 3) * (one_le_I1 D b + κ) ^ 7
def candidate_list : List F :=
  [κ, lam D b, (one_le_I1 D b + κ) ^ 7, ratio_to_the_seventh D b κ, monomial_product_eval_multilinear_expansion_and_weighted_bounds D b κ, lam_sq_over_56 D b / (test_polynomial D b 1 - scaled_lambda D b κ - lam_sq_over_56 D b)]
def scaled_chain_ratio_function (m : Fin 4) : Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 3, 0, 1], ![3, 2, 0, 1]] m
def permuted_b (m : Fin 4) : Fin 4 → F := fun j => b (scaled_chain_ratio_function m j)
def sign_of_bool (m : Fin 4) : F := ![κ, -κ, -κ, κ] m
def schur_like_determinant (x y z : F) : F := x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
  z * (D x * D (D y) - D y * D (D x))
def element_in_image_of_embedding : Prop := w (b 0) < w (b 3) ∧ w (b 1) < w (b 3)
structure max_weight_structure (N : Γ) : Prop where
  le : ∀ i, w (b i) ≤ N
  t0 : w (b 0) = N ↔ w (b 1) = N
  t2 : w (b 2) = N ↔ w (b 3) = N
  ex : w (b 1) = N ∨ w (b 3) = N

theorem index_perm_surjective : ∀ m i, ∃ j, scaled_chain_ratio_function m j = i := by decide

theorem weight_bound_sum_pow (a x y : F) (n : ℕ) : w (a * (x + y) ^ n) ≤ max (w (a * x ^ n)) (w (a * y ^ n)) := by
  simp only [map_mul, map_pow]
  exact (le_max_iff.1 (w.map_add x y)).elim (fun h => le_max_of_le_left (mul_le_mul' le_rfl (power_2 h n)))
    fun h => le_max_of_le_right (mul_le_mul' le_rfl (power_2 h n))

variable {D w b κ}
theorem quotient_rule_derivation_valuation_bounds_3 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  rw [derivative_ratio_valuation_dichotomy_main, derivative_ratio_valuation_dichotomy_main, derivative_ratio_valuation_dichotomy_main, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem second_derivative {x : F} (hx : x ≠ 0) : D (derivative_ratio_valuation_dichotomy_main D x) = D (D x) / x - derivative_ratio_valuation_dichotomy_main D x ^ 2 := by
  rw [derivative_ratio_valuation_dichotomy_main, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem map_scalar_mult (hb : ∀ i, b i ≠ 0) (h : ∃ i j, D (b i / b j) ≠ 0) :
    D (b 2 / b 0) ≠ 0 ∨ D (b 3 / b 0) ≠ 0 ∨ D (b 3 / b 1) ≠ 0 := by
  by_contra z
  simp only [not_or, not_not] at z
  have e : ∀ i j, D (b i / b j) = 0 ↔ derivative_ratio_valuation_dichotomy_main D (b i) = derivative_ratio_valuation_dichotomy_main D (b j) := fun i j => by
    rw [← sub_eq_zero (a := derivative_ratio_valuation_dichotomy_main D (b i)), ← quotient_rule_derivation_valuation_bounds_3 (hb i) (hb j), derivative_ratio_valuation_dichotomy_main, div_eq_zero_iff,
      or_iff_left (div_ne_zero (hb i) (hb j))]
  obtain ⟨i, j, h⟩ := h
  rw [e, e, e] at z
  have a : ∀ i, derivative_ratio_valuation_dichotomy_main D (b i) = derivative_ratio_valuation_dichotomy_main D (b 0) := fun i => by
    fin_cases i
    exacts [rfl, z.2.2.symm.trans z.2.1, z.1, z.2.1]
  exact h ((e i j).2 ((a i).trans (a j).symm))

theorem weight_lam_identity (hb : ∀ i, b i ≠ 0) (relative_measure_of_cell_submodule : lam D b ≠ 0) : def_weighted_product_term D w b * w (lam D b) ^ 12 =
    w (wt b * test_polynomial D b (if w (b 0) < w (b 1) then 1 / 7 else 1) ^ 4) := by
  have e : ∀ c, elliptic_curve_x_map D b c = test_polynomial D b c / lam D b ^ 3 := fun c => by
    rw [elliptic_curve_x_map, ratio_over_lam, D.leibniz_div, test_polynomial, one_le_I1]; simp only [smul_eq_mul]; field_simp
  have := hb 1
  have := hb 2
  have := hb 3
  rw [def_weighted_product_term, e, ← map_pow, ← map_mul, wt]
  congr 1; field_simp

theorem schur_formula (hb : ∀ i, b i ≠ 0) : main_test_function D b = schur_like_determinant D (b 0) (b 1) (b 3) ^ 4 / (b 0 * b 1 * (b 2 * b 3)) ^ 3 := by
  have := hb 0
  have := hb 1
  have := hb 2
  have := hb 3
  have e : schur_like_determinant D (b 0) (b 1) (b 3) = -(b 0 * b 1 * b 3 * test_polynomial D b 1) := by
    rw [test_polynomial, lam, one_le_I1, quotient_rule_derivation_valuation_bounds_3 (hb 0) (hb 1), quotient_rule_derivation_valuation_bounds_3 (hb 1) (hb 3), map_sub, map_sub, second_derivative (hb 0), second_derivative (hb 1), second_derivative (hb 3), schur_like_determinant]
    simp only [derivative_ratio_valuation_dichotomy_main]; field_simp; ring
  rw [e, main_test_function, wt]; field_simp

theorem derivation_condition_preserved_under (s : valuation_dichotomy_main.sub_equiv_inductive D b) (m : Fin 4) : (∀ i, permuted_b b m i ≠ 0) ∧ permuted_b b m 0 + permuted_b b m 1 + permuted_b b m 2 + permuted_b b m 3 = 0 ∧
    main_test_function D (permuted_b b m) = main_test_function D b := by
  have e := s.eq
  rw [Fin.sum_univ_four] at e
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination e
  have n : ∀ i, permuted_b b m i ≠ 0 := fun _ => s.ne _
  refine ⟨n, ?_, ?_⟩
  · fin_cases m
    exacts [e, (by ring : b 1 + b 0 + b 2 + b 3 = _).trans e, (by ring : b 2 + b 3 + b 0 + b 1 = _).trans e,
      (by ring : b 3 + b 2 + b 0 + b 1 = _).trans e]
  rw [schur_formula n, schur_formula s.ne]
  have a1 : schur_like_determinant D (b 1) (b 0) (b 3) = -schur_like_determinant D (b 0) (b 1) (b 3) := by simp only [schur_like_determinant]; ring
  have a2 : schur_like_determinant D (b 2) (b 3) (b 1) = schur_like_determinant D (b 0) (b 1) (b 3) := by simp only [schur_like_determinant, e2, map_neg, map_add]; ring
  have a3 : schur_like_determinant D (b 3) (b 2) (b 1) = -schur_like_determinant D (b 0) (b 1) (b 3) := by simp only [schur_like_determinant, e2, map_neg, map_add]; ring
  fin_cases m
  · rfl
  · show schur_like_determinant D (b 1) (b 0) (b 3) ^ 4 / (b 1 * b 0 * (b 2 * b 3)) ^ 3 = _
    rw [a1]; ring
  · show schur_like_determinant D (b 2) (b 3) (b 1) ^ 4 / (b 2 * b 3 * (b 0 * b 1)) ^ 3 = _
    rw [a2]; ring
  · show schur_like_determinant D (b 3) (b 2) (b 1) ^ 4 / (b 3 * b 2 * (b 0 * b 1)) ^ 3 = _
    rw [a3]; ring

theorem weight_strict_inequality_implication {x y : F} {N : Γ} (hy : w y ≤ N) (h : w (x + y) < N) (e : w x = N) : w y = N :=
  hy.eq_of_not_lt fun z => h.ne (by rw [Valuation.map_add_eq_of_lt_left _ (e ▸ z), e])

theorem weight_bound_implies_property (s : valuation_dichotomy_main.sub_equiv_inductive D b) (h : w (b 0 + b 1) < norm_sup w b) : max_weight_structure w b (norm_sup w b) := by
  have le : ∀ i, w (b i) ≤ norm_sup w b := fun i => Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h' : w (b 2 + b 3) < norm_sup w b := by
    have e := s.eq
    rw [Fin.sum_univ_four] at e
    rwa [show b 2 + b 3 = -(b 0 + b 1) by linear_combination e, w.map_neg]
  refine ⟨le, ⟨weight_strict_inequality_implication (le 1) h, weight_strict_inequality_implication (le 0) (add_comm (b 0) _ ▸ h)⟩, ⟨weight_strict_inequality_implication (le 3) h', weight_strict_inequality_implication (le 2) (add_comm (b 2) _ ▸ h')⟩, ?_⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
  fin_cases i
  exacts [.inl (weight_strict_inequality_implication (le 1) h e.symm), .inl e.symm, .inr (weight_strict_inequality_implication (le 3) h' e.symm), .inr e.symm]

variable {N : Γ} (h : max_weight_structure w b N)
include h
theorem max_weight_structure.permuted_b (m : Fin 4) : max_weight_structure w (permuted_b b m) N := by
  fin_cases m
  exacts [⟨fun _ => h.le _, h.t0, h.t2, h.ex⟩, ⟨fun _ => h.le _, h.t0.symm, h.t2, h.ex.imp_left h.t0.2⟩,
    ⟨fun _ => h.le _, h.t2, h.t0, h.ex.symm⟩, ⟨fun _ => h.le _, h.t2.symm, h.t0, h.ex.symm.imp_left h.t2.2⟩]

theorem max_weight_structure.weight_level_equals_N : norm_sup w b = N := le_antisymm (Finset.sup_le fun i _ => h.le i) (h.ex.elim
  (fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
  fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem max_weight_structure.small (z : w (b 0) < N) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N :=
  have a := fun e => z.ne (h.t0.2 e)
  ⟨(h.le 1).lt_of_ne a, h.t2.2 (h.ex.resolve_left a), h.ex.resolve_left a⟩

theorem max_weight_structure.strict_order_case_weight_pattern (z : w (b 0) < w (b 1)) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N := h.small (z.trans_le (h.le 1))

theorem max_weight_structure.all (z : ¬ element_in_image_of_embedding w b) (e : w (b 3) = N) (i : Fin 4) : w (b i) = N := by
  have a : w (b 0) = N := (h.le 0).eq_of_not_lt fun y => z ⟨e ▸ y, e ▸ (h.small y).1⟩
  fin_cases i
  exacts [a, h.t0.1 a, h.t2.2 e, e]

theorem max_weight_structure.floor_div_unique {m m' : Fin 4} (s : w (derivation_valuation_bounds.permuted_b b m 0) < w (derivation_valuation_bounds.permuted_b b m 1)) (s' : w (derivation_valuation_bounds.permuted_b b m' 0) < w (derivation_valuation_bounds.permuted_b b m' 1)) :
    m = m' := by
  have a := (h.permuted_b m).strict_order_case_weight_pattern s
  have a' := (h.permuted_b m').strict_order_case_weight_pattern s'
  fin_cases m <;> fin_cases m' <;>
    first | rfl | exact (lt_asymm s s').elim | exact absurd a'.2.1 a.1.ne | exact absurd a'.2.2 a.1.ne

theorem max_weight_structure.sorted_index_map {m : Fin 4} (s : w (derivation_valuation_bounds.permuted_b b m 0) < w (derivation_valuation_bounds.permuted_b b m 1)) :
    derivation_valuation_bounds.permuted_b b m = if w (b 2) = w (b 3) then sorted_index_map w b else swap_last_two (sorted_index_map w b) := by
  have a := (h.permuted_b m).strict_order_case_weight_pattern s
  have e := a.2.1.trans a.2.2.symm
  unfold valuation_dichotomy_main.sorted_index_map
  fin_cases m
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_neg (show ¬ w (b 1) < w (b 0) from s.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_pos (show w (b 1) < w (b 0) from s),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from s.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne'), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_pos (show w (b 3) < w (b 2) from s)]
    funext i; fin_cases i <;> rfl

omit h in
theorem no_strict_order_implies_identity_and_equal_weights (z : ¬ ∃ m, w (permuted_b b m 0) < w (permuted_b b m 1)) : sorted_index_map w b = b ∧ w (b 0) = w (b 1) ∧ w (b 2) = w (b 3) := by
  have a : ∀ m, w (permuted_b b m 1) ≤ w (permuted_b b m 0) := fun m => not_lt.1 fun y => z ⟨m, y⟩
  refine ⟨?_, le_antisymm (a 1) (a 0), le_antisymm (a 3) (a 2)⟩
  unfold sorted_index_map
  rw [if_neg (show ¬ w (b 1) < w (b 0) from (a 1).not_gt), if_neg (show ¬ w (b 3) < w (b 2) from (a 3).not_gt)]
  rfl

theorem max_weight_structure.ratio_reduction {c : Fin 4 → F} (hc : c ∈ [valuation_dichotomy_main.sorted_index_map w b, swap_last_two (valuation_dichotomy_main.sorted_index_map w b)]) (n : w (c 0) ≠ w (c 1)) :
    ∃ m, w (derivation_valuation_bounds.permuted_b b m 0) < w (derivation_valuation_bounds.permuted_b b m 1) ∧ c = derivation_valuation_bounds.permuted_b b m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases z : ∃ m, w (derivation_valuation_bounds.permuted_b b m 0) < w (derivation_valuation_bounds.permuted_b b m 1)
  · obtain ⟨m, s⟩ := z
    have a := (h.permuted_b m).strict_order_case_weight_pattern s
    have e := a.2.1.trans a.2.2.symm
    have r := h.sorted_index_map s
    refine ⟨m, s, ?_⟩
    split_ifs at r <;> rw [r] at e ⊢ <;> rcases hc with rfl | rfl
    exacts [rfl, absurd e n, absurd e n, rfl]
  · obtain ⟨a, a1, a2⟩ := no_strict_order_implies_identity_and_equal_weights z
    rw [a] at hc
    rcases hc with rfl | rfl
    exacts [absurd a1 n, absurd a2 n]
end

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
  {δ : F → F} {u b : Fin 4 → F} {κ : F} {L Θ : Γ}

theorem weight_two_lt_one_implies_seven_and_six_seven (h : w 2 < 1) : w 7 = 1 ∧ w (6 / 7) = w 2 := by
  have a : w 3 = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have c : w 6 = w 2 := by rw [show (6 : F) = 2 * 3 by norm_num, map_mul, a, mul_one]
  have e : w 7 = 1 := by
    rw [show (7 : F) = 1 + 6 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one, c]), map_one]
  exact ⟨e, by rw [map_div₀, e, c, div_one]⟩

omit [CharZero F] in
theorem equal_weight_implies_quotient_weight_one {x y : F} (hy : y ≠ 0) (e : w x = w y) : w (x / y) = 1 := by
  rw [map_div₀, e, div_self ((Valuation.ne_zero_iff w).2 hy)]

omit [CharZero F] in
theorem valuation_conditions_imply_le_one {x y : F} (e : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]; exact div_le_one_of_le₀ e zero_le'

omit [CharZero F] in
theorem transform_membership_and_weight_properties (s : valuation_dichotomy_main.sub_equiv_inductive D u) (h : One D w δ u L Θ) {m : Fin 4} (z : w (permuted_b u m 0) < w (permuted_b u m 1)) :
    permuted_b u m ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)] ∧ def_case_split_term D w u = def_weighted_product_term D w (permuted_b u m) ∧ w (lam D (permuted_b u m)) = L ∧
      single_map_equivalence_data D w δ (permuted_b u m) Θ := by
  have r := (weight_bound_implies_property s h.2.1).sorted_index_map z
  have n : ∀ i, sorted_index_map w u i ≠ 0 := fun _ => s.ne _
  unfold def_case_split_term
  split_ifs at r ⊢ <;> rw [r]
  · exact ⟨by simp, rfl, h.1, h.2.2.1⟩
  · refine ⟨by simp, rfl, ?_, h.2.2.2⟩
    rw [← h.1, ← w.map_neg, lam, lam, quotient_rule_derivation_valuation_bounds_3 (n 1) (n 3)]
    show w (-derivative_ratio_valuation_dichotomy_main D (sorted_index_map w u 3 / sorted_index_map w u 1)) = _
    rw [quotient_rule_derivation_valuation_bounds_3 (n 3) (n 1), neg_sub]

theorem w_antitone (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) (e0 : w (b 0) = w (b 1)) (e2 : w (b 2) = w (b 3)) (h0 : Θ ≠ 0)
    (h1 : Θ ≤ 1) (hμ : Θ ≤ w (b 1 / b 3)) (hl : w (lam D b) ≤ L) (h : w (ratio_to_the_seventh D b κ) ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7) :
    w (wt b * scaled_lambda D b κ ^ 4) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12 := by
  have e : w (b 0 / b 3) = w (b 1 / b 3) := by rw [map_div₀, map_div₀, e0]
  rw [ratio_to_the_seventh, map_mul, map_div₀ w (_ * _), map_mul, map_pow, equal_weight_implies_quotient_weight_one (hb 3) e2, div_one, e, ← sq] at h
  rw [wt, scaled_lambda, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_pow,
    equal_weight_implies_quotient_weight_one (hb 3) e2, equal_weight_implies_quotient_weight_one (hb 1) e0, (weight_two_lt_one_implies_seven_and_six_seven h2).2, one_pow, div_one, one_mul]
  exact quartic_mixed_bound h0 h1 hμ hl h

omit [CharZero F] in
theorem weight_bound_ratio_le_discriminant (hb : ∀ i, b i ≠ 0) (e : b 0 + b 1 + b 2 + b 3 = 0) (h2 : w 2 < 1) {N : Γ} (z : max_weight_structure w b N)
    (height_zero_one_bound : w (b 0) ≤ w (b 1)) (ratio_bilinear_derivation_difference : w (b 3) = N) (relative_measure_of_cell_submodule : lam D b ≠ 0) (h1 : Θ ≤ 1) (h : single_map_equivalence_data D w δ b Θ) :
    w (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3)) ≤ w (lam D b) := by
  obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation, -⟩ := h (ratio_bilinear_derivation_difference.trans z.weight_level_equals_N.symm)
  have n0 := hb 0
  have n1 := hb 1
  have degree_triple := hb 3
  have standard_derivative_on_ratfunc : D (b 1 / b 3) = b 1 / b 3 * lam D b := by rw [lam, derivative_ratio_valuation_dichotomy_main]; field_simp
  have dA : D (b 0 / b 1) = b 0 / b 1 * lam D b * ratio_over_lam D b := by rw [ratio_over_lam, derivative_ratio_valuation_dichotomy_main]; field_simp
  have d2 : D (b 2 / b 3) = -(lam D b * (b 1 / b 3 * (1 + b 0 / b 1 + b 0 / b 1 * ratio_over_lam D b))) := by
    rw [show b 2 / b 3 = -(1 + b 1 / b 3 * (1 + b 0 / b 1)) by field_simp; linear_combination e, map_neg, map_add,
      D.map_one_eq_zero, D.leibniz, map_add, D.map_one_eq_zero, dA, standard_derivative_on_ratfunc, smul_eq_mul, smul_eq_mul]
    ring
  rw [map_mul, map_pow] at matrix_divisibility_implies_subspace_preservation
  have a := low (valuation_conditions_imply_le_one height_zero_one_bound) h2.le h1 c1 matrix_divisibility_implies_subspace_preservation (n := 1) (by norm_num)
  rw [pow_one, ← map_mul] at a
  rw [derivative_ratio_valuation_dichotomy_main, map_div₀, equal_weight_implies_quotient_weight_one degree_triple ((z.t2.2 ratio_bilinear_derivation_difference).trans ratio_bilinear_derivation_difference.symm), div_one, d2, w.map_neg, map_mul, map_mul]
  exact drop rfl (mul_le_one' (valuation_conditions_imply_le_one (ratio_bilinear_derivation_difference ▸ z.le 1)) (w.map_add_le (w.map_add_le w.map_one.le (valuation_conditions_imply_le_one height_zero_one_bound)) a))

theorem main_weight_bound_conclusion (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) {N : Γ} (z : max_weight_structure w b N) (s : w (b 0) < w (b 1)) (h_zero_smul : L ≠ 0)
    (hl : w (lam D b) = L) (h1 : Θ ≤ 1) (h : single_map_equivalence_data D w δ b Θ) (hk : w κ ≤ L)
    (hp : w (monomial_product_eval_multilinear_expansion_and_weighted_bounds D b κ) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12) : def_weighted_product_term D w b ≤ w 2 ^ 4 * Θ ^ 2 := by
  obtain ⟨-, e2, ratio_bilinear_derivation_difference⟩ := z.strict_order_case_weight_pattern s
  obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation, -, shifted_cl_index⟩ := h (ratio_bilinear_derivation_difference.trans z.weight_level_equals_N.symm)
  rw [if_neg (Valuation.map_add_eq_of_lt_right _ s).not_lt] at shifted_cl_index
  have relative_measure_of_cell_submodule : lam D b ≠ 0 := fun e => h_zero_smul (by rw [← hl, e, map_zero])
  refine Top_H_cancel (pow_ne_zero 12 h_zero_smul) ?_
  have e := weight_lam_identity (w := w) hb relative_measure_of_cell_submodule
  rw [hl, if_pos s, show test_polynomial D b (1 / 7) = test_polynomial D b 1 - scaled_lambda D b κ + 6 / 7 * lam D b * κ * (2 * one_le_I1 D b + κ) by
    simp only [test_polynomial, scaled_lambda]; ring] at e
  rw [map_mul, map_pow] at matrix_divisibility_implies_subspace_preservation
  refine e.trans_le ((weight_bound_sum_pow w _ _ _ 4).trans (max_le (hp.trans (mul_le_mul' (mul_le_mul'
    (pow_le_pow_of_le_one zero_le' h2.le (by norm_num)) le_rfl) le_rfl)) ?_))
  rw [wt, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_mul,
    equal_weight_implies_quotient_weight_one (hb 3) (e2.trans ratio_bilinear_derivation_difference.symm), (weight_two_lt_one_implies_seven_and_six_seven h2).2, one_pow, div_one, shifted_cl_index, hl]
  refine quartic_linear_bound hk ?_
  rw [← map_pow, ← map_mul]
  refine (weight_bound_sum_pow w _ _ _ 4).trans (max_le ?_ ?_)
  · rw [show b 0 / b 1 * (2 * one_le_I1 D b) ^ 4 = lam D b ^ 4 * (2 ^ 4 * (b 0 / b 1 * ratio_over_lam D b ^ 4)) by
      rw [ratio_over_lam, one_le_I1]; field_simp, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hl]
    exact drop rfl (mul_le_one' (pow_le_one₀ zero_le' h2.le) (low (valuation_conditions_imply_le_one s.le) h2.le h1 c1 matrix_divisibility_implies_subspace_preservation (by norm_num)))
  · rw [map_mul, map_pow]
    exact (drop (mul_comm _ _) (valuation_conditions_imply_le_one s.le)).trans (power_2 hk 4)

end bounded_height_framework.valuation_geometric_conditions.derivation_valuation_bounds
