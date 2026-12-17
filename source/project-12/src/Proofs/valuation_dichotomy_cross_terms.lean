import Proofs.wronskian_seventh_power

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main
open Classical bounded_height_framework.derivation_valuation_complex

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)

def is_special_element_valuation_dichotomy_main (t : F) : Prop := t ≠ 0 ∧ (∀ a b, w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2)) ∧
  ∀ g, ∃ a b, w (g - a ^ 2 - t * b ^ 2) ≤ w 2 * w g

structure q_add_mul_structure : Prop where
  bound : ∀ g, w (q g) ≤ w g ^ 2
  add : ∀ g h, w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
    w 2 * max (w g) (w h) ^ 2
  mul : ∀ g h, w (q (g * h) - g ^ 2 * q h - h ^ 2 * q g - ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤
    w 2 * (w g * w h) ^ 2

def derivative_ratio_valuation_dichotomy_main (g : F) : F := D g / g
def delta_symbol_half (g h : F) : F := symbol D δ g h / 2
def submodule_x (g h : F) : F :=
  delta_symbol_half D δ g h ^ 2 + q g / g ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2 + q h / h ^ 2 * derivative_ratio_valuation_dichotomy_main D g ^ 2 + derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D h
def size (g h : F) : Γ := max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)))
def specific_cross_term : F := submodule_x D δ q (-u 1 / u 3) (-u 2 / u 3)
def normalized_cross_term : F := let b := (u 0 + u 1) / u 3; let U := -u 1 / u 3
  (b ^ 2 * submodule_x D δ q U b + b * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D U)) / (1 + b) ^ 2
def weight_function_sum_of_ratios : F := derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)

structure sub_equiv_inductive : Prop where
  eq : ∑ i, u i = 0
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  coprime_quadruple_derivative_nonzero : ∃ i j, D (u i / u j) ≠ 0

def pp (i j : Fin 4) : Γ := w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) / norm_sup w u ^ 2
def pair_sup : Γ := Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
def cross_pair_norm : Γ := max (pp D w u 0 1) (pp D w u 2 3)
def product_weight : Γ := w ((∏ i, u i) * delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / norm_sup w u ^ 4
def sum_ratio_term : F := (u 0 + u 1) * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / (u 1 * u 3)
def witt_congruence_pair : Prop := cross_pair_norm D w u < pair_sup D w u ∧ w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3)
def case_bound : Γ := if witt_congruence_pair D w u then w ((∏ i, u i) * sum_ratio_term D δ u ^ 7) * norm_sup w u ^ 3
  else if w (u 0) = norm_sup w u then product_weight D w δ u else product_weight D w δ (swap_last_two u)
def key_bound : Γ := max (max ((pair_sup D w u * cross_pair_norm D w u) ^ 7)
    (((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7))
  (max ((min_pair_ratio w u * pair_sup D w u) ^ 6 * case_bound D w δ u ^ 8) (case_bound D w δ u ^ 14))
def exists_small_pair : Prop := ∃ i, cross_pair_norm D w (good_tuple_drop i u) < pair_sup D w u
def total_rank_sum : Γ := if h : exists_small_pair D w u then key_bound D w δ (good_tuple_drop h.choose u)
  else max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14

def solution_form (E : F) : Prop := (witt_congruence_pair D w u ∧ E = normalized_cross_term D δ q u / u 0) ∨ ((∀ i, ¬ witt_congruence_pair D w (good_tuple_drop i u)) ∧
  ((w (u 0) = norm_sup w u ∧ E = specific_cross_term D δ q u / u 0) ∨ (w (u 0) < norm_sup w u ∧ w (u 2) = norm_sup w u ∧ w (u 3) = norm_sup w u ∧
    E = u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2)))
def valuation_lt_r (E : F) : Γ := w ((∏ i, u i) ^ 2 * E ^ 7 / u 0) ^ 7
def main_arithmetic_geometry_results : Prop := ∀ (σ : Equiv.Perm (Fin 4)) E, solution_form D w δ q (u ∘ σ) E → valuation_lt_r w (u ∘ σ) E < total_rank_sum D w δ u
def all_sums_small : Prop := ∀ i j, w (u i + u j) < norm_sup w u

def le_base : Set F := {g | (∃ i, g = u i) ∨ ∃ i j, g = u i + u j}
def test_list : List F := 2 :: List.ofFn u ++
  (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++ List.ofFn (fun j => derivative_ratio_valuation_dichotomy_main D (u i / u j)) ++
    (List.finRange 4).flatMap fun j => List.ofFn fun k => delta_symbol_half D δ (u i / u k) (u j / u k)) ++
  List.ofFn fun i => sum_ratio_term D δ (good_tuple_drop i u)
def closure_set : Set F := bounded_integer_span_derivation_valuation_complex 400 (test_list D δ u)

def normed_field_to_absolute_value_eq_norm (k : Fin 4) : Γ := if h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ solution_form D w δ q (u ∘ c.1) c.2
  then valuation_lt_r w (u ∘ h.choose.1) h.choose.2 else 0
def specific_polynomial_list : List F := [normalized_cross_term D δ q u, specific_cross_term D δ q u,
  u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2,
  u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 7 - u 1 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7]
def permuted_extended_span_set : Set F := bounded_integer_span_derivation_valuation_complex 400 (test_list D δ u ++
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => specific_polynomial_list D δ q (u ∘ σ))
def to_fin_conversion (i : Fin 4) : ℤ := valuation_int_part (w (u i)) - valuation_int_part (norm_sup w u)

end bounded_height_framework.valuation_dichotomy_main
