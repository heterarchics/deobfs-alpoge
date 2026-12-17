import Proofs.wronskian_seventh_power
import Proofs.valuation_derivation_framework

noncomputable section
namespace bounded_height_framework.valuation_family_main_theorem
open Classical bounded_height_framework.derivation_valuation_complex

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure sub_equiv_inductive (a : Fin 4 → F) : Prop where
  eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8
  ne : ∀ i, a i ≠ 0
  off : a 0 ^ 8 ≠ a 1 ^ 8 ∧ a 0 ^ 8 ≠ a 2 ^ 8 ∧ a 0 ^ 8 + a 3 ^ 8 ≠ 0
  coprime_quadruple_derivative_nonzero : ∀ i j, i ≠ j → pairwise_wronskian D a i j ≠ 0

def flat_case_split (ζ : F) (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 0, a 2, a 1, a 3], ![a 0, ζ * a 3, a 2, ζ * a 1]] i
def conditional_swap (s : Bool) (a : Fin 4 → F) : Fin 4 → F := if s then swap_last_two a else a
def four_permutations (k : Fin 4) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 1, a 0, a 3, a 2], swap_last_two a, ![a 3, a 2, a 1, a 0]] k
def diff_eighth_powers (a : Fin 4 → F) : F := a 0 ^ 8 - a 1 ^ 8
def lam (a : Fin 4 → F) : F := pairwise_wronskian D a 3 1 / (a 1 * a 3)
def def_valuation_family_main_theorem_2 (a : Fin 4 → F) : F := lam D a ^ 2 * diff_eighth_powers a / (2 * a 1 ^ 4 * a 3 ^ 4)

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
def scaled_cross_difference (k : Fin 4) : F := 4 * three_by_three_determinant_minor D a (δ ∘ a) k
def def_valuation_family_main_theorem_3 : F := diff_eighth_powers a * lam D a * symbol D δ (diff_eighth_powers a / a 3 ^ 8) (a 1 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)
def def_valuation_family_main_theorem_4 : F := (scaled_cross_difference D δ a 0 ^ 2 + a 1 * a 2 * pairwise_wronskian D a 1 3 * pairwise_wronskian D a 2 3) / a 0 ^ 7
def def_valuation_family_main_theorem_5 : F := (a 0 ^ 7 * scaled_cross_difference D δ a 2 ^ 2 +
  pairwise_wronskian D a 1 3 * (a 2 ^ 8 * a 3 * pairwise_wronskian D a 0 1 + diff_eighth_powers a * a 0 * pairwise_wronskian D a 1 3)) / a 2 ^ 14

def term_qmmesj : Γ := max (w (a 0)) (w (a 1)) / norm_sup w a
def term_ajacic : Γ := w (diff_eighth_powers a) / norm_sup w a ^ 8
def def_valuation_family_main_theorem_6 : Γ := w (pairwise_wronskian D a 0 1) / norm_sup w a ^ 2
def extended_model (k : Fin 4) : Γ := w (scaled_cross_difference D δ a k) / norm_sup w a ^ 3
def def_valuation_family_main_theorem_8 : Γ := Finset.univ.sup (extended_model D w δ a)
def def_valuation_family_main_theorem_9 : Prop := if term_qmmesj w a < 1 then def_valuation_family_main_theorem_6 D w a < term_qmmesj w a * pair_sup D w a ∧ extended_model D w δ a 2 < term_qmmesj w a * pair_sup D w a
  else term_qmmesj w (swap_last_two a) = 1 ∧ term_ajacic w a < 1 ∧ cross_pair_norm D w a < pair_sup D w a ∧ def_valuation_family_main_theorem_8 D w δ a < pair_sup D w a
def term_hjnnub : Γ := pair_sup D w a ^ 4 * term_ajacic w a ^ 2 / (term_qmmesj w a ^ 4 * max (term_ajacic w a) (w 4 * term_qmmesj w a ^ 8))
def def_valuation_family_main_theorem_10 : Γ := max (max ((cross_pair_norm D w a * pair_sup D w a) ^ 2) (term_hjnnub D w a))
  (if term_ajacic w a < term_qmmesj w a ^ 8 then w (def_valuation_family_main_theorem_3 D δ a) ^ 2 else 0)
def Le_one_valuation_le_one : Γ := norm_sup w a * if w (a 0) = norm_sup w a then w (def_valuation_family_main_theorem_4 D δ a)
  else if w (a 2) = norm_sup w a then w (def_valuation_family_main_theorem_5 D δ a) else w (def_valuation_family_main_theorem_5 D δ ![a 0, a 2, a 1, a 3])
def sup_of_transformed_values : Γ := Finset.univ.sup fun k => Le_one_valuation_le_one D w δ (four_permutations k a)
def conditional_bound_or_sup : Γ := if def_valuation_family_main_theorem_10 D w δ a ≤ (w 2 * (term_qmmesj w a * pair_sup D w a) ^ 2) ^ 2 then cross_pair_norm D w a * pair_sup D w a
  else sup_of_transformed_values D w δ a
def transition_coefficient_ratio : Γ := pair_sup D w a / min_pair_ratio w a
def witt_congruence_pair : Prop := term_ajacic w a < w 4 * min_pair_ratio w a ^ 8
def exists_transformed_bound (X : Γ) : Prop := ∃ s, def_valuation_family_main_theorem_9 D w δ (conditional_swap s a) ∧ def_valuation_family_main_theorem_10 D w δ (conditional_swap s a) = X ^ 2 ∧
  conditional_bound_or_sup D w δ (conditional_swap s a) ≤ w 2 * X
def normalization_structure (X : Γ) : Prop := exists_transformed_bound D w δ a X ∧ (term_ajacic w a = min_pair_ratio w a ^ 8 ∨ w (def_valuation_family_main_theorem_3 D δ a) = X)

variable (ζ : F)
def permuted_b (q : Fin 3 × Bool) : Fin 4 → F := conditional_swap q.2 (flat_case_split ζ q.1 a)
def case_split_max_value : Γ := if h : ∃ q, def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q) then def_valuation_family_main_theorem_10 D w δ (permuted_b a ζ h.choose)
  else if h : ∃ q, term_qmmesj w (permuted_b a ζ q) < 1 then
    max (def_valuation_family_main_theorem_6 D w (permuted_b a ζ h.choose) * pair_sup D w a) (extended_model D w δ (permuted_b a ζ h.choose) 2 ^ 2) ^ 2
  else max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) ^ 4
def case_split_companion_value : Γ := if h : ∃ q, def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q) then conditional_bound_or_sup D w δ (permuted_b a ζ h.choose)
  else if h : ∃ q, term_qmmesj w (permuted_b a ζ q) < 1 then sup_of_transformed_values D w δ (permuted_b a ζ h.choose) else sup_of_transformed_values D w δ a
def main_conjunction_structure (X : Γ) : Prop := (¬ ∃ q, def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q)) ∧ case_split_max_value D w δ a ζ = X ^ 2 ∧ case_split_companion_value D w δ a ζ ≤ w 2 * X

def le_base : Set F := {g | ∃ i j, g = a i ∨ g = a i ^ 8 + a j ^ 8 ∨ g = a i ^ 8 - a j ^ 8 ∨ g = pairwise_wronskian D a i j}
def test_list : List F := 2 :: List.ofFn a ++ (List.finRange 4).flatMap (fun i => List.ofFn (pairwise_wronskian D a i)) ++
  (List.finRange 3).flatMap fun i => (List.finRange 4).flatMap fun k =>
    let b := four_permutations k (flat_case_split ζ i a)
    [diff_eighth_powers b, def_valuation_family_main_theorem_3 D δ b, def_valuation_family_main_theorem_4 D δ b, def_valuation_family_main_theorem_5 D δ b, def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3]] ++ List.ofFn (scaled_cross_difference D δ b)
def closure_set : Set F := bounded_integer_span_derivation_valuation_complex 200 (test_list D δ a ζ)

end bounded_height_framework.valuation_family_main_theorem
