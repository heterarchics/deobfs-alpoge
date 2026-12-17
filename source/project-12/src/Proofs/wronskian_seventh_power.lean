import Proofs.derivation_valuation_complex

noncomputable section
namespace bounded_height_framework.derivation_valuation_complex
open Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure sub_equiv_inductive (a : Fin 4 → F) : Prop where
  eq : ∑ i, a i ^ 7 = 0
  ne : ∀ i, a i ≠ 0
  off : ∀ i j, i ≠ j → a i ^ 7 + a j ^ 7 ≠ 0
  coprime_quadruple_derivative_nonzero : ∃ i j, a i * D (a j) - a j * D (a i) ≠ 0

def pairwise_wronskian (a : Fin 4 → F) (i j : Fin 4) : F := a i * D (a j) - a j * D (a i)
def three_by_three_determinant_minor (a b : Fin 4 → F) (k : Fin 4) : F :=
  (Matrix.of fun (i j : Fin 3) => ![a (k.succAbove i), D (a (k.succAbove i)), b (k.succAbove i)] j).det
def symbol (δ : F → F) (g h : F) : F := (δ g * D h - δ h * D g) / (g * h)
def indicator_one_else_zero_pair (a : Fin 4 → F) : F := a 2 ^ 7 + a 3 ^ 7
def scaled_symbol_expression (δ : F → F) (a : Fin 4 → F) : F :=
  indicator_one_else_zero_pair a * symbol D δ (indicator_one_else_zero_pair a / a 3 ^ 7) (a 1 / a 3) / (7 * a 1 ^ 5 * a 3 ^ 5)
def wronskian_product_ratio (a : Fin 4 → F) : F := pairwise_wronskian D a 2 3 ^ 5 * (pairwise_wronskian D a 1 2 ^ 7 + pairwise_wronskian D a 1 3 ^ 7) / a 1 ^ 24
def good_tuple_drop (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F := a ∘ Equiv.swap 1 i.succ
def swap_last_two (a : Fin 4 → F) : Fin 4 → F := ![a 2, a 3, a 0, a 1]

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)

def norm_sup : Γ := Finset.univ.sup fun i => w (a i)
def pair_sup : Γ := (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) / norm_sup w a ^ 2
def cross_pair_norm : Γ := max (w (pairwise_wronskian D a 0 1)) (w (pairwise_wronskian D a 2 3)) / norm_sup w a ^ 2
def min_pair_ratio : Γ := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / norm_sup w a
def delta_norm_cubed : Γ := (Finset.univ.sup fun k => w (three_by_three_determinant_minor D a (δ ∘ a) k)) / norm_sup w a ^ 3
def case_bound : Γ :=
  if w (a 0 + a 1) < w (a 1) ∧ w (a 2 + a 3) < w (a 3) then w (scaled_symbol_expression D δ a) * norm_sup w a ^ 3
  else w (three_by_three_determinant_minor D a (δ ∘ a) (if max (w (a 0)) (w (a 1)) < norm_sup w a then 2 else 0)) / norm_sup w a ^ 3
def key_bound : Γ := max (max ((pair_sup D w a * cross_pair_norm D w a) ^ 12)
    ((w (indicator_one_else_zero_pair a) / norm_sup w a ^ 7 * pair_sup D w a ^ 2) ^ 12 / min_pair_ratio w a ^ 59))
  (max (min_pair_ratio w a ^ 11 * pair_sup D w a ^ 10 * case_bound D w δ a ^ 14) (min_pair_ratio w a * case_bound D w δ a ^ 24))
def total_rank_sum : Γ :=
  if h : ∃ i, cross_pair_norm D w (good_tuple_drop i a) < pair_sup D w a then key_bound D w δ (good_tuple_drop h.choose a)
  else max (pair_sup D w a) (delta_norm_cubed D w δ a) ^ 24
def rho_p_equals_T : Γ := ((∏ i, cross_pair_norm D w (good_tuple_drop i a)) / pair_sup D w a) ^ 12

def le_base : Set F := {g | (∃ i, g = a i) ∨ ∃ i j, g = a i + a j ∨ g = a i ^ 7 + a j ^ 7 ∨ g = pairwise_wronskian D a i j}
def test_list : List F := List.ofFn a ++ List.ofFn (three_by_three_determinant_minor D a (δ ∘ a)) ++
  (List.finRange 4).flatMap (fun i => List.ofFn (pairwise_wronskian D a i) ++ List.ofFn fun j => a i + a j) ++
  (List.finRange 3).flatMap fun i =>
    [indicator_one_else_zero_pair (good_tuple_drop i a), scaled_symbol_expression D δ (good_tuple_drop i a), wronskian_product_ratio D (good_tuple_drop i a), wronskian_product_ratio D (swap_last_two (good_tuple_drop i a))]
def closure_set : Set F := bounded_integer_span_derivation_valuation_complex 400 (test_list D δ a)

def coefficient_matrix_derivation_valuation_complex {R : Type} [CommRing R] (U V W : R) : Fin 6 → Fin 4 → R :=
  ![![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + U*W, 0, 0],
    ![6*U*W + 6*V*W + 5*W^2, 0, 2*U^2 + U*V + U*W, 0],
    ![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + 6*V*W + 5*W^2, U*V + 2*V^2 + V*W, 0],
    ![5*U^2 + 6*U*V + 2*U*W + 4*V^2 + 6*V*W + 3*W^2, 3*U*V, U^2 + 4*U*V, U],
    ![2*U*V + 5*V^2 + 6*V*W, 6*U^2 + 5*V^2 + 2*V*W + 3*W^2, 4*U*V + V^2, V],
    ![6*U*V + 2*U*W + 5*V^2 + 5*V*W + 5*W^2, 2*U^2 + U*V + 2*V*W + 5*W^2,
      6*U^2 + 5*U*V + 6*V^2 + 5*W^2, W]]
def sig (k : Fin 4) (i : Fin 6) : F :=
  let u := 4 * (a 0 + a 1); let v := 4 * (a 0 + a 2); let t := 4 * (a 0 + a 3)
  let m := coefficient_matrix_derivation_valuation_complex (u^2) (v^2) (t^2) i
  let x := 4 * u * m 0; let y := 4 * v * m 1; let z := 4 * t * m 2; let s := 3 * u * v * t * m 3
  three_by_three_determinant_minor D a (![x+y+z+s, x-y-z+s, -x+y-z+s, -x-y+z+s] + (4 * (m 0 + m 1 + m 2)) • (δ ∘ a)) k / a k ^ 6
def auxiliary_matrix {R : Type} [CommRing R] (s : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![s 0 + 3*s 2 + s 4, 5*s 0 + 4*s 1 + 6*s 3, 3*s 0;
     4*s 1 + 6*s 2 + s 5, 3*s 1, 2*s 1 + 6*s 3;
     4*s 0 + 3*s 2, 2*s 0 + 6*s 1 + 4*s 2 + s 5, 6*s 0 + 2*s 2 + 6*s 4]
def adjugate_entry_bound_derivation_valuation_complex : Prop := ∀ k, w (a k) = norm_sup w a → ∀ i j,
  w ((auxiliary_matrix (sig D δ a k)).adjugate i j) < (pair_sup D w a * norm_sup w a) ^ 2

end bounded_height_framework.derivation_valuation_complex
