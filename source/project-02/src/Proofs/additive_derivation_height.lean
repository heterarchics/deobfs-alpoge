module
public import Proofs.homogeneous_derivation_gluing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {L : Type} [Field L] [Algebra k L] {M : ℕ}
  {Λ : Finset (Fin (r + 1))} {b : Fin (r + 1)} {x y : Fin (r + 1) → L}

theorem additive_derivation_height_main (c c' : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    ratio_expression M (c + c') Λ b x y = ratio_expression M c Λ b x y + ratio_expression M c' Λ b x y := by
  simp only [ratio_expression, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, add_div]

theorem subtractive_derivation_height_main (c c' : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    ratio_expression M (c - c') Λ b x y = ratio_expression M c Λ b x y - ratio_expression M c' Λ b x y := by
  simp only [ratio_expression, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem finset_sum_derivation_height_main {α : Type} (s : Finset α) (c : α → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    ratio_expression M (∑ i ∈ s, c i) Λ b x y = ∑ i ∈ s, ratio_expression M (c i) Λ b x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratio_expression]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, additive_derivation_height_main, ih]

theorem pi_single (a : Fin (r + 1)) (p : MvPolynomial (Fin (r + 1)) k) :
    ratio_expression M (Pi.single a p) Λ b x y = aeval x p * (if a ∈ Λ then x b / x a else 1) * y a / x b ^ (M + 1) := by
  classical
  simp only [ratio_expression]
  congr 1
  rw [Finset.sum_eq_single a (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
  simp

theorem shift_invariance_derivation_height_main (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (j : ℕ) (hb : x b ≠ 0) :
    ratio_expression (M + j) (fun l => c l * X b ^ j) Λ b x y = ratio_expression M c Λ b x y := by
  simp only [ratio_expression, map_mul, map_pow, aeval_X]
  have h : ∀ l, aeval x (c l) * x b ^ j * (if l ∈ Λ then x b / x l else 1) * y l =
      x b ^ j * (aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) := fun l => by ring
  simp only [h, ← Finset.mul_sum]
  rw [show M + j + 1 = (M + 1) + j by omega, pow_add]
  field_simp

end valuation_height_bounds_3.derivation_height_main
