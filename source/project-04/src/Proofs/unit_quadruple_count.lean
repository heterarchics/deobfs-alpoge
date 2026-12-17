module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

private lemma sum_and_inverse_sum_pair_characterization {F : Type*} [Field F] {a b c d : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h1 : a + b = c + d) (h2 : a⁻¹ + b⁻¹ = c⁻¹ + d⁻¹) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) ∨ (b = -a ∧ d = -c) := by
  by_cases hs : a + b = 0
  · exact Or.inr (Or.inr ⟨by linear_combination hs, by linear_combination hs - h1⟩)
  have ia : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have ib : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  have bounded_integrality_implies_subring : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have valuation_implies_total_degree : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  have hsum : (a + b) * (c * d) = (a + b) * (a * b) := by
    linear_combination (a * b * c * d) * h2 - b * c * d * ia - a * c * d * ib + a * b * d * bounded_integrality_implies_subring +
      a * b * c * valuation_implies_total_degree - (a * b) * h1
  have H_product_rule : a * b = c * d := (mul_left_cancel₀ hs hsum).symm
  have house_zero_eq_zero_house_function_and_theta_polynomials : (c - a) * (c - b) = 0 := by linear_combination (-c) * h1 + H_product_rule
  rcases mul_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials with h | h
  · have hca : c = a := sub_eq_zero.1 h
    exact Or.inl ⟨hca, by linear_combination -h1 - hca⟩
  · have hcb : c = b := sub_eq_zero.1 h
    exact Or.inr (Or.inl ⟨hcb, by linear_combination -h1 - hcb⟩)

def unit_quadruples_with_equal_sum_and_inverse_sum (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    Finset (Rˣ × Rˣ × Rˣ × Rˣ) :=
  Finset.univ.filter fun x =>
    (x.1 : R) + x.2.1 = x.2.2.1 + x.2.2.2 ∧
      ((x.1⁻¹ : Rˣ) : R) + ↑x.2.1⁻¹ = ↑x.2.2.1⁻¹ + ↑x.2.2.2⁻¹

theorem unit_quadruple_count_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (unit_quadruples_with_equal_sum_and_inverse_sum F).card ≤ 3 * (Fintype.card F - 1) ^ 2 := by
  classical
  have hsub : unit_quadruples_with_equal_sum_and_inverse_sum F ⊆
      ((Finset.univ : Finset (Fˣ × Fˣ)).image fun p => (p.1, p.2, p.1, p.2)) ∪
        ((Finset.univ : Finset (Fˣ × Fˣ)).image fun p => (p.1, p.2, p.2, p.1)) ∪
        ((Finset.univ : Finset (Fˣ × Fˣ)).image fun p => (p.1, -p.1, p.2, -p.2)) := by
    rintro ⟨x₁, x₂, x₃, x₄⟩ hx
    simp only [unit_quadruples_with_equal_sum_and_inverse_sum, Finset.mem_filter, Finset.mem_univ, true_and,
      Units.val_inv_eq_inv_val] at hx
    rcases sum_and_inverse_sum_pair_characterization x₁.ne_zero x₂.ne_zero x₃.ne_zero x₄.ne_zero hx.1 hx.2 with
      ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h2, h4⟩
    · obtain rfl : x₃ = x₁ := Units.ext h3
      obtain rfl : x₄ = x₂ := Units.ext h4
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨(x₃, x₄), Finset.mem_univ _, rfl⟩))
    · obtain rfl : x₃ = x₂ := Units.ext h3
      obtain rfl : x₄ = x₁ := Units.ext h4
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(x₄, x₃), Finset.mem_univ _, rfl⟩))
    · obtain rfl : x₂ = -x₁ := Units.ext (by rw [Units.val_neg]; exact h2)
      obtain rfl : x₄ = -x₃ := Units.ext (by rw [Units.val_neg]; exact h4)
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x₁, x₃), Finset.mem_univ _, rfl⟩)
  calc (unit_quadruples_with_equal_sum_and_inverse_sum F).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ (Finset.univ : Finset (Fˣ × Fˣ)).card + (Finset.univ : Finset (Fˣ × Fˣ)).card +
        (Finset.univ : Finset (Fˣ × Fˣ)).card := by
      gcongr <;> exact Finset.card_image_le
    _ = 3 * (Fintype.card F - 1) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_units]
      ring
