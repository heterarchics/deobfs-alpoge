module

public import Proofs.factorizable_edge_consistency
public import Proofs.weierstrass_metric_embedding

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem forall_fin_four_iff {p : augmented_label → Prop} : (∀ l, p l) ↔ p (weierstrass_curve_four_element_enumeration 0) ∧ p (weierstrass_curve_four_element_enumeration 1) ∧ p (weierstrass_curve_four_element_enumeration 2) ∧ p (weierstrass_curve_four_element_enumeration 3) := by
  simp only [weierstrass_curve_four_element_enumeration, Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  tauto

theorem card_bound_for_factorizable_weierstrass : factorizable_with_finite_types four_element_lookup (constant_on_finset_indicator (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  have h : integer_representable (constant_on_finset_indicator (A := Y) univ) (edge_indicator (fun i : Fin 3 => four_element_lookup i.castSucc) fun _ => Y) := by
    refine integer_representable.sub' (fun _ a _ => a) fun z => ?_
    suffices h : (∀ l ∈ univ, ∀ l' ∈ univ, z l = z l') ↔
        ∀ i : Fin 3, z (four_element_lookup i.castSucc false) = z (four_element_lookup i.castSucc true) by
      simp only [constant_on_finset_indicator, edge_indicator, h]
      congr
    refine ⟨fun h e => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
    have h0 : z (weierstrass_curve_four_element_enumeration 0) = z (weierstrass_curve_four_element_enumeration 1) := h 0
    have h1 : z (weierstrass_curve_four_element_enumeration 2) = z (weierstrass_curve_four_element_enumeration 3) := h 1
    have h2 : z (weierstrass_curve_four_element_enumeration 0) = z (weierstrass_curve_four_element_enumeration 3) := h 2
    have h3 : ∀ l, z l = z (weierstrass_curve_four_element_enumeration 0) := forall_fin_four_iff.2 ⟨rfl, h0.symm, h1.trans h2.symm, h2.symm⟩
    exact fun l _ l' _ => (h3 l).trans (h3 l').symm
  refine h.trans (factorizable_via_card_bound Fin.castSucc fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le

theorem integral_function_cardinality_bound [Nonempty Y] {T : (augmented_label → Y) → ℚ} (hT : Integral T) :
    factorizable_with_finite_types four_element_lookup T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  have h : integer_representable T (edge_indicator (fun i : Fin 4 => four_element_lookup (![0, 1, 2, 2] i)) fun _ => Y) := by
    refine integer_representable.factorizable_via_local_coefficients weierstrass_curve_four_element_enumeration (fun v x y =>
      ![t fun l => if l.2 then (if l.1 = 0 then y 2 else y 3) else if l.1 = 0 then x else y 0,
        if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] v)
      (fun v x y y' hy => ?_) fun z => ?_
    · fin_cases v
      · simp [hy 0 false rfl, hy 2 false rfl, hy 3 false rfl]
      · simp [hy 0 true rfl]
      · simp [hy 1 false rfl]
      · simp [hy 1 true rfl, hy 2 true rfl, hy 3 true rfl]
    · rw [Fintype.sum_eq_single ![z (weierstrass_curve_four_element_enumeration 1), z (weierstrass_curve_four_element_enumeration 2), z (weierstrass_curve_four_element_enumeration 2), z (weierstrass_curve_four_element_enumeration 3)], ht]
      · simp only [Fin.prod_univ_four]
        simp only [Matrix.cons_val, and_self, ite_true, Int.cast_one, mul_one]
        exact congrArg (fun w => (t w : ℚ)) (funext (forall_fin_four_iff.2 ⟨rfl, rfl, rfl, rfl⟩))
      · intro y hy
        by_contra h0
        simp only [Fin.prod_univ_four, Matrix.cons_val, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
          mul_zero, ite_eq_right_iff, Classical.not_imp] at h0
        obtain ⟨⟨h2, h3⟩, h1, h0, -⟩ := h0
        refine hy (funext fun i => ?_)
        fin_cases i
        exacts [h0, h1, h2.trans h1, h3]
  refine h.trans (factorizable_via_card_bound _ fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
