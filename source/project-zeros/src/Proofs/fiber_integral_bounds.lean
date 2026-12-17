module

public import Proofs.encoding_span_realization
public import Proofs.weierstrass_curve_embedding

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

variable {Y : Type} [Fintype Y] [DecidableEq Y]
theorem four_element_universal_iff {p : augmented_label → Prop} :
    (∀ l, p l) ↔ p (weierstrass_curve_four_element_enumeration 0) ∧ p (weierstrass_curve_four_element_enumeration 1) ∧ p (weierstrass_curve_four_element_enumeration 2) ∧ p (weierstrass_curve_four_element_enumeration 3) := by
  simp [Prod.forall, Fin.forall_fin_two, Bool.forall_bool, weierstrass_curve_four_element_enumeration] <;> tauto

private theorem fiber_cardinality_bound_weierstrass_curve_lattice_embedding {k : ℕ} (r : Fin k → Fin 4) (m : Fin 4 → ℕ)
    (hm : ∀ e, (univ.filter fun e' => r e' = e).card = m e) (e : Fin 4) :
    ∏ e' with r e' = e, Fintype.card Y ≤ Fintype.card (Fin (Fintype.card Y ^ m e)) := by
  simp [hm]

theorem integral_bound_vector_1110 :
    factorizable_with_finite_types four_element_lookup (of_finset_x (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  refine integer_factorizable.trans ?_ (encoding_span_via_cardinality (en := four_element_lookup) (A := fun _ => Y)
    (Fin.castSucc : Fin 3 → Fin 4) (fiber_cardinality_bound_weierstrass_curve_lattice_embedding _ ![1, 1, 1, 0] (by decide)))
  refine integer_factorizable.sub' (fun _ a _ => a) fun x => ?_
  unfold of_finset_x edge_indicator
  congr 1
  refine propext ⟨fun h _ => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
  have hx : ∀ l, x l = x (weierstrass_curve_four_element_enumeration 0) :=
    four_element_universal_iff.2 ⟨rfl, (h 0).symm, (h 1).trans (h 2).symm, (h 2).symm⟩
  exact fun u _ v _ => (hx u).trans (hx v).symm

theorem integral_bound_vector_1120 [Nonempty Y] {T : (augmented_label → Y) → ℚ} (hT : Integral T) :
    factorizable_with_finite_types four_element_lookup T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  refine integer_factorizable.trans (integer_factorizable.local_integer_realization (en := fun e => four_element_lookup (![0, 1, 2, 2] e)) (A := fun _ => Y)
    weierstrass_curve_four_element_enumeration (fun f x y => ![t fun l => cond l.2 (![y 2, y 3] l.1) (![x, y 0] l.1),
      if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] f)
    (fun f x y y' h => ?_) fun x => ?_)
    (encoding_span_via_cardinality (en := four_element_lookup) (A := fun _ => Y) ![0, 1, 2, 2]
      (fiber_cardinality_bound_weierstrass_curve_lattice_embedding _ ![1, 1, 2, 0] (by decide)))
  · fin_cases f
    · simp [h 0 false rfl, h 2 false rfl, h 3 false rfl]
    · simp [h 0 true rfl]
    · simp [h 1 false rfl]
    · simp [h 1 true rfl, h 2 true rfl, h 3 true rfl]
  rw [ht, Fintype.sum_eq_single ![x (weierstrass_curve_four_element_enumeration 1), x (weierstrass_curve_four_element_enumeration 2), x (weierstrass_curve_four_element_enumeration 2), x (weierstrass_curve_four_element_enumeration 3)]]
  · simp only [Fin.prod_univ_four]
    simp
    congr 1
    funext ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  · intro y hy
    rw [prod_eq_zero_iff]
    by_contra! h
    have h1 := h 1 (mem_univ _)
    have h2 := h 2 (mem_univ _)
    have h3 := h 3 (mem_univ _)
    simp at h1 h2 h3
    exact hy (funext fun i => by fin_cases i <;> simp [h1, h2, h3])

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
