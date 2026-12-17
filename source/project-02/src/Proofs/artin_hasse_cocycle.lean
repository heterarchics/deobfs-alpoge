import Proofs.cocycle_artin_hasse

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma cocycle_decomposition [Fintype V] (hw : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (g h : Order.involution_group (d + 2)) : minimal_poly_product ε v h = minimal_poly_product ε v g * minimal_poly_product ε (transport_vertex ε v g) (g⁻¹ * h) := by
  have := ((hw d V ε v).2.2.2.2 g).1 (g⁻¹ * h)
  rw [mul_inv_cancel_left] at this
  exact this.2

private lemma equivalence_preserved_under_isomorphism [Fintype V] (hw : cocycle_action_axioms) {ε ε' : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.involution_group (d + 2))} (hφ : perm_preserves_agreement_sets φ ε ε') (v : V) (g h : Order.involution_group (d + 2)) :
    minimal_poly_product ε' v (φ g) = minimal_poly_product ε' v (φ h) ↔ minimal_poly_product ε v g = minimal_poly_product ε v h := by
  have key := (hφ.2 (transport_vertex ε v g) (g⁻¹ * h)).2.1
  rw [cocycle_decomposition hw ε' v (φ g) (φ h), cocycle_decomposition hw ε v g h, (hφ.2 v g).1,
    ← map_inv, ← map_mul]
  simpa using key

private lemma adjacency_reflexive (ε : Fin d → Sym2 V) : perm_preserves_agreement_sets 1 ε ε := by
  refine ⟨rfl, fun v g => ⟨rfl, Iff.rfl, fun h => rfl⟩⟩

private lemma relation_symmetric_inverse {ε ε' : Fin d → Sym2 V} {φ : MulAut (Order.involution_group d)}
    (hφ : perm_preserves_agreement_sets φ ε ε') : perm_preserves_agreement_sets φ⁻¹ ε' ε := by
  refine ⟨?_, fun v g => ?_⟩
  · conv_lhs => rw [← hφ.1]
    exact φ.symm_apply_apply _
  · have e := hφ.2 v (φ⁻¹ g)
    have hg : φ (φ⁻¹ g) = g := φ.apply_symm_apply g
    rw [hg] at e
    refine ⟨e.1.symm, e.2.1.symm, fun h => ?_⟩
    have e' := e.2.2 (φ⁻¹ h)
    rw [show φ (φ⁻¹ h) = h from φ.apply_symm_apply h] at e'
    exact e'.symm

private lemma relation_transitive_compose {ε ε' ε'' : Fin d → Sym2 V} {φ ψ : MulAut (Order.involution_group d)}
    (hφ : perm_preserves_agreement_sets φ ε ε') (hψ : perm_preserves_agreement_sets ψ ε' ε'') : perm_preserves_agreement_sets (ψ * φ) ε ε'' := by
  refine ⟨?_, fun v g => ?_⟩
  · change ψ (φ _) = _
    rw [hφ.1, hψ.1]
  · change transport_vertex ε'' v (ψ (φ g)) = _ ∧ (minimal_poly_product ε'' v (ψ (φ g)) = 1 ↔ _) ∧
      ∀ h, Order.group_weight_difference Order.involution_weight (minimal_poly_product ε'' v (ψ (φ g))) (minimal_poly_product ε'' v (ψ (φ h))) = _
    refine ⟨((hψ.2 v (φ g)).1).trans (hφ.2 v g).1,
      ((hψ.2 v (φ g)).2.1).trans (hφ.2 v g).2.1, fun h => ?_⟩
    exact ((hψ.2 v (φ g)).2.2 (φ h)).trans ((hφ.2 v g).2.2 h)

private lemma swap_injective_on_nondiag {e e' : Sym2 V} (he : ¬e.IsDiag) (h : rmk_dual e' = rmk_dual e) : e' = e := by
  induction e with | h p q => ?_
  induction e' with | h x y => ?_
  have hpq : p ≠ q := fun c => he (Sym2.mk_isDiag_iff.mpr c)
  change swap x y = swap p q at h
  have hxy : x ≠ y := by
    rintro rfl
    rw [swap_self] at h
    apply hpq
    simpa using congrArg (fun σ : Perm V => σ p) h
  have hx : swap p q x ≠ x := by
    rw [← h, swap_apply_left]
    exact hxy.symm
  have hy : swap p q y ≠ y := by
    rw [← h, swap_apply_right]
    exact hxy
  rw [swap_apply_ne_self_iff] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

theorem artin_hasse_properties_from_identity_group_cocycle_and_valuation_axioms : cocycle_axioms_implies_artin_hasse_properties := by
  intro hw d V _ _ ε
  refine ⟨adjacency_reflexive ε, fun φ ε' hφ => ⟨relation_symmetric_inverse hφ, fun ψ ε'' hψ => relation_transitive_compose hφ hψ,
    fun v g => ⟨fun h => equivalence_preserved_under_isomorphism hw hφ v g h, ?_⟩⟩, fun ε' hd hf => ?_⟩
  · refine forall_congr' fun n => not_congr ?_
    have hc : φ (Order.involution_of_finset .univ ^ n) = Order.involution_of_finset .univ ^ n := by rw [map_zpow, hφ.1]
    have e := equivalence_preserved_under_isomorphism hw hφ v g (Order.involution_of_finset .univ ^ n)
    rwa [hc] at e
  · funext i
    exact swap_injective_on_nondiag (hd i) (hf i)

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
