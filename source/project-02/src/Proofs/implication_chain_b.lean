import Proofs.valuation_structure_transfer

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open MvPolynomial Module special_subvariety_dynamical_conjectures scheme_height_bounds morphism_structure_transfer
open scoped Classical

theorem prop_implication_chain_a_holds : implication_chain_b_valuation_norm_height_bounds := by
  intro hP left_kernel_of_one_minus_eps D T hR hH P _ V κ _ a R h_fintype_kappa coeff_derivative_map thin I _ S hS
  have d : bundle_section_predicate (fun p : Σ π, I π => V p.1 ⊕ Unit) fun p y => R p.1 (y ∘ .inl) ∧
      y (.inr ()) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    D.and (pullback_preserves_structure_morphism_structure_transfer (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) coeff_derivative_map (.approx_pi .id') fun _ => Sum.inl)
      (evaluation_identity_morphism_structure_transfer D T (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) hS.2 (fun _ => Sum.inl) fun _ => Sum.inr ())
  obtain ⟨c₀, c0_exists, hc₀⟩ := hR (Σ π, I π) _ (fun p => κ p.1) (fun p j => Sum.inl (a p.1 j)) _ (h_fintype_kappa.comp (.approx_pi .id')) d
  obtain ⟨c, matrix_product_identity_implication, hc⟩ := c0_exists.exists_bound_on_sigma
  have binary_op_e_definable := hS.1.2
  refine ⟨fun π => Nat.card (I π) * (c π + 1) ^ 2 + c π, by fun_prop, fun π σ y v hy => ?_⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  let s : I π → dual_algebraic_closure_Q := S π ⟨dual_algebraic_closure_Q, y, v⟩
  have key : ∀ i, ht ![s i] ≤ (c π + 1) ^ 2 * (ht (y ∘ a π) + 1) ∧ main_approximation_theorem.universally_over_number_fields fun F _ _ _ =>
      (∀ j, is_rational_over F (y (a π j))) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (s i) q = 0 := by
    intro i
    obtain ⟨p, hp, hz, t, ht⟩ := hc₀ ⟨π, i⟩ (Sum.elim (σ ∘ y) fun _ => σ (s i)) (.inr ())
      ⟨hy, (morphism_structure_transfer.map hS π σ y v _ i).symm⟩ (by
        refine ((thin π (σ ∘ y ∘ a π)).image fun x => (S π ⟨ℂ, x, .trivial⟩ i : ℂ)).mono ?_
        rintro _ ⟨y', ⟨h1, h2⟩, h3, rfl⟩
        exact ⟨y' ∘ .inl, ⟨h1, h3⟩, h2.symm⟩)
    have hp' : mv_poly_size p ≤ c π := hp.trans (hc π i)
    have hz' : aeval (fun o : Option (κ π) => o.elim (s i) (y ∘ a π)) p = 0 := by
      apply σ.injective
      rw [map_zero, ← hz]
      refine (comp_aeval_apply (φ := σ.toIntAlgHom) _ p).trans ?_
      congr 2
      funext o
      cases o <;> rfl
    obtain ⟨h1, h2⟩ := hH (κ π) p σ (y ∘ a π) (s i) t hz' ht
    refine ⟨h1.trans (by gcongr), fun F _ _ _ hF => ?_⟩
    obtain ⟨q, q0, q_bracket_bound, pm_identity⟩ := h2 F hF
    exact ⟨q, q0, q_bracket_bound.trans hp', pm_identity⟩
  have := Fintype.ofFinite (I π)
  refine ⟨(left_kernel_of_one_minus_eps (I π) s _ fun i => (key i).1).trans ?_, fun F _ _ _ hF i => ?_⟩
  · rw [← mul_assoc, ← Nat.card_eq_fintype_card]
    gcongr
    push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · obtain ⟨q, q0, q_bracket_bound, pm_identity⟩ := (key i).2 F hF
    exact ⟨q, q0, q_bracket_bound.trans (Nat.le_add_left _ _), pm_identity⟩

end bounded_height_framework.algebraic_independence_bounding
