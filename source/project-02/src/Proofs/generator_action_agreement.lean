import Proofs.cocycle_artin_hasse

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open _root_.bounded_height_framework.height_bound_conjectures_2.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma action_agrees_on_generators_implies_all (hW : cocycle_action_axioms) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.involution_group (d + 2)))
    (h : ∀ v i, transport_vertex ε v (φ (gen i)) = transport_vertex ε' v (φ (gen i))) (v : V) (g : Order.involution_group (d + 2)) :
    transport_vertex ε v g = transport_vertex ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.involution_group (d + 2)),
      transport_vertex η w (x * y) = transport_vertex η (transport_vertex η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have house_one_le_one_house_function_and_theta_polynomials : ∀ (η : Fin (d + 2) → Sym2 V) w, transport_vertex η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, house_one_le_one_house_function_and_theta_polynomials, house_one_le_one_house_function_and_theta_polynomials]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc transport_vertex ε v (φ x)⁻¹ = transport_vertex ε' (transport_vertex ε' (transport_vertex ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, house_one_le_one_house_function_and_theta_polynomials]
      _ = transport_vertex ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, house_one_le_one_house_function_and_theta_polynomials]

theorem main_prop_chain_instance : prop_chain_to_i := by
  intro intro_var_3 h_ae_linear hW hC hSC d V _ _ ε π φ ε' hφ hε h_offset_bound
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', good_element_condition_growth_sequence_moments π ψ ∧ (∀ i, ¬(ε'' i).IsDiag) ∧
      perm_preserves_agreement_sets ψ ε ε'' := by
    refine h_ae_linear (d + 2) _ ⟨1, ε, ?_, hε, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [involution_of_finset, product_eval]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, hnd, h_apply_7⟩
      obtain ⟨σ, hσ⟩ := (intro_var_3 (d + 2) a b).1 hab
      have kernel_nonzero : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (rmk_dual (ε'' a))),
        ((intro_var_3 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self, Sym2.isDiag_map (rmk_dual (ε'' i)).injective]
          exact hnd b
        · by_cases hib : i = b
          · subst hib
            rw [Function.update_of_ne hia, Function.update_self]
            exact hnd a
          · rw [Function.update_of_ne hia, Function.update_of_ne hib]
            exact hnd i
      · refine ((hC d V ε).2.1 ψ ε'' h_apply_7).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
        · rw [Function.update_of_ne kernel_nonzero.symm, Function.update_self]
        · rw [Function.update_self]
        · intro i hia hib
          rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, hnd, h_apply_7⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have h_log_bound_14 : ∀ v g, transport_vertex ε' v g = transport_vertex ε'' v g := by
    refine action_agrees_on_generators_implies_all hW φ fun v i => ?_
    rw [h_offset_bound v i, (h_apply_7.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have h_teich_first : ∀ i, rmk_dual (ε' i) = rmk_dual (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, h_log_bound_14]
  rw [(hC d V ε'').2.2 ε' hnd h_teich_first]
  exact h_apply_7

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
