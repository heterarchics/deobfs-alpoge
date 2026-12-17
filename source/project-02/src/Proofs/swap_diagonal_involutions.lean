import Proofs.cocycle_weight_differences

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
open _root_.bounded_height_framework.height_bound_conjectures_2.Order _root_.bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms Equiv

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

omit [Fintype V] in
private lemma fixes_not_in_pair {e : Sym2 V} {x : V} (hx : x ∉ e) : rmk_dual e x = x := by
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Sym2.mem_iff, not_or] at hx
    change swap p q x = x
    exact swap_apply_of_ne_of_ne hx.1 hx.2

omit [Fintype V] in
private lemma swap_of_diag_is_identity {e : Sym2 V} (h : e.IsDiag) : rmk_dual e = 1 := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    change swap p p = 1
    rw [swap_self]
    rfl

omit [Fintype V] in
private lemma swap_eq_identity_implies_diag {e : Sym2 V} (h : rmk_dual e = 1) : e.IsDiag := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff]
    have hp : swap p q p = p := by
      have := congrArg (fun σ : Perm V => σ p) h
      exact this
    rw [swap_apply_left] at hp
    exact hp.symm

omit [DecidableEq V] [Fintype V] in
private lemma diag_pair_is_singleton {e : Sym2 V} {x : V} (h : e.IsDiag) (hx : x ∈ e) : e = s(x, x) := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    rw [Sym2.mem_iff, or_self] at hx
    rw [hx]

private lemma swap_injective_on_nondiag (hC : isomorphism_relation_axioms) {e e' : Sym2 V} (he : ¬e.IsDiag)
    (h : rmk_dual e' = rmk_dual e) : e' = e :=
  congrFun ((hC 0 V fun _ => e).2.2 (fun _ => e') (fun _ => he) fun _ => h) 0

private lemma conjugated_gen_fixes_v_when_swap_hits (hW : cocycle_action_axioms) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.involution_group (d + 2)) (k : Fin (d + 2)) (hx : rmk_dual (η k) (transport_vertex η v c⁻¹) = transport_vertex η v c⁻¹) :
    transport_vertex η v (c⁻¹ * gen k * c) = v := by
  have hmul : ∀ w (x y : Order.involution_group (d + 2)), transport_vertex η w (x * y) = transport_vertex η (transport_vertex η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, ((hW d V η _).2.2.2.1 k).1, hx, ← hmul,
    inv_mul_cancel, (hW d V η v).2.1]

private lemma conjugated_gen_trivial_when_swap_misses (hW : cocycle_action_axioms) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.involution_group (d + 2)) (k : Fin (d + 2)) (hx : transport_vertex η v c⁻¹ ∉ η k) :
    minimal_poly_product η v (c⁻¹ * gen k * c) = 1 := by
  have hmul : ∀ w (x y : Order.involution_group (d + 2)),
      minimal_poly_product η w (x * y) = minimal_poly_product η w x * minimal_poly_product η (transport_vertex η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).2
  have h_offset_bound : ∀ w (x y : Order.involution_group (d + 2)), transport_vertex η w (x * y) = transport_vertex η (transport_vertex η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have hk := (hW d V η (transport_vertex η v c⁻¹)).2.2.2.1 k
  have h1 : minimal_poly_product η (transport_vertex η v c⁻¹) (gen k) = 1 := by simp [hk.2, hx]
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, h1, one_mul, hk.1,
    fixes_not_in_pair hx, ← hmul, inv_mul_cancel, (hW d V η v).2.2.1]

theorem conjugation_invariance_main_result : hypothesis_bundle_implies_conjugation_invariance := by
  intro feasible_set_def d V _ _ ε π φ ε' hφ h_offset_bound h_iterate_succ
  have hW := feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2
  have hC := feasible_set_def.artin_hasse_axioms
  have intro_var_3 := feasible_set_def.transvection_ext
  have hSC := feasible_set_def.pair_swap_implies_iso
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', good_element_condition_growth_sequence_moments π ψ ∧ perm_preserves_agreement_sets ψ ε ε'' := by
    refine feasible_set_def.induction_on_perms (d + 2) _ ⟨1, ε, ?_, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [involution_of_finset, product_eval]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, h_apply_7⟩
      obtain ⟨σ, hσ⟩ := (intro_var_3 (d + 2) a b).1 hab
      have kernel_nonzero : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (rmk_dual (ε'' a))),
        ((intro_var_3 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_⟩
      refine ((hC d V ε).2.1 ψ ε'' h_apply_7).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
      · rw [Function.update_of_ne kernel_nonzero.symm, Function.update_self]
      · rw [Function.update_self]
      · intro i hia hib
        rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, h_apply_7⟩ := key π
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
  suffices h_edge_surj : ∀ i, ε' (π i) = ε'' (π i) by
    have : ε' = ε'' := funext fun k => by simpa using h_edge_surj (π⁻¹ k)
    rw [this]
    exact h_apply_7
  intro i
  by_cases hnd : (ε'' (π i)).IsDiag
  swap
  · exact swap_injective_on_nondiag hC hnd (h_teich_first _)
  have h_not_diff : (ε' (π i)).IsDiag := by
    by_contra h
    rw [swap_injective_on_nondiag hC h (h_teich_first _).symm] at hnd
    exact h hnd
  obtain ⟨c, h_phi_2⟩ : ∃ c, φ (gen i) = c⁻¹ * gen (π i) * c := ⟨_, hφ i⟩
  have hdi : (ε i).IsDiag := by
    apply swap_eq_identity_implies_diag
    ext v
    rw [Perm.coe_one, id_eq, ← ((hW d V ε v).2.2.2.1 i).1, ← (h_apply_7.2 v (gen i)).1, h_phi_2]
    refine conjugated_gen_fixes_v_when_swap_hits hW ε'' v c (π i) ?_
    rw [swap_of_diag_is_identity hnd, Perm.coe_one, id_eq]
  obtain ⟨w, hwi⟩ : ∃ w, w ∈ ε i := by
    induction h : ε i using Sym2.ind with
    | _ p q => exact ⟨p, Sym2.mem_mk_left p q⟩
  have h' := h_iterate_succ i hdi w hwi
  have hgen : gen i ≠ (1 : Order.involution_group (d + 2)) := by
    intro h
    rw [h, map_one, (hW d V ε' w).2.2.1] at h'
    exact h' rfl
  have h'' : minimal_poly_product ε'' w (φ (gen i)) ≠ 1 := by
    intro h
    have := ((h_apply_7.2 w (gen i)).2.1).1 h
    simp only [((hW d V ε w).2.2.2.1 i).2, hwi, ↓reduceIte] at this
    exact hgen this
  have hx'' : transport_vertex ε'' w c⁻¹ ∈ ε'' (π i) := by
    by_contra hx
    exact h'' (h_phi_2 ▸ conjugated_gen_trivial_when_swap_misses hW ε'' w c (π i) hx)
  have hx' : transport_vertex ε'' w c⁻¹ ∈ ε' (π i) := by
    rw [← h_log_bound_14]
    by_contra hx
    exact h' (h_phi_2 ▸ conjugated_gen_trivial_when_swap_misses hW ε' w c (π i) hx)
  rw [diag_pair_is_singleton hnd hx'', diag_pair_is_singleton h_not_diff hx']

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
