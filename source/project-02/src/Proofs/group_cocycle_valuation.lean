import Proofs.cocycle_artin_hasse
import Proofs.permutation_cycle_structure
import Proofs.sublist_periodic_construction

open Equiv Equiv.Perm Function

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open _root_.bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.permutation_cycle_structure_and_swap_effects
  bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.list_walk_construction_and_periodic_sums

section Walk
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem action_compatibility_cocycle_weight_difference (v : V) (g h : Order.involution_group (d + 2)) : transport_vertex ε v (g * h) = transport_vertex ε (transport_vertex ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem cocycle_mul_composition (v : V) (g h : Order.involution_group (d + 2)) :
    minimal_poly_product ε v (g * h) = minimal_poly_product ε v g * minimal_poly_product ε (transport_vertex ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem action_identity_is_identity (v : V) : transport_vertex ε v 1 = v := (hW d V ε v).2.1

private theorem cocycle_identity_is_one_cocycle_weight_difference (v : V) : minimal_poly_product ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem action_of_generator (v : V) (i : Fin (d + 2)) : transport_vertex ε v (gen i) = rmk_dual (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem cocycle_of_generator (v : V) (i : Fin (d + 2)) : minimal_poly_product ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private noncomputable def perm_from_group_action (g : Order.involution_group (d + 2)) : Perm V where
  toFun v := transport_vertex ε v g
  invFun v := transport_vertex ε v g⁻¹
  left_inv v := by
    change transport_vertex ε (transport_vertex ε v g) g⁻¹ = v
    rw [← action_compatibility_cocycle_weight_difference hW, mul_inv_cancel, action_identity_is_identity hW]
  right_inv v := by
    change transport_vertex ε (transport_vertex ε v g⁻¹) g = v
    rw [← action_compatibility_cocycle_weight_difference hW, inv_mul_cancel, action_identity_is_identity hW]

private theorem perm_eval_is_action (g : Order.involution_group (d + 2)) (v : V) : perm_from_group_action hW ε g v = transport_vertex ε v g := rfl

private theorem conjugation_action_extension (S : Finset (Fin (d + 2))) (ρ : V → Order.involution_group (d + 2))
    (hρ : ∀ i ∈ S, ∀ v, minimal_poly_product ε v (gen i) = (ρ v)⁻¹ * ρ (transport_vertex ε v (gen i))) :
    ∀ g ∈ sub_2 S, ∀ v, minimal_poly_product ε v g = (ρ v)⁻¹ * ρ (transport_vertex ε v g) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hρ i hi
  | one => intro v; rw [cocycle_identity_is_one_cocycle_weight_difference hW, action_identity_is_identity hW, inv_mul_cancel]
  | mul x y _ _ hx hy => intro v; rw [cocycle_mul_composition hW, action_compatibility_cocycle_weight_difference hW, hx, hy]; group
  | inv x _ hx =>
    intro v
    have h1 : transport_vertex ε (transport_vertex ε v x⁻¹) x = v := by rw [← action_compatibility_cocycle_weight_difference hW, inv_mul_cancel, action_identity_is_identity hW]
    have h2 := cocycle_mul_composition hW ε v x⁻¹ x
    rw [inv_mul_cancel, cocycle_identity_is_one_cocycle_weight_difference hW, hx, h1] at h2
    rw [eq_inv_of_mul_eq_one_left h2.symm]
    group

end Walk

private theorem gen_is_involution_order_weight_and_properties {n : ℕ} (i : Fin n) : (gen i : Order.involution_group n) * gen i = 1 :=
  PresentedGroup.one_of_mem (x := FreeGroup.of i * FreeGroup.of i) ⟨i, rfl⟩

private theorem gen_inverse_eq_gen {n : ℕ} (i : Fin n) : (gen i : Order.involution_group n)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (gen_is_involution_order_weight_and_properties i)

private theorem transposition_eq_swap {V : Type} [DecidableEq V] (x y : V) : rmk_dual s(x, y) = swap x y := rfl

private theorem mem_closure_2 {n : ℕ} (S : Finset (Fin n)) : involution_of_finset S ∈ sub_2 S := by
  unfold involution_of_finset product_eval sub_2
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

private theorem finset_prod_empty_eq_one {n : ℕ} : involution_of_finset (∅ : Finset (Fin n)) = 1 := by
  simp [involution_of_finset, product_eval]

private theorem insert_mul {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (h : ∀ x ∈ S, x < a) :
    involution_of_finset (insert a S) = involution_of_finset S * gen a := by
  have hs : ∀ P : Finset (Fin n), ((List.finRange n).filter (· ∈ P)).Pairwise (· < ·) :=
    fun P => (List.pairwise_lt_finRange n).filter _
  have hl : (List.finRange n).filter (· ∈ insert a S) = (List.finRange n).filter (· ∈ S) ++ [a] := by
    symm
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
      ?_ (hs _) ?_
    · rw [List.pairwise_append]
      refine ⟨hs S, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
      simp only [List.mem_singleton] at hy
      exact hy ▸ h x hx
    · rw [List.perm_ext_iff_of_nodup _ ((hs _).imp ne_of_lt)]
      · intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          List.mem_append, List.mem_singleton]
        tauto
      · refine List.Pairwise.imp ne_of_lt ?_
        rw [List.pairwise_append]
        refine ⟨hs S, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
        simp only [List.mem_singleton] at hy
        exact hy ▸ h x hx
  simp only [involution_of_finset, hl, product_eval, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

section Induction
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V)

private def good_function_structure_probabilistic_independence_bounds (S : Finset (Fin (d + 2))) : Prop :=
  (∃ ρ : V → Order.involution_group (d + 2), ∀ i ∈ S, ∀ v, minimal_poly_product ε v (gen i) = (ρ v)⁻¹ * ρ (transport_vertex ε v (gen i))) ∧
    ∀ i ∈ S, ∀ v, (perm_from_group_action hW ε (involution_of_finset S)).SameCycle v (transport_vertex ε v (gen i))

private theorem eq_of_group_cocycle_and_valuation_axioms (S : Finset (Fin (d + 2))) : orbit_cardinality ε S = num_cycles (perm_from_group_action hW ε (involution_of_finset S)) := by
  unfold orbit_cardinality
  exact num_cycles_eq_quotient_card (perm_from_group_action hW ε (involution_of_finset S))

private theorem insert_decomposition_group_cocycle_and_valuation_axioms (a : Fin (d + 2)) (S : Finset (Fin (d + 2))) (h : ∀ x ∈ S, x < a) (x y : V)
    (hxy : ε a = s(x, y)) : perm_from_group_action hW ε (involution_of_finset (insert a S)) = swap x y * perm_from_group_action hW ε (involution_of_finset S) := by
  ext v
  rw [Perm.mul_apply, perm_eval_is_action, perm_eval_is_action, insert_mul a S h, action_compatibility_cocycle_weight_difference hW, action_of_generator hW, hxy,
    transposition_eq_swap]

private theorem good_set_implies (S : Finset (Fin (d + 2))) (hG : good_function_structure_probabilistic_independence_bounds hW ε S) (v : V) : ring_like_structure_on_relation ε S v := by
  obtain ⟨ρ, hρ⟩ := hG.1
  refine ⟨(Fintype.card V).factorial, Nat.factorial_pos _, ?_⟩
  have hc : involution_of_finset S ^ (Fintype.card V).factorial ∈ sub_2 S := Subgroup.pow_mem _ (mem_closure_2 S) _
  rw [conjugation_action_extension hW ε S ρ hρ _ hc v, ((hW d V ε v).2.2.2.2 (involution_of_finset S)).2.2.2.2.1, inv_mul_cancel]

private theorem card_bound_and_good_set_at_equality (hε : ∀ i, ¬(ε i).IsDiag) (S : Finset (Fin (d + 2))) :
    Fintype.card V ≤ S.card + orbit_cardinality ε S ∧ (S.card + orbit_cardinality ε S = Fintype.card V → good_function_structure_probabilistic_independence_bounds hW ε S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have h1 : perm_from_group_action hW ε (involution_of_finset ∅) = 1 := by
      ext v
      rw [perm_eval_is_action, finset_prod_empty_eq_one, action_identity_is_identity hW, Perm.one_apply]
    rw [eq_of_group_cocycle_and_valuation_axioms hW, h1, identity_num_cycles]
    exact ⟨by simp, fun _ => ⟨⟨1, by simp⟩, by simp⟩⟩
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (ε a)
    have hxy' : ε a = s(x, y) := hxy.symm
    have kernel_nonzero : x ≠ y := by
      have := hε a
      rw [hxy', Sym2.mk_isDiag_iff] at this
      exact this
    have hP := insert_decomposition_group_cocycle_and_valuation_axioms hW ε a S ha x y hxy'
    rw [Finset.card_insert_of_notMem haS, eq_of_group_cocycle_and_valuation_axioms hW, hP]
    rw [eq_of_group_cocycle_and_valuation_axioms hW] at ih
    set τ := perm_from_group_action hW ε (involution_of_finset S) with hτ
    by_cases h : τ.SameCycle x y
    · have h2 := swap_reduces_cycle_count_by_one (swap_splits_same_cycle kernel_nonzero h)
      rw [swap_mul_self_mul] at h2
      refine ⟨by omega, fun h3 => ?_⟩
      omega
    · have h2 := swap_reduces_cycle_count_by_one h
      refine ⟨by omega, fun h3 => ?_⟩
      obtain ⟨⟨ρ, hρ⟩, hcomp⟩ := ih.2 (by omega)
      have hyx : ¬τ.SameCycle y x := fun h' => h h'.symm
      have hgen : ∀ v, transport_vertex ε v (gen a) = swap x y v := fun v => by rw [action_of_generator hW, hxy', transposition_eq_swap]
      refine ⟨⟨fun w => if τ.SameCycle y w then ρ x * gen a * (ρ y)⁻¹ * ρ w else ρ w, ?_⟩, ?_⟩
      · intro i hi v
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [cocycle_of_generator hW, hgen, hxy']
          beta_reduce
          by_cases hvx : v = x
          · subst hvx
            simp [swap_apply_left, hyx, SameCycle.refl]
          by_cases hvy : v = y
          · subst hvy
            simp [swap_apply_right, hyx, SameCycle.refl, gen_inverse_eq_gen]
          · have frame_derivative_formula : v ∉ s(x, y) := by simp [hvx, hvy]
            rw [swap_apply_of_ne_of_ne hvx    hvy, ite_eq_right frame_derivative_formula, inv_mul_cancel]
        · have hc := hcomp i hi v
          have hiff : τ.SameCycle y v ↔ τ.SameCycle y (transport_vertex ε v (gen i)) :=
            ⟨fun h' => h'.trans hc, fun h' => h'.trans hc.symm⟩
          rw [hρ i hi v]
          beta_reduce
          by_cases hyv : τ.SameCycle y v
          · rw [ite_eq_left hyv, ite_eq_left (hiff.1 hyv)]
            group
          · rw [ite_eq_right hyv, ite_eq_right (fun h' => hyv (hiff.2 h'))]
      · intro i hi v
        rw [hP]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hgen]
          by_cases hvx : v = x
          · subst hvx
            rw [swap_apply_left]
            exact swap_merges_non_cycle h
          by_cases hvy : v = y
          · subst hvy
            rw [swap_apply_right]
            exact (swap_merges_non_cycle h).symm
          · rw [swap_apply_of_ne_of_ne hvx hvy]
        · exact swap_preserves_other_cycles h (hcomp i hi v)

end Induction

theorem main_result_group_cocycle_and_valuation_axioms_2 : prop_chain_to_s := by
  intro hN hB hW _ hC d V _ _ ε S hε
  constructor
  · intro h
    exact good_set_implies hW ε S ((card_bound_and_good_set_at_equality hW ε hε S).2 h)
  · intro nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    set σ := perm_from_group_action hW ε (involution_of_finset S) with hσ
    have key := sum_over_orbits_equals_constant σ
      (fun v => ((approx_construction (minimal_poly_product ε v (involution_of_finset S))).length : ℤ) - 2) (-2) (fun v => by
        rw [Finset.sum_sub_distrib]
        have := periodic_sum_equals_double_period_minus_two hN hB hW hC ε hε S v (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat v)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show (⇑σ) = fun w => transport_vertex ε w (involution_of_finset S) from rfl, this]
        ring)
    have hsum := (hC d V ε S).2 hε Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    have hS : ({i ∈ S | ∃ v ∈ (Finset.univ : Finset V), v ∈ ε i} : Finset _) = S := by
      apply Finset.filter_true_of_mem
      intro i _
      induction ε i using Sym2.ind with
      | h p q => exact ⟨p, Finset.mem_univ _, Sym2.mem_mk_left p q⟩
    rw [hS] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    rw [eq_of_group_cocycle_and_valuation_axioms hW, ← hσ]
    have hsum' : ∑ v : V, ((approx_construction (minimal_poly_product ε v (involution_of_finset S))).length : ℤ) = 2 * S.card := by exact_mod_cast hsum
    rw [hsum'] at key
    omega

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
