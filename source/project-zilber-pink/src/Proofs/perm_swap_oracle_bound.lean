module

public import Proofs.valuation_integral_inequality
public import Proofs.sign_type_decomposition
import Proofs.edge_weighted_cut_inequality

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [DecidableEq Y]

def edge_point (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem perm_cond_swap_identity (π : Equiv.Perm V) :
    integer_factorizable (edge_point π Y) (edge_indicator (fun v b => cond b (π v) v) fun _ => Y) := by
  refine integer_factorizable.sub_2 (fun v x => if π v = v → x.2 = x.1 then 1 else 0)
    (fun v x e => if e = v then x.2 else x.1) fun x => ?_
  simp only [edge_point, edge_indicator, cond_false, cond_true, if_pos, Int.cast_ite, Int.cast_one,
    Int.cast_zero, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr 1
  grind

omit [DecidableEq V] [Fintype Y] in
theorem perm_swap_equiv_compatibility (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) :
    nat_poly_bound_growth_bound_predicates n (edge_point π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = edge_point π W x := by
  simp only [nat_poly_bound_growth_bound_predicates, edge_point, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem perm_disagreement_bound_sign_decomposition_obstruction_3 (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  classical
  have key (T : V → Prop) [DecidablePred T] : #{v | ¬ (T v ↔ T (π v))} ≤ 2 * #{v | T v} := by
    have hc : #{v | T (π v)} = #{v | T v} := card_equiv π (by simp)
    refine (card_le_card fun v boolean_component_weight => ?_).trans ((card_union_le {v | T v} {v | T (π v)}).trans ?_)
    · simp at boolean_component_weight ⊢; tauto
    · omega
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem oracle_separation_bound {O : growth_class_entropy_decomposition_determinant_3} (h : ¬ is_ptolemaic_quadruple O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (exp_nilpotent_intertiner : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))})
    (π : Equiv.Perm V) :
    sign_type_approximation_property O (edge_point π (Fin (2 ^ β))) (indicator_balanced en (Fin (2 ^ 4))) := by
  refine sign_type_approximation_property.val_inequality_implies_integral is_integral_sign_decomposition_obstruction nonzero_sign_decomposition_obstruction fun F hF => ?_
  have hc := edge_weighted_sum_inequality h (fun v b => cond b (π v) v) en (fun _ => (β : ℝ)) (fun _ => 4)
    (fun S _ => ?_) F hF
  · have h1 := F.lift_zmod_equidistribution_approximation (perm_cond_swap_identity (Y := Fin (2 ^ β)) π).lift_zmod_equidistribution_approximation id
    have h2 := F.lift_zmod_equidistribution_approximation (holds_for_sign_decomposition_obstruction (en := en) (Y := Fin (2 ^ 4))).lift_zmod_equidistribution_approximation id
    rw [F.edge_indicator] at h1 h2
    simp only [← sum_mul, ← mul_sum, id, cond_false, cond_true, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow] at h1 h2 hc
    nlinarith [Real.log_nonneg one_le_two]
  · simp only [sum_const, nsmul_eq_mul, cond_false, cond_true]
    norm_cast
    nlinarith [perm_disagreement_bound_sign_decomposition_obstruction_3 π S, exp_nilpotent_intertiner S]

end entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction
