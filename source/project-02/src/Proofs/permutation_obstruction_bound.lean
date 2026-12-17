module

public import Proofs.integral_sum_val_inequality
public import Proofs.sign_decomposition_obstruction
import Proofs.cut_distance_dominance

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

def edge_point (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem perm_swap_composition_identity (π : Equiv.Perm V) :
    integer_representable (edge_point π Y) (edge_indicator (fun v b => cond b (π v) v) fun _ => Y) := by
  refine integer_representable.sub_2 (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, edge_indicator, ite_zero_mul_ite_zero, mul_one, edge_point]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases frame_derivative_formula : π v = v
  · simp [frame_derivative_formula]
  · simp [frame_derivative_formula, Ne.symm frame_derivative_formula]

omit [DecidableEq V] [Fintype Y] in
theorem perm_equiv_coordinate_compatibility (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) : power_2 n (edge_point π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = edge_point π W x := by
  rw [power_2, edge_point]
  simp only [edge_point, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem perm_disagreement_bound_sign_decomposition_obstruction_2 (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v frame_derivative_formula => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at frame_derivative_formula ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem obstruction_lower_bound {O : growth_class_entropy_decomposition_determinant_2} (h : ¬ has_four_point_property O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (exp_nilpotent_intertiner : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    subexponential_approximation O (edge_point π (Fin (2 ^ β))) (cluster_pairs en (Fin (2 ^ 4))) := by
  refine subexponential_approximation.subspace_approximation_bound indicator_is_integral indicator_nonzero_sign_decomposition_obstruction fun F hF => ?_
  refine (F.residue_map_abbrev (perm_swap_composition_identity π).residue_map_abbrev id).trans (le_trans ?_ (F.residue_map_abbrev indicator_sign_decomposition_obstruction.residue_map_abbrev id))
  have key := cut_dominance_implies_distance_bound h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have nonvanishing_log_representation : ∀ m : ℕ, Real.log (Fintype.card (Fin (2 ^ m))) = m * Real.log 2 := fun m => by simp
    simp only [F.edge_indicator, nonvanishing_log_representation, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (perm_disagreement_bound_sign_decomposition_obstruction_2 π S)
    have h2 := exp_nilpotent_intertiner S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith

end entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction
