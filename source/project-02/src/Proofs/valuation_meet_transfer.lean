module

public import Proofs.admissible_group_action

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace step_function_structure_entropy_decomposition_determinant
variable {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L'] (f : L →o L') (frame_derivative_formula : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def val_preserves_meet_on_steps (x y : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem val_preserves_meet_on_steps.lift_dist_eq_dist {x y : step_function_structure_entropy_decomposition_determinant L} (h : val_preserves_meet_on_steps f x y) :
    dist (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = dist x y := by
  have h' : ∀ a b, val (f (y.step a) ⊓ f (x.step b)) = val (y.step a ⊓ x.step b) := fun a b => by
    rw [inf_comm, h b a, inf_comm]
  simp only [dist_integral_formula, cross_rel, valued_lattice.rel, map_step_eq_apply, frame_derivative_formula, h _ _, h']

theorem val_preserves_meet_on_steps.norm_preserving_implies_add_hom {x y : step_function_structure_entropy_decomposition_determinant L} (h : val_preserves_meet_on_steps f x y) :
    ball_map f frame_derivative_formula ht (x ⊞₂ y) = ball_map f frame_derivative_formula ht x ⊞₂ ball_map f frame_derivative_formula ht y :=
  dist_preserving_implies_add_hom f frame_derivative_formula ht (h.lift_dist_eq_dist frame_derivative_formula ht)

include frame_derivative_formula ht in
theorem val_preserves_meet_on_steps.B_smul_left {x y : step_function_structure_entropy_decomposition_determinant L} (h : val_preserves_meet_on_steps f x y) (t : ℝ≥0) : val_preserves_meet_on_steps f (t • x) y := fun a b => by
  rcases eq_or_ne t 0 with rfl | ne
  · rw [admissible_smul_unfold, scalar_zero_is_constant_zero, const_step_eq_ite]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, frame_derivative_formula]
    · rw [map_bot_is_bot_orthogonal_pair_lattice_steps f frame_derivative_formula, bot_inf_eq, bot_inf_eq, valued_complete_lattice.val_bot, valued_complete_lattice.val_bot]
  · rw [smul_step_eq_step_div ne, h]
end step_function_structure_entropy_decomposition_determinant

namespace admissible_structure_entropy_decomposition_determinant
variable {K K' : Type} [Field K] [Field K'] (A : admissible_structure_entropy_decomposition_determinant K)

structure transfer_structure_data (N : finite_strict_complete_distance.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N) : Prop where
  neg_log : ∀ S, finite_strict_complete_distance.neg_log (f S) = finite_strict_complete_distance.neg_log S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : path_2 pair_index_type_entropy_decomposition_determinant, x.exact_normal_structure → x'.exact_normal_structure → step_function_structure_entropy_decomposition_determinant.val_preserves_meet_on_steps f (A.F x) (A.F x')
  power : ∀ {m} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → path_2 pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ), (∀ i j, (x i j).is_valid_path (c.I j)) →
    finite_strict_complete_distance.neg_log (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      finite_strict_complete_distance.neg_log (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun r => v r i)
        (f ((A.F (path_2.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))))

variable {A} {N : finite_strict_complete_distance.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N} (h : A.transfer_structure_data N f b)

def transfer_structure_data.make_instance : admissible_structure_entropy_decomposition_determinant K' where
  M := N
  mass := by rw [finite_strict_complete_distance.top_val, ← h.top, h.neg_log, ← A.mass, finite_strict_complete_distance.top_val]
  F x := step_function_structure_entropy_decomposition_determinant.ball_map f h.neg_log h.top (A.F x)
  act := b.togroup_action_on_matroid
  log_bound_invariant := b.neg_log
  action_step_commute g x a hx := (h.act g _).trans (congrArg f (A.action_step_commute g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a a' => (h.pair x x' hx hx' a a').trans (e a a')⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, step_function_structure_entropy_decomposition_determinant.projection_smul]
  add I I' x x' hx hx' hd := by rw [A.add I I' x x' hx hx' hd, (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).norm_preserving_implies_add_hom]
  lift ϱ I x hx := by
    rw [A.lift ϱ I x hx, ((h.pair _ x ⟨I, path_2.F_preserves_support le_rfl⟩ ⟨I, hx⟩).B_smul_left h.neg_log h.top ϱ).norm_preserving_implies_add_hom,
      step_function_structure_entropy_decomposition_determinant.projection_smul]
  lift_distance_preserved ϱ I x x' hx hx' := by
    rw [(h.pair _ _ ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩).lift_dist_eq_dist h.neg_log h.top,
      (h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).lift_dist_eq_dist h.neg_log h.top,
      A.lift_distance_preserved ϱ I x x' hx hx']
  power := h.power

end admissible_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
