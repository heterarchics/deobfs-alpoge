module

public import Proofs.admissible_group_action

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace step_function_structure_entropy_decomposition_determinant
variable {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def val_preserves_meet_on_steps (x y : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem val_preserves_meet_on_steps.lift_dist_eq_dist {x y : step_function_structure_entropy_decomposition_determinant L} (h : val_preserves_meet_on_steps f x y) :
    dist (ball_map f boolean_component_weight ht x) (ball_map f boolean_component_weight ht y) = dist x y := by
  have h' : ∀ a b, val (f (y.step a) ⊓ f (x.step b)) = val (y.step a ⊓ x.step b) := fun a b => by
    rw [inf_comm, h b a, inf_comm]
  simp only [dist_integral_formula, cross_rel, valued_lattice.rel, map_step_eq_apply, boolean_component_weight, h _ _, h']

theorem val_preserves_meet_on_steps.norm_preserving_implies_add_hom {x y : step_function_structure_entropy_decomposition_determinant L} (h : val_preserves_meet_on_steps f x y) :
    ball_map f boolean_component_weight ht (x ⊞₂ y) = ball_map f boolean_component_weight ht x ⊞₂ ball_map f boolean_component_weight ht y :=
  dist_preserving_implies_add_hom f boolean_component_weight ht (h.lift_dist_eq_dist boolean_component_weight ht)

include boolean_component_weight ht in
theorem val_preserves_meet_on_steps.subrelation_scalar_mult {x y : step_function_structure_entropy_decomposition_determinant L} (h : val_preserves_meet_on_steps f x y) (t : ℝ≥0) : val_preserves_meet_on_steps f (t • x) y := fun a b => by
  rcases eq_or_ne t 0 with rfl | ne
  · rw [admissible_smul_unfold, scalar_zero_is_constant_zero, const_step_eq_ite]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, boolean_component_weight]
    · rw [map_bot_is_bot_orthogonal_pair_lattice_steps f boolean_component_weight, bot_inf_eq, bot_inf_eq, valued_complete_lattice.val_bot, valued_complete_lattice.val_bot]
  · rw [smul_step_eq_step_div ne, h]
end step_function_structure_entropy_decomposition_determinant

namespace admissible_structure_entropy_decomposition_determinant
variable {K K' : Type} [Field K] [Field K'] (A : admissible_structure_entropy_decomposition_determinant K)

structure transfer_structure_data (N : finite_strict_complete_distance.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N) : Prop where
  log_cubed_bound : ∀ S, finite_strict_complete_distance.log_cubed_bound (f S) = finite_strict_complete_distance.log_cubed_bound S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product → x'.is_admissible_path_admissible_path_inner_product → step_function_structure_entropy_decomposition_determinant.val_preserves_meet_on_steps f (A.F x) (A.F x')
  power : ∀ {m} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ), (∀ i j, (x i j).is_valid_path (c.I j)) →
    finite_strict_complete_distance.log_cubed_bound (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      finite_strict_complete_distance.log_cubed_bound (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i)
        (f ((A.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))))

variable {A} {N : finite_strict_complete_distance.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N} (h : A.transfer_structure_data N f b)

def transfer_structure_data.phi_lattice_hom_def : admissible_structure_entropy_decomposition_determinant K' where
  M := N
  mass := by rw [finite_strict_complete_distance.top_val, ← h.top, h.log_cubed_bound, ← A.mass, finite_strict_complete_distance.top_val]
  F x := step_function_structure_entropy_decomposition_determinant.ball_map f h.log_cubed_bound h.top (A.F x)
  act := b.togroup_action_on_matroid
  log_bound_invariant := b.log_cubed_bound
  action_step_commute g x a hx := (h.act g _).trans (congrArg f (A.action_step_commute g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a a' => (h.pair x x' hx hx' a a').trans (e a a')⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, step_function_structure_entropy_decomposition_determinant.projection_smul]
  add I I' x x' hx hx' hd := by rw [A.add I I' x x' hx hx' hd, (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).norm_preserving_implies_add_hom]
  lift ϱ I x hx := by
    rw [A.lift ϱ I x hx, ((h.pair _ x ⟨I, path_x.F_preserves_support le_rfl⟩ ⟨I, hx⟩).subrelation_scalar_mult h.log_cubed_bound h.top ϱ).norm_preserving_implies_add_hom,
      step_function_structure_entropy_decomposition_determinant.projection_smul]
  lift_distance_preserved ϱ I x x' hx hx' := by
    rw [(h.pair _ _ ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩).lift_dist_eq_dist h.log_cubed_bound h.top,
      (h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).lift_dist_eq_dist h.log_cubed_bound h.top,
      A.lift_distance_preserved ϱ I x x' hx hx']
  power := h.power

end admissible_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
