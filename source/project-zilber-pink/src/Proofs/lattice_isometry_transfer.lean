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
theorem val_preserves_meet_on_steps.dist_low_eq_up {x y : step_function_structure_entropy_decomposition_determinant L} (h : val_preserves_meet_on_steps f x y) :
    dist (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = dist x y := by
  have e : joint_step_measure (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = joint_step_measure x y :=
    joint_measure_uniqueness _ _ fun a b => by
      rw [joint_cdf_quadrant_formula]
      exact (h a b).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [step_function_structure_entropy_decomposition_determinant.integral_distance_squared_formula, step_function_structure_entropy_decomposition_determinant.integral_distance_squared_formula, e])

theorem val_preserves_meet_on_steps.norm_preserving_implies_add_hom {x y : step_function_structure_entropy_decomposition_determinant L} (h : val_preserves_meet_on_steps f x y) :
    map_step_function f boolean_component_weight ht (x ⊞₂ y) = map_step_function f boolean_component_weight ht x ⊞₂ map_step_function f boolean_component_weight ht y :=
  dist_eq_implies_midpoint f boolean_component_weight ht (h.dist_low_eq_up boolean_component_weight ht)

include boolean_component_weight ht in
theorem val_preserves_meet_on_steps.relation_smul_left {x y : step_function_structure_entropy_decomposition_determinant L} (h : val_preserves_meet_on_steps f x y) (t : ℝ≥0) : val_preserves_meet_on_steps f (t • x) y := by
  intro a b
  rcases eq_or_ne t 0 with rfl | t0
  · simp only [smul_eq_smul_def, scale_step_eq_div, ↓reduceIte, const_step_eq_ite]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, boolean_component_weight]
    · rw [f_maps_bot_to_bot_orthogonal_pair_lattice_steps f boolean_component_weight, bot_inf_eq, bot_inf_eq, valued_complete_lattice.val_bot, valued_complete_lattice.val_bot]
  · rw [smul_step_eq_apply t0]
    exact h _ b
end step_function_structure_entropy_decomposition_determinant

namespace admissible_structure_entropy_decomposition_determinant
variable {K K' : Type} [Field K] [Field K'] (A : admissible_structure_entropy_decomposition_determinant K)

structure transfer_structure_data (N : finite_strict_complete_distance.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N) : Prop where
  theta_log_map : ∀ S, finite_strict_complete_distance.theta_log_map (f S) = finite_strict_complete_distance.theta_log_map S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : path_x pair_index_type_entropy_decomposition_determinant, x.exact_normal_structure → x'.exact_normal_structure → step_function_structure_entropy_decomposition_determinant.val_preserves_meet_on_steps f (A.F x) (A.F x')
  power : ∀ {m} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ), (∀ i j, (x i j).is_valid_path (c.I j)) →
    finite_strict_complete_distance.theta_log_map (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      finite_strict_complete_distance.theta_log_map (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i)
        (f ((A.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))))

variable {A} {N : finite_strict_complete_distance.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N} (h : A.transfer_structure_data N f b)

def transfer_structure_data.main_application_U : admissible_structure_entropy_decomposition_determinant K' where
  M := N
  mass := by
    show finite_strict_complete_distance.theta_log_map (⊤ : N.Sub Unit) = 1
    rw [← h.top, h.theta_log_map]
    exact A.mass
  F x := step_function_structure_entropy_decomposition_determinant.map_step_function f h.theta_log_map h.top (A.F x)
  act := b.togroup_action_on_matroid
  log_bound_invariant := b.theta_log_map
  transfer_map_on_scaled_filtration g x a hx := (h.act g _).trans (congrArg f (A.transfer_map_on_scaled_filtration g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a b => (h.pair x x' hx hx' a b).trans (e a b)⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps]
  add I I' x x' hx hx' hd := by
    rw [A.add I I' x x' hx hx' hd]
    exact (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).norm_preserving_implies_add_hom h.theta_log_map h.top
  lift ϱ I x hx := by
    have k := (h.pair _ x ⟨I, path_x.map_F_preserves_support le_rfl⟩ ⟨I, hx⟩).relation_smul_left h.theta_log_map h.top ϱ
    rw [A.lift ϱ I x hx, k.norm_preserving_implies_add_hom h.theta_log_map h.top, step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps]
  lift_distance_isometry ϱ I x x' hx hx' :=
    ((h.pair _ _ ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).dist_low_eq_up h.theta_log_map h.top).trans
      ((A.lift_distance_isometry ϱ I x x' hx hx').trans ((h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).dist_low_eq_up h.theta_log_map h.top).symm)
  power := h.power

end admissible_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
