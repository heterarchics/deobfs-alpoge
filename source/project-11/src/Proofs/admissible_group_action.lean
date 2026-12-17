module

public import Proofs.mass_distribution_step_fn
public import Proofs.empty_module_12
public import Proofs.matroid_closure_system_2
public import Proofs.empty_module_2
public import Proofs.fixed_points_projection
import Proofs.isometry_lift_additivity
import Proofs.disjoint_renaming_invariance
import Proofs.orthogonal_pair_projection
import Proofs.modular_lattice_step_metric

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

structure admissible_structure_entropy_decomposition_determinant (K : Type) [Field K] where
  M : finite_strict_complete_distance.{0} K
  mass : M.top_val = 1
  F : path_x pair_index_type_entropy_decomposition_determinant → M.F
  act : matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) M.tomatroid_structure_entropy_decomposition_determinant_2
  log_bound_invariant : ∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := M) ((act.hom g).app ι S) = finite_strict_complete_distance.log_cubed_bound S
  action_step_commute : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : path_x pair_index_type_entropy_decomposition_determinant) a, x.is_admissible_path_admissible_path_inner_product → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : intersection_formula path_x.is_admissible_path_admissible_path_inner_product F
  normal : ∀ x x' : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product → x'.is_admissible_path_admissible_path_inner_product → ∃ p q r, ∀ a b,
    finite_strict_complete_distance.log_cubed_bound (M := M) ((F x).step a ⊓ (F x').step b) = bivariate_gaussian_probability p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : path_x pair_index_type_entropy_decomposition_determinant), ξ ≠ 0 → x.is_admissible_path_admissible_path_inner_product → F (x.loc_scale ξ) = ξ • F x
  add : ∀ I I' (x x' : path_x pair_index_type_entropy_decomposition_determinant), x.is_valid_path I → x'.is_valid_path I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : path_x pair_index_type_entropy_decomposition_determinant), x.is_valid_path I → F (x.lift ϱ I) = (ϱ • F (path_x.F (setoid_ker_on_subset I))) ⊞₂ F x
  lift_distance_preserved : ∀ (ϱ : ℝ≥0) I (x x' : path_x pair_index_type_entropy_decomposition_determinant), x.is_valid_path I → x'.is_valid_path I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ), (∀ i j, (x i j).is_valid_path (c.I j)) →
    finite_strict_complete_distance.log_cubed_bound (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      finite_strict_complete_distance.log_cubed_bound (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i)
        ((F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i)))

namespace admissible_structure_entropy_decomposition_determinant
variable {K : Type} [Field K] (A : admissible_structure_entropy_decomposition_determinant K)
def map_scalar_mult (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : A.M.F := finite_strict_complete_distance.cone_maps_to_cone (A.act.hom g) (A.log_bound_invariant g Unit) y
theorem admissible_smul_step_commutes (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (a : ℝ) : (A.map_scalar_mult g y).step a = (A.act.hom g).app Unit (y.step a) := rfl
theorem one_smul_2 (y : A.M.F) : A.map_scalar_mult 1 y = y := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => A.act.one Unit _)
theorem mul_smul_2 (g h : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : A.map_scalar_mult (g * h) y = A.map_scalar_mult g (A.map_scalar_mult h y) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) A.M.F where
  smul := A.map_scalar_mult
  one_smul := A.one_smul_2
  mul_smul := A.mul_smul_2
theorem admissible_smul_unfold (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : g • y = A.map_scalar_mult g y := rfl
theorem action_isometry_admissible_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : Isometry (A.map_scalar_mult g) := finite_strict_complete_distance.isometry_is_isometry _ _
instance : IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) A.M.F := ⟨A.action_isometry_admissible_group_action⟩
theorem action_commutes_with_embedding_admissible_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : A.map_scalar_mult g (A.F x) = A.F (x.move g.1) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => A.action_step_commute g x a h)
theorem action_fixes_zero (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : A.map_scalar_mult g 0 = 0 := finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation _ _
theorem action_preserves_addition_admissible_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y z : A.M.F) : A.map_scalar_mult g (y ⊞₂ z) = A.map_scalar_mult g y ⊞₂ A.map_scalar_mult g z :=
  finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation _ _ y z
theorem action_commutes_with_smul (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (ξ : ℝ≥0) (y : A.M.F) : A.map_scalar_mult g (ξ • y) = ξ • A.map_scalar_mult g y :=
  finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation _ _ ξ y
theorem action_commutes_with_translation (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (c : ℝ) : A.map_scalar_mult g (y.bounded_shift c) = (A.map_scalar_mult g y).bounded_shift c := rfl
theorem action_preserves_admissible_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : (A.map_scalar_mult g y).step_mean = y.step_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, map_scalar_mult, finite_strict_complete_distance.map_preserves_first_component, step_function_structure_entropy_decomposition_determinant.step_mean]
theorem action_preserves_distance_admissible_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y z : A.M.F) : inner_product_form (A.map_scalar_mult g y) (A.map_scalar_mult g z) = inner_product_form y z := finite_strict_complete_distance.isometry_preserves_distance_matroid_filtration_valuation _ _ y z
def step_family : Set (A.M.Sub Unit) := {U | ∃ x a, path_x.is_admissible_path_admissible_path_inner_product x ∧ U = (A.F x).step a}
def sub_module_closure_inductive {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive A.step_family ι S
theorem B_F_zero : A.F path_x.zero_2 = 0 := (intersection_formula.isometry_embedding_properties_entropy_decomposition_determinant_2 A.mass is_closed_entropy_decomposition_determinant_3 A.chain).1
theorem top_in_step_set : ⊤ ∈ A.step_family :=
  ⟨.zero_2, 0, is_closed_entropy_decomposition_determinant_3.zero, by rw [A.B_F_zero, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, ite_eq_left le_rfl]⟩
theorem bot_in_step_set : ⊥ ∈ A.step_family :=
  ⟨.zero_2, 1, is_closed_entropy_decomposition_determinant_3.zero, by rw [A.B_F_zero, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, ite_eq_right one_pos.not_ge]⟩
theorem sub_module_closure_inductive.base_tag_true {A : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    A.sub_module_closure_inductive ((A.act.hom g).app ι S) :=
  (A.act.hom g).product_eval (𝒰 := A.step_family) (𝒱 := A.step_family)
    (fun _ ⟨x, a, hx, e⟩ => .gen ⟨_, a, hx.move g.2, e ▸ A.action_step_commute g x a hx⟩) h
theorem f_d_valuation_zero {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : (A.F x).step_mean = 0 ∧ norm_from_origin (A.F x) = x.norm :=
  have facts := (intersection_formula.isometry_embedding_properties_entropy_decomposition_determinant_2 A.mass is_closed_entropy_decomposition_determinant_3 A.chain).2.1 x h
  ⟨facts.1, facts.2.1⟩
theorem step_norm_identity {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) (b : ℝ) : finite_strict_complete_distance.log_cubed_bound ((A.F x).step b) = gaussian_tail_probability_entropy_decomposition_determinant x.norm b :=
  ((intersection_formula.isometry_embedding_properties_entropy_decomposition_determinant_2 A.mass is_closed_entropy_decomposition_determinant_3 A.chain).2.1 x h).2.2.1 b
theorem inner_product_on_same_support {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : path_x.comparable_admissible_path_inner_product I x x') :
    inner_product_form (A.F x) (A.F x') = path_x.step_repr_inner_product_formula I x x' :=
  ((intersection_formula.isometry_embedding_properties_entropy_decomposition_determinant_2 A.mass is_closed_entropy_decomposition_determinant_3 A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem inner_product_disjoint_support_zero {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (h' : x'.is_valid_path I')
    (hd : Disjoint I I') : inner_product_form (A.F x) (A.F x') = 0 := by
  have sum := norm_add_sq_x (A.F x) (A.F x')
  rw [← A.add I I' x x' h h' hd, (A.f_d_valuation_zero ⟨_, h.add h' hd⟩).2, (A.f_d_valuation_zero ⟨I, h⟩).2, (A.f_d_valuation_zero ⟨I', h'⟩).2,
    path_x.norm_add_disjoint_pythagorean h h' hd] at sum
  linarith
theorem basis_element_orthogonality (I : Finset pair_index_type_entropy_decomposition_determinant) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (A.F (path_x.F (setoid_ker_on_subset I))) (A.F (path_x.transcendence_degree ⊤ I)) := by
  have lift := A.lift 1 I _ (path_x.renaming_preserves_support_admissible_path_inner_product le_top)
  rw [NNReal.coe_one, path_x.lift_one_top_eq_zero, A.B_F_zero, one_smul] at lift
  exact lift.symm
theorem add_orthogonality_decomposition {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (h' : x'.is_valid_path I')
    (hd : Disjoint I I') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (A.F (path_x.F (setoid_ker_on_subset I))) (A.F (path_x.transcendence_degree ⊤ I)) (A.F (x.add x')) := by
  have top : (path_x.F (setoid_ker_on_subset I)).is_valid_path I := path_x.F_preserves_support le_rfl
  have top' : (path_x.transcendence_degree ⊤ I).is_valid_path I := path_x.renaming_preserves_support_admissible_path_inner_product le_top
  have chain := (h.lift_self_relation_and_properties le_rfl le_rfl).2
  rw [h.lift_zero_eq_self] at chain
  have par : sieve_parameter_conditions (A.F (path_x.F (setoid_ker_on_subset I))) (A.F (path_x.transcendence_degree ⊤ I)) (A.F x) := by
    rw [sieve_parameter_conditions, A.inner_product_on_same_support chain.1, A.inner_product_on_same_support chain.2, path_x.inner_symmetric I x (.transcendence_degree ⊤ I), path_x.inner_top_lift_negation h,
      path_x.inner_symmetric I x, add_neg_cancel]
  have par' : sieve_parameter_conditions (A.F (path_x.F (setoid_ker_on_subset I))) (A.F (path_x.transcendence_degree ⊤ I)) (A.F x') := by
    rw [sieve_parameter_conditions, A.inner_product_disjoint_support_zero h' top hd.symm, A.inner_product_disjoint_support_zero h' top' hd.symm, add_zero]
  rw [(A.basis_element_orthogonality I).mirror_eq_alternate_char, A.add I I' x x' h h' hd]
  exact par.box (A.basis_element_orthogonality I) par'
private theorem squared_norm_of_F_Y {I : Finset pair_index_type_entropy_decomposition_determinant} {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) : norm_from_origin (A.F (path_x.F Y)) ^ 2 = entropy_entropy_decomposition_determinant I Y := by
  rw [(A.f_d_valuation_zero ⟨I, path_x.F_preserves_support h⟩).2, (path_x.F_preserves_support h).norm_sq_eq_inner_admissible_path_inner_product, (path_x.inner_monotone_and_decomposition h le_rfl).2]
private theorem dist_squared_between_F_Y {I : Finset pair_index_type_entropy_decomposition_determinant} {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) (le : Y ≤ Y') :
    dist (A.F (path_x.F Y)) (A.F (path_x.F Y')) ^ 2 = entropy_entropy_decomposition_determinant I Y - entropy_entropy_decomposition_determinant I Y' := by
  rw [dist_sq_formula_geodesic_square_embedding, A.squared_norm_of_F_Y h, A.squared_norm_of_F_Y (h.trans le), A.inner_product_on_same_support (path_x.inner_monotone_and_decomposition h le).1,
    (path_x.inner_monotone_and_decomposition h le).2]
  ring
private theorem orthogonality_from_additive_energy {I : Finset pair_index_type_entropy_decomposition_determinant} {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) (h' : Y'.is_pull_family I)
    (e : entropy_entropy_decomposition_determinant I (Y ⊓ Y') = entropy_entropy_decomposition_determinant I Y + entropy_entropy_decomposition_determinant I Y') : inner_product_form (A.F (path_x.F Y)) (A.F (path_x.F Y')) = 0 := by
  obtain ⟨g, I', hd, keep, on⟩ := renaming_invariance_probability.exists_disjoint_renaming_for_meet h h' e
  rw [← A.action_preserves_distance_admissible_group_action g, A.action_commutes_with_embedding_admissible_group_action g ⟨I, path_x.F_preserves_support h⟩, A.action_commutes_with_embedding_admissible_group_action g ⟨I, path_x.F_preserves_support h'⟩, path_x.move_f_eq_smul, path_x.move_f_eq_smul, keep,
    A.inner_product_disjoint_support_zero (path_x.F_preserves_support h) (path_x.F_preserves_support on) hd]
theorem dist_bound_via_meet {I : Finset pair_index_type_entropy_decomposition_determinant} {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) (h' : Y'.is_pull_family I) :
    dist (A.F (path_x.F Y)) (A.F (path_x.F Y')) ≤
      √(entropy_entropy_decomposition_determinant I (Y ⊓ Y') - entropy_entropy_decomposition_determinant I Y') + √(entropy_entropy_decomposition_determinant I (Y ⊓ Y') - entropy_entropy_decomposition_determinant I Y) := by
  rw [← A.dist_squared_between_F_Y (le_inf h h') inf_le_left, ← A.dist_squared_between_F_Y (le_inf h h') inf_le_right,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm]
  exact dist_triangle_left _ _ _
theorem dist_squared_formula_special_case {I : Finset pair_index_type_entropy_decomposition_determinant} {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) (h' : Y'.is_pull_family I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ entropy_entropy_decomposition_determinant I (Y ⊓ Y') = entropy_entropy_decomposition_determinant I Y + entropy_entropy_decomposition_determinant I Y') :
    dist (A.F (path_x.F Y)) (A.F (path_x.F Y')) ^ 2 = 2 * entropy_entropy_decomposition_determinant I (Y ⊓ Y') - entropy_entropy_decomposition_determinant I Y - entropy_entropy_decomposition_determinant I Y' := by
  rcases hc with le | ge | e
  · rw [A.dist_squared_between_F_Y h le, inf_eq_left.2 le]
    ring
  · rw [dist_comm, A.dist_squared_between_F_Y h' ge, inf_eq_right.2 ge]
    ring
  · rw [dist_sq_formula_geodesic_square_embedding, A.squared_norm_of_F_Y h, A.squared_norm_of_F_Y h', A.orthogonality_from_additive_energy h h' e, e]
    ring
private def finite_support_condition (I : Finset pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) ι S
private theorem finite_support_condition.mono {A : admissible_structure_entropy_decomposition_determinant K} {I J : Finset pair_index_type_entropy_decomposition_determinant} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.finite_support_condition I S) (le : I ⊆ J) : A.finite_support_condition J S :=
  matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.mono (𝒰 := step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) (𝒱 := step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.support_monotone_admissible_path_inner_product le, e⟩) h
private theorem sub_module_closure_inductive.implies_exists {A : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    ∃ I, A.finite_support_condition I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, A.finite_support_condition I S) → (∃ I, A.finite_support_condition I T) →
      ∃ I, A.finite_support_condition I S ∧ A.finite_support_condition I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
private theorem exists_periodic_extremal_path (prod : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (feasible_set_def : ∀ a, A.sub_module_closure_inductive (y.step a)) (mean : y.step_mean = 0) : ∃ g, dist y (A.map_scalar_mult g y) ^ 2 = 2 * norm_from_origin y ^ 2 := by
  choose! J left_kernel_of_one_minus_eps using fun (S : A.M.Sub Unit) (hS : A.sub_module_closure_inductive S) => hS.implies_exists
  obtain ⟨I', g, hd, -, h_setoid_ker, character_orthogonality_2⟩ := renaming_invariance_probability.exists_disjoint_renaming_extension (fin.toFinset.biUnion J)
  have on : ∀ a, A.finite_support_condition (fin.toFinset.biUnion J) (y.step a) := fun a =>
    (left_kernel_of_one_minus_eps _ (feasible_set_def a)).mono (Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩))
  have h_valid_index : ∀ a, A.finite_support_condition I' ((A.map_scalar_mult g y).step a) := fun a =>
    (A.act.hom g).product_eval (𝒰 := step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move h_setoid_ker character_orthogonality_2, e ▸ A.action_step_commute g x b hx⟩) (on a)
  have zero : ∀ I a, A.finite_support_condition I ((0 : A.M.F).step a) := fun I a => by
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    split_ifs
    exacts [matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top _, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _]
  have tail_span := finite_strict_complete_distance.Indep.indep_distance_pythagorean (prod.indep_pair_indep hd) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) A.mass on (zero _)
    (zero _) h_valid_index (mean.trans step_function_structure_entropy_decomposition_determinant.mass_zero.symm)
  rw [infop_zero_right, midpoint_zero_left, dist_comm 0, ← norm_from_origin, ← norm_from_origin, ← inner_self_eq_norm_sq_normed_cone_structure_2 (A.map_scalar_mult g y), A.action_preserves_distance_admissible_group_action, inner_self_eq_norm_sq_normed_cone_structure_2] at tail_span
  exact ⟨g, tail_span.trans (two_mul _).symm⟩
theorem invariant_element_is_zero (prod : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.sub_module_closure_inductive S' ∧ valued_lattice.join_meet_val_diff S S' < ε)
    (y : A.M.F) (h : ∀ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, A.map_scalar_mult g y = y) : y.shift_by_neg_mean = 0 := by
  have mass : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.mass
  have fix : ∀ g, A.map_scalar_mult g y.shift_by_neg_mean = y.shift_by_neg_mean := fun g => by rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, A.action_commutes_with_translation, h]
  refine norm_eq_zero_iff_normed_cone_structure.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg_normed_cone_structure_2 _))
  obtain ⟨z, of_target, fin, feasible_set_def⟩ := Metric.dense_iff.1 (step_function_structure_entropy_decomposition_determinant.finite_range_in_dense_set_is_dense (𝒟 := {S | matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive A.step_family Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) dense) y (ε / 3) (by positivity)
  have valuation_inequality_via_constant_substitution : dist z.shift_by_neg_mean y.shift_by_neg_mean ≤ ε / 3 := (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance mass z y).trans (Metric.mem_ball.1 of_target).le
  obtain ⟨g, tail_span⟩ := A.exists_periodic_extremal_path prod (y := z.shift_by_neg_mean) (fin.subset fun _ ⟨_, e⟩ => ⟨_, e⟩)
    (fun _ => feasible_set_def _) (step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps mass z)
  have close : dist z.shift_by_neg_mean (A.map_scalar_mult g z.shift_by_neg_mean) ≤ 2 * (ε / 3) := by
    have normalized_aeval : dist (A.map_scalar_mult g z.shift_by_neg_mean) y.shift_by_neg_mean = dist z.shift_by_neg_mean y.shift_by_neg_mean := by rw [← (A.action_isometry_admissible_group_action g).dist_eq z.shift_by_neg_mean, fix]
    linarith [dist_triangle_right z.shift_by_neg_mean (A.map_scalar_mult g z.shift_by_neg_mean) y.shift_by_neg_mean]
  have small : norm_from_origin z.shift_by_neg_mean ≤ dist z.shift_by_neg_mean (A.map_scalar_mult g z.shift_by_neg_mean) :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (norm_from_origin z.shift_by_neg_mean)]) dist_nonneg).2
  have good_element_of_construction := dist_triangle_left y.shift_by_neg_mean 0 z.shift_by_neg_mean
  simp only [norm_from_origin] at small ⊢
  linarith
end admissible_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
