module
public import Proofs.mass_distribution_step_fn
public import Proofs.empty_module_11
public import Proofs.matroid_sublattice_closure
public import Proofs.empty_module_4
public import Proofs.fixed_points_convexity
import Proofs.isometric_embedding_lift
import Proofs.probability_rename_factorization
import Proofs.projection_orth_decomp
import Proofs.step_function_lattice_metric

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
  act : matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) M.tomatroid_structure_entropy_decomposition_determinant_4
  log_bound_invariant : ∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.is_pow_of_succ (M := M) ((act.hom g).app ι S) = finite_strict_complete_distance.is_pow_of_succ S
  morphism_act_step_compat : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : path_x pair_index_type_entropy_decomposition_determinant) a, x.is_admissible_path_admissible_path_inner_product → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : intersection_formula path_x.is_admissible_path_admissible_path_inner_product F
  normal : ∀ x x' : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product → x'.is_admissible_path_admissible_path_inner_product → ∃ p q r, ∀ a b,
    finite_strict_complete_distance.is_pow_of_succ (M := M) ((F x).step a ⊓ (F x').step b) = bivariate_gaussian_probability p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : path_x pair_index_type_entropy_decomposition_determinant), ξ ≠ 0 → x.is_admissible_path_admissible_path_inner_product → F (x.scaling ξ) = ξ • F x
  add : ∀ I I' (x x' : path_x pair_index_type_entropy_decomposition_determinant), x.is_valid_path I → x'.is_valid_path I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : path_x pair_index_type_entropy_decomposition_determinant), x.is_valid_path I → F (x.lift ϱ I) = (ϱ • F (path_x.F (rescaled_eta I))) ⊞₂ F x
  lift_distance_isometry : ∀ (ϱ : ℝ≥0) I (x x' : path_x pair_index_type_entropy_decomposition_determinant), x.is_valid_path I → x'.is_valid_path I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ), (∀ i j, (x i j).is_valid_path (c.I j)) →
    finite_strict_complete_distance.is_pow_of_succ (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      finite_strict_complete_distance.is_pow_of_succ (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun r => v r i)
        ((F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i)))

namespace admissible_structure_entropy_decomposition_determinant
variable {K : Type} [Field K] (A : admissible_structure_entropy_decomposition_determinant K)
def cyclic_permutation (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : A.M.F := finite_strict_complete_distance.lift_filter_from_submodule (A.act.hom g) (A.log_bound_invariant g Unit) y
theorem step_commutes_with_group_action_admissible_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (a : ℝ) : (A.cyclic_permutation g y).step a = (A.act.hom g).app Unit (y.step a) :=
  rfl
theorem admissible_one_smul (y : A.M.F) : A.cyclic_permutation 1 y = y := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => A.act.one Unit _)
theorem admissible_mul_smul (g h : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : A.cyclic_permutation (g * h) y = A.cyclic_permutation g (A.cyclic_permutation h y) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) A.M.F where
  smul := A.cyclic_permutation
  one_smul := A.admissible_one_smul
  mul_smul := A.admissible_mul_smul
theorem smul_eq_smul_def (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : g • y = A.cyclic_permutation g y := rfl
theorem action_isometry_admissible_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : Isometry (A.cyclic_permutation g) := finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation _ _
instance : IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) A.M.F := ⟨A.action_isometry_admissible_group_action⟩
theorem action_commutes_with_embedding_admissible_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : A.cyclic_permutation g (A.F x) = A.F (x.move g.1) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => A.morphism_act_step_compat g x a h)
theorem action_fixes_zero (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : A.cyclic_permutation g 0 = 0 := finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation _ _
theorem action_preserves_addition_admissible_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y z : A.M.F) : A.cyclic_permutation g (y ⊞₂ z) = A.cyclic_permutation g y ⊞₂ A.cyclic_permutation g z :=
  finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation _ _ y z
theorem action_commutes_with_smul (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (ξ : ℝ≥0) (y : A.M.F) : A.cyclic_permutation g (ξ • y) = ξ • A.cyclic_permutation g y :=
  finite_strict_complete_distance.map_preserves_smul _ _ ξ y
theorem commutes_with_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (c : ℝ) : A.cyclic_permutation g (y.translate_step c) = (A.cyclic_permutation g y).translate_step c :=
  step_function_structure_entropy_decomposition_determinant.ext rfl
theorem invariant_under_group_action_admissible_group_action_2 (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : (A.cyclic_permutation g y).step_mean = y.step_mean := by
  unfold cyclic_permutation finite_strict_complete_distance.lift_filter_from_submodule; exact step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ y
theorem invariant_under_group_action_admissible_group_action_3 (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y z : A.M.F) : inner_product_form (A.cyclic_permutation g y) (A.cyclic_permutation g z) = inner_product_form y z :=
  finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation _ _ y z
def step_family : Set (A.M.Sub Unit) := {U | ∃ x a, path_x.is_admissible_path_admissible_path_inner_product x ∧ U = (A.F x).step a}
def sub_module_closure_inductive {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive A.step_family ι S
theorem B_F_zero_is_zero : A.F path_x.zero_2 = 0 := (intersection_formula.std_consequences A.mass is_entropy_decomposition_determinant_3 A.chain).1
theorem top_in : ⊤ ∈ A.step_family :=
  ⟨_, 0, ⟨∅, path_x.monotone_on_empty⟩, by simp [A.B_F_zero_is_zero, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]⟩
theorem bot_in : ⊥ ∈ A.step_family :=
  ⟨_, 1, ⟨∅, path_x.monotone_on_empty⟩, by simp [A.B_F_zero_is_zero, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]⟩
private theorem hom_preserves_admissible_group_action {𝒰 𝒰' : Set (A.M.Sub Unit)} (φ : A.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom A.M.tomatroid_structure_entropy_decomposition_determinant_4)
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒰')
    {ι : Type} [Fintype ι] {S : A.M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (h _ hU)
  | bot => rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3]; exact .bot _
  | inf _ _ a b => rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3]; exact a.inf b
  | sup _ _ a b => rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_sup_hom_submodule_lattice_action_3]; exact a.sup b
  | map t _ a => rw [matroid_structure_entropy_decomposition_determinant_4.Hom.graded_component_homomorphism_compat]; exact a.map t
  | comap t _ a => rw [matroid_structure_entropy_decomposition_determinant_4.Hom.reindex_t_app]; exact a.comap t
theorem sub_module_closure_inductive.base_tag_true {A : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    A.sub_module_closure_inductive ((A.act.hom g).app ι S) :=
  hom_preserves_admissible_group_action A (𝒰 := A.step_family) (𝒰' := A.step_family) _
    (fun _ ⟨x, a, hx, e⟩ => ⟨_, a, hx.move g.2, by rw [e]; exact A.morphism_act_step_compat g x a hx⟩) h
private abbrev finset_cover (I : Finset pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) ι S
private theorem finset_cover.mono {A : admissible_structure_entropy_decomposition_determinant K} {I J : Finset pair_index_type_entropy_decomposition_determinant} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.finset_cover I S) (le : I ⊆ J) : A.finset_cover J S :=
  hom_preserves_admissible_group_action A (𝒰 := step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) (𝒰' := step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F J) (matroid_structure_entropy_decomposition_determinant_4.Hom.pred_dom_toNNReal _)
     (fun _ ⟨x, a, hx, hxI, e⟩ => ⟨x, a, hx, hxI.support_mono_union le, e⟩) h
private theorem sub_module_closure_inductive.exists_index_set {A : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    ∃ I, A.finset_cover I S := by
  unfold sub_module_closure_inductive at h
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, e⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | sup _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | map t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map t a⟩
  | comap t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap t a⟩
theorem F_d_vanishes {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : (A.F x).step_mean = 0 ∧ norm_from_origin (A.F x) = x.norm :=
  ((intersection_formula.std_consequences A.mass is_entropy_decomposition_determinant_3 A.chain).2.1 x h).imp_right And.left
theorem step_norm_identity {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) (b : ℝ) : finite_strict_complete_distance.is_pow_of_succ ((A.F x).step b) = gaussian_tail_probability_entropy_decomposition_determinant x.norm b :=
  ((intersection_formula.std_consequences A.mass is_entropy_decomposition_determinant_3 A.chain).2.1 x h).2.2.1 b
theorem inner_product_on_same_support {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : path_x.comparable_admissible_path_inner_product I x x') :
    inner_product_form (A.F x) (A.F x') = path_x.pairing_formula_via_coefficients I x x' :=
  ((intersection_formula.std_consequences A.mass is_entropy_decomposition_determinant_3 A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem F_orthogonal_disjoint_support {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (h' : x'.is_valid_path I')
    (hd : Disjoint I I') : inner_product_form (A.F x) (A.F x') = 0 := by
  have e := congrArg (norm_from_origin · ^ 2) (A.add I I' x x' h h' hd)
  simp only [norm_sq_expansion, (A.F_d_vanishes ⟨_, h.add h' hd⟩).2, (A.F_d_vanishes ⟨I, h⟩).2, (A.F_d_vanishes ⟨I', h'⟩).2,
    path_x.norm_sq_add_disjoint h h' hd] at e
  linarith
theorem F_partition_orthogonality (I : Finset pair_index_type_entropy_decomposition_determinant) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (A.F (path_x.F (rescaled_eta I))) (A.F (path_x.transcendence_degree ⊤ I)) := by
  have e := A.lift 1 I _ (path_x.map_preserves_support_admissible_path_inner_product le_top)
  rw [NNReal.coe_one, path_x.lift_one_top, A.B_F_zero_is_zero, one_smul] at e
  exact e.symm
theorem F_triple_orthogonality {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (h' : x'.is_valid_path I')
    (hd : Disjoint I I') : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (A.F (path_x.F (rescaled_eta I))) (A.F (path_x.transcendence_degree ⊤ I)) (A.F (x.add x')) := by
  rw [(A.F_partition_orthogonality I).witness_equivalence_under_condition, A.add I I' x x' h h' hd]
  have c := h.lift_properties (ϱ := 0) (bound_2 := 0) le_rfl le_rfl
  rw [h.lift_zero_x] at c
  refine valid_params_probabilistic_independence_bounds.box (A.F_partition_orthogonality I) ?_ ?_
  · show inner_product_form _ _ + inner_product_form _ _ = 0
    rw [A.inner_product_on_same_support c.2.1, A.inner_product_on_same_support c.2.2, path_x.symmetry_admissible_path_inner_product I x, path_x.symmetry_admissible_path_inner_product I x,
      path_x.top_negation h, add_neg_cancel]
  · show inner_product_form _ _ + inner_product_form _ _ = 0
    rw [A.F_orthogonal_disjoint_support h' c.2.1.2.1 hd.symm, A.F_orthogonal_disjoint_support h' c.2.2.2.1 hd.symm, add_zero]
private theorem dist_sq_energy_difference {I : Finset pair_index_type_entropy_decomposition_determinant} {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) (le : Y ≤ Y') :
    dist (A.F (path_x.F Y)) (A.F (path_x.F Y')) ^ 2 = main_entropy_bound_existence I Y - main_entropy_bound_existence I Y' := by
  have c := path_x.F_monotonicity h le
  have c₁ := path_x.F_monotonicity h le_rfl
  have c₂ := path_x.F_monotonicity (h.trans le) le_rfl
  rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, A.inner_product_on_same_support c.1, A.inner_product_on_same_support c₁.1, A.inner_product_on_same_support c₂.1, c.2, c₁.2, c₂.2]
  ring
private theorem F_orthogonal_energy_additive {I : Finset pair_index_type_entropy_decomposition_determinant} {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) (h' : Y'.is_pull_family I)
    (e : main_entropy_bound_existence I (Y ⊓ Y') = main_entropy_bound_existence I Y + main_entropy_bound_existence I Y') : inner_product_form (A.F (path_x.F Y)) (A.F (path_x.F Y')) = 0 := by
  obtain ⟨k, I', hd, e, on⟩ := renaming_invariance_probability.additive_measure_split_exists_shift h h' e
  rw [← A.invariant_under_group_action_admissible_group_action_3 k, A.action_commutes_with_embedding_admissible_group_action k ⟨I, path_x.map_F_preserves_support h⟩, A.action_commutes_with_embedding_admissible_group_action k ⟨I, path_x.map_F_preserves_support h'⟩, path_x.move_F_action, path_x.move_F_action, e]
  exact A.F_orthogonal_disjoint_support (path_x.map_F_preserves_support h) (path_x.map_F_preserves_support on) hd
theorem dist_bound_energy_triangle {I : Finset pair_index_type_entropy_decomposition_determinant} {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) (h' : Y'.is_pull_family I) :
    dist (A.F (path_x.F Y)) (A.F (path_x.F Y')) ≤
      √(main_entropy_bound_existence I (Y ⊓ Y') - main_entropy_bound_existence I Y') + √(main_entropy_bound_existence I (Y ⊓ Y') - main_entropy_bound_existence I Y) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (Y ⊓ Y').is_pull_family I := le_inf h h'
  calc _ ≤ dist (A.F (path_x.F (Y ⊓ Y'))) (A.F (path_x.F Y)) +
        dist (A.F (path_x.F (Y ⊓ Y'))) (A.F (path_x.F Y')) := dist_triangle_left _ _ _
    _ = _ := by
      rw [← A.dist_sq_energy_difference one_point_weighted_sum_probabilistic_independence_bounds inf_le_left, ← A.dist_sq_energy_difference one_point_weighted_sum_probabilistic_independence_bounds inf_le_right, Real.sqrt_sq dist_nonneg,
        Real.sqrt_sq dist_nonneg, add_comm]
theorem dist_sq_explicit_formula {I : Finset pair_index_type_entropy_decomposition_determinant} {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) (h' : Y'.is_pull_family I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ main_entropy_bound_existence I (Y ⊓ Y') = main_entropy_bound_existence I Y + main_entropy_bound_existence I Y') :
    dist (A.F (path_x.F Y)) (A.F (path_x.F Y')) ^ 2 = 2 * main_entropy_bound_existence I (Y ⊓ Y') - main_entropy_bound_existence I Y - main_entropy_bound_existence I Y' := by
  rcases hc with le | le | e
  · rw [inf_eq_left.2 le, A.dist_sq_energy_difference h le]; ring
  · rw [inf_eq_right.2 le, dist_comm, A.dist_sq_energy_difference h' le]; ring
  · rw [dist_sq_expansion_normed_cone_structure, A.F_orthogonal_energy_additive h h' e, e, (A.F_d_vanishes ⟨I, path_x.map_F_preserves_support h⟩).2,
      (A.F_d_vanishes ⟨I, path_x.map_F_preserves_support h'⟩).2, (path_x.map_F_preserves_support h).norm_sq_eq_inner_self_admissible_path_inner_product,
      (path_x.map_F_preserves_support h').norm_sq_eq_inner_self_admissible_path_inner_product, (path_x.F_monotonicity h le_rfl).2, (path_x.F_monotonicity h' le_rfl).2]
    ring
private theorem exists_new_index_pair (prod : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (feasible_set_def : ∀ a, A.sub_module_closure_inductive (y.step a)) (mean : y.step_mean = 0) : ∃ g, dist y (A.cyclic_permutation g y) ^ 2 = 2 * norm_from_origin y ^ 2 := by
  have : ∀ U : Set.range y.step, ∃ I, A.finset_cover I U.1 := fun ⟨_, a, e⟩ => by subst e; exact (feasible_set_def a).exists_index_set
  choose J left_kernel_of_one_minus_eps using this
  have := fin.fintype
  obtain ⟨I', g, hd, -, h₁, h₂⟩ := renaming_invariance_probability.disjoint_rename_move (Finset.univ.sup J)
  have hy (a : ℝ) : A.finset_cover (Finset.univ.sup J) (y.step a) :=
    (left_kernel_of_one_minus_eps ⟨_, a, rfl⟩).mono (Finset.le_sup (Finset.mem_univ _))
  have zero (I : Finset pair_index_type_entropy_decomposition_determinant) (a : ℝ) : A.finset_cover I ((0 : A.M.F).step a) := by
    rw [← A.B_F_zero_is_zero]; exact .gen ⟨_, a, ⟨∅, path_x.monotone_on_empty⟩, path_x.monotone_on_empty, rfl⟩
  have hz' (a : ℝ) : A.finset_cover I' ((A.cyclic_permutation g y).step a) :=
    A.hom_preserves_admissible_group_action (𝒰 := step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F (Finset.univ.sup J)) (𝒰' := step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I') (A.act.hom g)
      (fun _ ⟨x, b, hx, hxI, e⟩ => ⟨_, b, hx.move g.2, hxI.move h₁ h₂,
      by rw [e]; exact A.morphism_act_step_compat g x b hx⟩) (hy a)
  have := finite_strict_complete_distance.Indep.indep_dist_pythagorean (z := 0) (y' := 0) (product_multiplicativity_entropy_decomposition_determinant.indep_2 prod hd) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _)
    (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) A.mass hy (zero _) (zero _) hz' (by rw [mean, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero])
  rw [op_zero_right, midpoint_zero_left] at this
  refine ⟨g, this.trans ?_⟩
  have e : dist 0 (A.cyclic_permutation g y) = norm_from_origin y := by rw [dist_comm, ← A.action_fixes_zero g]; exact (A.action_isometry_admissible_group_action g).dist_eq y 0
  rw [e]; show norm_from_origin y ^ 2 + norm_from_origin y ^ 2 = _; ring
theorem invariant_element_is_zero (prod : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.sub_module_closure_inductive S' ∧ valued_lattice.D1_lt_d S S' < ε)
    (y : A.M.F) (h : ∀ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, A.cyclic_permutation g y = y) : y.is_rat_of = 0 := by
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.mass
  have fix (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : A.cyclic_permutation g y.is_rat_of = y.is_rat_of := by
    show A.cyclic_permutation g (y.translate_step _) = y.translate_step _; rw [commutes_with_group_action, h]
  have D := step_function_structure_entropy_decomposition_determinant.finite_step_dense_sublattice_is_dense (𝒟 := {S | A.sub_module_closure_inductive S}) (.gen A.top_in) (.bot _) (fun _ a _ b => a.sup b) dense
  have key (ε : ℝ) (hε : 0 < ε) : norm_from_origin y.is_rat_of < 3 * ε := by
    obtain ⟨z, hz, fin, feasible_set_def⟩ := Metric.dense_iff.1 D y ε hε
    obtain ⟨g, hg⟩ := A.exists_new_index_pair (y := z.is_rat_of) prod
      (fin.subset (Set.range_subset_iff.2 fun a => Set.mem_range_self _)) (fun a => feasible_set_def _) (step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm z)
    have d : dist z.is_rat_of y.is_rat_of < ε := (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm z y).trans_lt hz
    have e := (A.action_isometry_admissible_group_action g).dist_eq y.is_rat_of z.is_rat_of
    rw [fix] at e
    have t := dist_triangle z.is_rat_of y.is_rat_of (A.cyclic_permutation g z.is_rat_of)
    have t' := dist_triangle y.is_rat_of z.is_rat_of 0
    have n : norm_from_origin z.is_rat_of ≤ 2 * dist z.is_rat_of y.is_rat_of := by
      nlinarith [dist_nonneg (x := z.is_rat_of) (y := A.cyclic_permutation g z.is_rat_of), dist_comm y.is_rat_of z.is_rat_of,
        dist_nonneg (x := z.is_rat_of) (y := 0)]
    linarith [dist_comm y.is_rat_of z.is_rat_of, (show dist z.is_rat_of 0 = norm_from_origin z.is_rat_of from rfl),
      (show dist y.is_rat_of 0 = norm_from_origin y.is_rat_of from rfl)]
  refine norm_eq_zero_iff_normed_cone_structure.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg)
  linarith [key (ε / 3) (by positivity)]
end admissible_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
