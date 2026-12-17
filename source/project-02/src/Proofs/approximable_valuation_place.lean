module

public import Proofs.cone_isometry_preserves
import Proofs.module_rank_homomorphism

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R]
def height_function_structure_valuation_module_main_theorems (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι B ∧ valued_lattice.join_meet_val_diff A B < ε}
theorem approximable_family_is_filter (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) : submodule_family_closed R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 ι} :=
  (topology_from_matroid_is_matroid (matroid_structure_entropy_decomposition_determinant_2.matroid_closure_from_family 𝒰)).phi_bot_mem
def mk_valued_from_approximable (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) : matroid_structure_entropy_decomposition_determinant_2.{u} R :=
  matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 ι}) (approximable_family_is_filter M 𝒰)
theorem approximable_valuation_is_baer (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) :
    distance_axioms_entropy_decomposition_determinant (mk_valued_from_approximable M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  rel_composition_is_matroid_morphism (topology_from_matroid_is_matroid (matroid_structure_entropy_decomposition_determinant_2.matroid_closure_from_family 𝒰))
theorem approximable_valuation_is_ring_hom (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) : strict_complete_finite_distance
    (distance_structure_entropy_decomposition_determinant.of_fintype_sum (mk_valued_from_approximable M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (approximable_valuation_is_baer M 𝒰)) :=
  strict_morphism_from_matroid (topology_from_matroid_is_matroid (matroid_structure_entropy_decomposition_determinant_2.matroid_closure_from_family 𝒰)) fun _ _ => (valued_lattice.epsilon_closure_idempotent _).le
def gen (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) : finite_strict_complete_distance.{u} R := finite_strict_complete_distance.of_fintype_sum
  (distance_structure_entropy_decomposition_determinant.of_fintype_sum (mk_valued_from_approximable M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (approximable_valuation_is_baer M 𝒰))
  (approximable_valuation_is_ring_hom M 𝒰)
def gen_inclusion (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2 where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  graded_component_homomorphism_compat _ _ := rfl
  reindex_t_app _ _ := rfl
section Gen
variable {M : finite_strict_complete_distance.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem identity_hom_is_admissible : preserves_length (M.gen_inclusion 𝒰) := fun _ _ _ => rfl
theorem admissible_implies_in_generated_family {A : M.Sub ι} (h : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι A) : A ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 ι := valued_lattice.subset_epsilon_closure _ h
theorem range_eq_generated_family : Set.range ((M.gen_inclusion 𝒰).app ι) = M.height_function_structure_valuation_module_main_theorems 𝒰 ι :=
  (topology_from_matroid_is_matroid (matroid_structure_entropy_decomposition_determinant_2.matroid_closure_from_family 𝒰)).range_of_hom_eq_closures
private theorem surjectivity_onto_covering : ∀ U ∈ 𝒰, ∃ V ∈ (M.gen_inclusion 𝒰).app Unit ⁻¹' 𝒰, (M.gen_inclusion 𝒰).app Unit V = U := by
  intro U hU
  obtain ⟨V, rfl⟩ := range_eq_generated_family.ge (admissible_implies_in_generated_family (.gen hU))
  exact ⟨V, hU, rfl⟩
theorem gen_generated_family_is_univ : (M.gen 𝒰).height_function_structure_valuation_module_main_theorems ((M.gen_inclusion 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => by
    obtain ⟨B, hB, d⟩ := range_eq_generated_family.le ⟨A, rfl⟩ ε hε
    obtain ⟨B', hB', rfl⟩ := (M.gen_inclusion 𝒰).every_element_is_word surjectivity_onto_covering hB
    exact ⟨B', hB', by rwa [identity_hom_is_admissible.join_meet_val_diff] at d⟩
theorem height_function_structure_valuation_module_main_theorems.shift_flow_instance : valued_lattice.norm_of_finset (M.height_function_structure_valuation_module_main_theorems 𝒰 ι) ⊆ M.height_function_structure_valuation_module_main_theorems 𝒰 ι := (valued_lattice.epsilon_closure_idempotent _).le
theorem height_function_structure_valuation_module_main_theorems.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.height_function_structure_valuation_module_main_theorems 𝒱 Unit) : M.height_function_structure_valuation_module_main_theorems 𝒰 ι ⊆ M.height_function_structure_valuation_module_main_theorems 𝒱 ι := fun _ hA =>
  height_function_structure_valuation_module_main_theorems.shift_flow_instance fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨B, (topology_from_matroid_is_matroid (matroid_structure_entropy_decomposition_determinant_2.matroid_closure_from_family 𝒱)).generated_from_subset_implies_membership h hB, d⟩
theorem height_function_structure_valuation_module_main_theorems.canonical_choice {N : finite_strict_complete_distance.{u} R} {φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2} (hφ : preserves_length φ) {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.height_function_structure_valuation_module_main_theorems 𝒱 Unit) {A : M.Sub ι} (hA : A ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 ι) : φ.app ι A ∈ N.height_function_structure_valuation_module_main_theorems 𝒱 ι :=
  height_function_structure_valuation_module_main_theorems.mono (𝒰 := φ.app Unit '' 𝒰) (Set.forall_mem_image.2 h) fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨_, φ.product_eval (fun _ hU => .gen (Set.mem_image_of_mem _ hU)) hB, (hφ.join_meet_val_diff A B).trans_lt d⟩
theorem height_function_structure_valuation_module_main_theorems.generated_family_hom_extensionality {N : finite_strict_complete_distance.{u} R} {φ ψ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2} (hφ : preserves_length φ) (hψ : preserves_length ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 ι) : φ.app ι A = ψ.app ι A := by
  refine valued_lattice.eq_of_rel_sum_zero (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valued_lattice.symmetric_rel_nonneg ..))
  obtain ⟨B, hB, d⟩ := hA (ε / 2) (half_pos hε)
  have triangular_map := valued_lattice.triangle_inequality_relation (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.join_meet_val_diff, φ.hom_agree_on_covered h hB, hψ.join_meet_val_diff, valued_lattice.dist_comm_modular_lattice_metric_2 B] at triangular_map
  linarith
theorem range_step_characterization :
    Set.range (cone_maps_to_cone (M.gen_inclusion 𝒰) (identity_hom_is_admissible Unit)) = {y | ∀ a, y.step a ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 Unit} := by
  rw [← range_eq_generated_family]
  exact step_function_structure_entropy_decomposition_determinant.range_char _ (identity_hom_is_admissible Unit) (M.gen_inclusion 𝒰).hom_map_top_hom_submodule_lattice_action_2 (M.gen_inclusion 𝒰).hom_map_inf_hom_submodule_lattice_action_2
theorem group_action_on_matroid.divisor_equiv_exists {G : Type} [Group G] (a : group_action_on_matroid G M) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 Unit) :
    ∃ b : group_action_on_matroid G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.gen_inclusion 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.gen_inclusion 𝒰).app ι A) := by
  let b : G → (M.gen 𝒰).tomatroid_structure_entropy_decomposition_determinant_2.Hom (M.gen 𝒰).tomatroid_structure_entropy_decomposition_determinant_2 := fun g =>
    (topology_from_matroid_is_matroid (matroid_structure_entropy_decomposition_determinant_2.matroid_closure_from_family 𝒰)).lift ((a.hom g).comp (M.gen_inclusion 𝒰)) fun _ _ A =>
      height_function_structure_valuation_module_main_theorems.canonical_choice (a.hom_is_group_hom g) (h g) (range_eq_generated_family.le (Set.mem_range_self A))
  have hb : ∀ g ι [Fintype ι] A,
      (M.gen_inclusion 𝒰).app ι ((b g).app ι A) = (a.hom g).app ι ((M.gen_inclusion 𝒰).app ι A) := fun _ _ _ _ => rfl
  refine ⟨⟨⟨b, fun ι _ A => identity_hom_is_admissible.degree_index_injective ?_, fun g g' ι _ A => identity_hom_is_admissible.degree_index_injective ?_⟩,
    fun g ι _ A => ?_⟩, hb⟩
  · rw [hb, a.one]
  · rw [hb, hb, hb, a.mul]
  · rw [← identity_hom_is_admissible, hb, a.neg_log, identity_hom_is_admissible]
end Gen
theorem chart_morphism_existence {T : Type} (M N : finite_strict_complete_distance.{u} R) (U : Option T → M.Sub Unit) (V : Option T → N.Sub Unit)
    (hU : U none = ⊤) (hV : V none = ⊤) (hgen : ∀ (ι : Type) [Fintype ι], M.height_function_structure_valuation_module_main_theorems (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      neg_log (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun k => t k i) (U (a i))) =
      neg_log (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun k => t k i) (V (a i)))) :
    ∃ φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), neg_log (M := N) (φ.app ι A) = neg_log A :=
  homomorphism_extension_existence hU hV h hgen
theorem hom_extensionality_on_generating_set {M N : finite_strict_complete_distance.{u} R} {𝒰 : Set (M.Sub Unit)} (hgen : ∀ (ι : Type) [Fintype ι], M.height_function_structure_valuation_module_main_theorems 𝒰 ι = Set.univ)
    {φ ψ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2} (hφ : preserves_length φ) (hψ : preserves_length ψ) (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) :
    φ = ψ := matroid_structure_entropy_decomposition_determinant_2.Hom.ext fun ι _ _ => height_function_structure_valuation_module_main_theorems.generated_family_hom_extensionality hφ hψ h (by rw [hgen]; trivial)
theorem exists_action_lift {T G : Type} [Group G] [MulAction G T] (M : finite_strict_complete_distance.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.height_function_structure_valuation_module_main_theorems (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      neg_log (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun k => t k i) ((a i).elim ⊤ U)) =
      neg_log (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : group_action_on_matroid G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have gen : ∀ (ι : Type) [Fintype ι], M.height_function_structure_valuation_module_main_theorems (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (height_function_structure_valuation_module_main_theorems.mono (Set.range_subset_iff.2 fun j =>
      admissible_implies_in_generated_family (.gen ⟨some j, rfl⟩))))
  choose φ hφ step_bound_transfer using fun g : G => chart_morphism_existence M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j))
    rfl rfl gen (h g)
  have app : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hφ g (some j)
  have one : φ 1 = matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance _ := hom_extensionality_on_generating_set hgen (step_bound_transfer 1) (preserves_length.to_nnreal_instance M)
    (Set.forall_mem_range.2 fun j => by rw [app, one_smul, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_id_app])
  have mul : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    hom_extensionality_on_generating_set hgen (step_bound_transfer _) (preserves_length.comp (step_bound_transfer g') (step_bound_transfer g))
      (Set.forall_mem_range.2 fun j => by rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_comp_app_hom_submodule_lattice_action_2, app, app, app, mul_smul])
  exact ⟨⟨⟨φ, fun _ _ _ => by rw [one, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_id_app], fun _ _ _ _ _ => by rw [mul, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_comp_app_hom_submodule_lattice_action_2]⟩, step_bound_transfer⟩, app⟩
end finite_strict_complete_distance

end entropy_decomposition_determinant
