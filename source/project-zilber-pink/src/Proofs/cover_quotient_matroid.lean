module

public import Proofs.cone_isometry_preservation
import Proofs.kernel_rank_homomorphism_extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R]
def compatible_subring_structure (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι B ∧ valued_lattice.D1_lt_d A B < ε}

private theorem cover_family_is_cover (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) :
    matroid_structure_entropy_decomposition_determinant_4.matroid_closure_system_algebraic_endomorphism_submodule (M := M.tomatroid_structure_entropy_decomposition_determinant_4) fun ι _ => M.compatible_subring_structure 𝒰 ι :=
  closure_of_topological_closure_is_closure (matroid_structure_entropy_decomposition_determinant_4.filter_bot_instance 𝒰)

theorem cover_family_satisfies_axiom (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) : DistinguishedSubmoduleSet R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.compatible_subring_structure 𝒰 ι} :=
  (cover_family_is_cover M 𝒰).closure_bot_mem
def cover_as_covered_structure (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) : matroid_structure_entropy_decomposition_determinant_4.{u} R :=
  matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.compatible_subring_structure 𝒰 ι})
    (cover_family_satisfies_axiom M 𝒰)
theorem cover_relation_is_equivalence (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) :
    distance_axioms_entropy_decomposition_determinant (cover_as_covered_structure M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  closure_induced_relation_respects (cover_family_is_cover M 𝒰)
theorem cover_quotient_well_defined (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) : strict_complete_finite_distance
    (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (cover_as_covered_structure M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
      (cover_relation_is_equivalence M 𝒰)) :=
  closure_strict_monotone (cover_family_is_cover M 𝒰) fun _ _ => (valued_lattice.closure_idempotent_modular_lattice_metric _).subset
def gen (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) : finite_strict_complete_distance.{u} R := finite_strict_complete_distance.of_exists_and_bound
  (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (cover_as_covered_structure M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
    (cover_relation_is_equivalence M 𝒰))
  (cover_quotient_well_defined M 𝒰)
def place_hom_to_valuation (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4 where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  eval_map_commutes_group_action_estimates _ _ := rfl
  reindex_t_app _ _ := rfl
section Gen
variable {M : finite_strict_complete_distance.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem app_is_homomorphism : preserves_length (M.place_hom_to_valuation 𝒰) := rel_preserving_implies_embedding fun _ _ _ _ => rfl
theorem cover_membership_implies_cover_op {A : M.Sub ι} (h : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι A) : A ∈ M.compatible_subring_structure 𝒰 ι :=
  valued_lattice.subset_closure_modular_lattice_metric _ h
theorem cover_app_range_eq_cover_op : Set.range ((M.place_hom_to_valuation 𝒰).app ι) = M.compatible_subring_structure 𝒰 ι := (cover_family_is_cover M 𝒰).closure_range_eq_C
private theorem cover_app_unit_surjective_onto_cover :
    ∀ U ∈ 𝒰, ∃ V ∈ (M.place_hom_to_valuation 𝒰).app Unit ⁻¹' 𝒰, (M.place_hom_to_valuation 𝒰).app Unit V = U := fun _ hU =>
  let ⟨V, hV⟩ := cover_app_range_eq_cover_op.symm.subset (cover_membership_implies_cover_op (.gen hU))
  ⟨V, show _ ∈ 𝒰 from hV ▸ hU, hV⟩
theorem gen_cover_at_unit_is_universal : (M.gen 𝒰).compatible_subring_structure ((M.place_hom_to_valuation 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ := by
  refine Set.eq_univ_of_forall fun A ε hε => ?_
  obtain ⟨B, hB, hd⟩ := cover_app_range_eq_cover_op.subset ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := (M.place_hom_to_valuation 𝒰).preimage_of_generated_element cover_app_unit_surjective_onto_cover hB
  exact ⟨B', hB', by rwa [← app_is_homomorphism.D1_lt_d]⟩
theorem compatible_subring_structure.root_map_closed_map : valued_lattice.definable_x (M.compatible_subring_structure 𝒰 ι) ⊆ M.compatible_subring_structure 𝒰 ι := (valued_lattice.closure_idempotent_modular_lattice_metric _).subset

theorem compatible_subring_structure.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.compatible_subring_structure 𝒱 Unit) : M.compatible_subring_structure 𝒰 ι ⊆ M.compatible_subring_structure 𝒱 ι :=
  fun _ hA => compatible_subring_structure.root_map_closed_map fun ε hε =>
    let ⟨B, hB, hd⟩ := hA ε hε; ⟨B, (cover_family_is_cover M 𝒱).closure_of_subset_C h hB, hd⟩
theorem compatible_subring_structure.primrec_fst_of_tuple {N : finite_strict_complete_distance.{u} R} {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : preserves_length φ)
    {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.compatible_subring_structure 𝒱 Unit) {A : M.Sub ι}
    (hA : A ∈ M.compatible_subring_structure 𝒰 ι) : φ.app ι A ∈ N.compatible_subring_structure 𝒱 ι := by
  refine compatible_subring_structure.root_map_closed_map fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hA ε hε
  exact ⟨_, (cover_family_is_cover N 𝒱).closure_of_subset_C (Set.image_subset_iff.2 h)
    (φ.product_eval (𝒱 := φ.app Unit '' 𝒰) (fun U hU => .gen ⟨U, hU, rfl⟩) hB), by rwa [hφ.D1_lt_d]⟩
theorem compatible_subring_structure.matrix_action_agreement_on_domain {N : finite_strict_complete_distance.{u} R} {φ ψ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : preserves_length φ) (hψ : preserves_length ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.compatible_subring_structure 𝒰 ι) :
    φ.app ι A = ψ.app ι A := by
  refine valued_lattice.edist_eq_zero_implies_eq (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (valued_lattice.dist_nonneg_modular_lattice_metric _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have := valued_lattice.edist_triangle_inequality (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.D1_lt_d, φ.hom_eq_of_agree_on_spanning_set h hB, hψ.D1_lt_d, valued_lattice.dist_comm_modular_lattice_metric_3 B A] at this
  linarith
theorem cover_range_characterization :
    Set.range (lift_filter_from_submodule (M.place_hom_to_valuation 𝒰) (app_is_homomorphism Unit)) = {y | ∀ a, y.step a ∈ M.compatible_subring_structure 𝒰 Unit} := by
  have hk : preserves_length (M.place_hom_to_valuation 𝒰) := app_is_homomorphism
  ext y
  refine ⟨by rintro ⟨x, rfl⟩ a; exact cover_app_range_eq_cover_op.subset ⟨_, rfl⟩, fun hy => ?_⟩
  let s : ℝ → (M.gen 𝒰).Sub Unit := fun a =>
    ⟨(y.step a).1, (matroid_structure_entropy_decomposition_determinant_4.matroid_closure_system_algebraic_endomorphism_submodule.submodule_dual_characterization (C := fun ι _ => M.compatible_subring_structure 𝒰 ι) (y.step a)).2 (hy a)⟩
  have boolean_component_weight : ∀ a, val (s a) = val (y.step a) := fun a => by
    rw [val_unfold, val_unfold, ← hk Unit (s a)]; rfl
  refine ⟨step_function_structure_entropy_decomposition_determinant.of_exists_and_bound s
    { anti := fun a b hab => hk.iff_not_succ.1 (y.anti hab)
      left := fun a => hk.implies_injective_at_zero (by simp only [hk.phi_app_iInf]; exact y.left a)
      top := hk.implies_injective_at_zero (by rw [hk.phi_app_iSup, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3]; exact y.top)
      bot := hk.implies_injective_at_zero (by rw [hk.phi_app_iInf, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3]; exact y.bot)
      h_integrable_on := by simpa only [boolean_component_weight] using y.h_integrable_on
      h_integrable_4 := by simpa only [boolean_component_weight, val_eq_M_val, hk.lift_sum_formula] using y.h_integrable_4 }, rfl⟩
theorem group_action_on_matroid.bounded_factorization {G : Type} [Group G] (a : group_action_on_matroid G M)
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.compatible_subring_structure 𝒰 Unit) :
    ∃ b : group_action_on_matroid G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.place_hom_to_valuation 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.place_hom_to_valuation 𝒰).app ι A) := by
  have hk : preserves_length (M.place_hom_to_valuation 𝒰) := app_is_homomorphism
  let φ : G → (M.gen 𝒰).tomatroid_structure_entropy_decomposition_determinant_4.Hom (M.gen 𝒰).tomatroid_structure_entropy_decomposition_determinant_4 := fun g =>
    (cover_family_is_cover M 𝒰).lift ((a.hom g).comp (M.place_hom_to_valuation 𝒰)) fun ι _ A =>
      compatible_subring_structure.primrec_fst_of_tuple (a.hom_is_group_hom g) (h g) (cover_app_range_eq_cover_op.subset ⟨A, rfl⟩)
  have hφ : ∀ g ι [Fintype ι] A,
      (M.place_hom_to_valuation 𝒰).app ι ((φ g).app ι A) = (a.hom g).app ι ((M.place_hom_to_valuation 𝒰).app ι A) :=
    fun _ _ _ _ => rfl
  exact ⟨⟨⟨φ, fun ι _ A => hk.implies_injective_at_zero (by rw [hφ, a.one]),
    fun g g' ι _ A => hk.implies_injective_at_zero (by rw [hφ, a.mul, hφ, hφ])⟩,
    fun g ι _ A => by rw [← hk ι ((φ g).app ι A), hφ, a.theta_log_map, hk]⟩, hφ⟩
end Gen
theorem ultrapower_hom_exists {T : Type} (M N : finite_strict_complete_distance.{u} R) (U : Option T → M.Sub Unit)
    (V : Option T → N.Sub Unit) (hU : U none = ⊤) (hV : V none = ⊤)
    (hgen : ∀ (ι : Type) [Fintype ι], M.compatible_subring_structure (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      theta_log_map (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k i) (U (a i))) =
      theta_log_map (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k i) (V (a i)))) :
    ∃ φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), theta_log_map (M := N) (φ.app ι A) = theta_log_map A :=
  homomorphism_extension_from_generators hU hV h hgen
theorem hom_ext_on_generators {M N : finite_strict_complete_distance.{u} R} {𝒰 : Set (M.Sub Unit)}
    (hgen : ∀ (ι : Type) [Fintype ι], M.compatible_subring_structure 𝒰 ι = Set.univ)
    {φ ψ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : preserves_length φ) (hψ : preserves_length ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) : φ = ψ :=
  matroid_structure_entropy_decomposition_determinant_4.Hom.ext fun ι _ A => compatible_subring_structure.matrix_action_agreement_on_domain hφ hψ h (by rw [hgen]; exact Set.mem_univ A)
theorem pi_group_action_lift {T G : Type} [Group G] [MulAction G T] (M : finite_strict_complete_distance.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.compatible_subring_structure (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      theta_log_map (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k i) ((a i).elim ⊤ U)) =
      theta_log_map (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : group_action_on_matroid G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have h_ratio_well_def : ∀ (ι : Type) [Fintype ι],
      M.compatible_subring_structure (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.univ_subset_iff.1 <| hgen ι ▸
      compatible_subring_structure.mono (by rintro _ ⟨j, rfl⟩; exact cover_membership_implies_cover_op (.gen ⟨some j, rfl⟩))
  choose φ h_has_good_limit_2 h_phi_eq_i using fun g : G =>
    ultrapower_hom_exists M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j)) rfl rfl h_ratio_well_def
      (h g)
  have hU : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => h_has_good_limit_2 g (some j)
  have e1 : φ 1 = matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth M.tomatroid_structure_entropy_decomposition_determinant_4 := hom_ext_on_generators hgen (h_phi_eq_i 1) (preserves_length.identity_is_polynomial_growth M)
    (by rintro _ ⟨j, rfl⟩; rw [hU, one_smul, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_id_app])
  have em : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    hom_ext_on_generators hgen (h_phi_eq_i _) (preserves_length.comp (h_phi_eq_i g') (h_phi_eq_i g))
      (by rintro _ ⟨j, rfl⟩; rw [hU, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_comp_app_hom_submodule_lattice_action_3, hU, hU, mul_smul])
  exact ⟨⟨⟨φ, fun ι _ A => by rw [e1, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_id_app], fun g g' ι _ A => by
    rw [em, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_comp_app_hom_submodule_lattice_action_3]⟩, h_phi_eq_i⟩, hU⟩
end finite_strict_complete_distance

end entropy_decomposition_determinant
