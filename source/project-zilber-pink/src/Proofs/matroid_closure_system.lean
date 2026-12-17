module

public import Proofs.matroid_filtration_valuation

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M N : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι : Type} [hι : Fintype ι]

structure matroid_closure_system_algebraic_endomorphism_submodule (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.preimage_2 t ∈ C ι

theorem filter_bot_instance (𝒰 : Set (M.Sub Unit)) : matroid_closure_system_algebraic_endomorphism_submodule fun ι _ => {A | sub_module_closure_inductive 𝒰 ι A} where
  bot ι _ := sub_module_closure_inductive.bot ι
  inf a b := a.inf b
  sup a b := a.sup b
  map t _ a := a.map t
  comap t _ b := b.comap t

namespace matroid_closure_system_algebraic_endomorphism_submodule
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem submodule_dual_characterization (A : M.Sub ι) :
    (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι := by
  refine ⟨fun ⟨_, H⟩ => H, fun hA => ⟨A.2, fun {inst} => ?_⟩⟩
  cases Subsingleton.elim inst hι
  exact hA

variable (h : matroid_closure_system_algebraic_endomorphism_submodule C)
include h

theorem closure_bot_mem :
    DistinguishedSubmoduleSet R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := ⟨M.bot_mem ι, fun {_} => h.bot ι⟩
  inf_mem := fun ⟨ha, h_linear_disjoint⟩ ⟨hb, ultrametric_germ_davenport⟩ => ⟨M.inf_mem ha hb, fun {_} => h.inf h_linear_disjoint ultrametric_germ_davenport⟩
  sup_mem := fun ⟨ha, h_linear_disjoint⟩ ⟨hb, ultrametric_germ_davenport⟩ =>
    ⟨M.sup_mem ha hb, fun {_} => by convert h.sup h_linear_disjoint ultrametric_germ_davenport⟩
  map_mem t := fun ⟨ha, h_linear_disjoint⟩ => ⟨M.map_mem t ha, fun {_} => h.map t h_linear_disjoint⟩
  mem_comap_of_mem_valuation_subring := by
    rintro ι κ i₁ _ t B ⟨hb, ultrametric_germ_davenport⟩
    refine ⟨M.mem_comap_of_mem_valuation_subring t hb, fun {i₂} => ?_⟩
    cases Subsingleton.elim i₁ i₂
    exact h.comap t ultrametric_germ_davenport

def filtration_matroid : matroid_structure_entropy_decomposition_determinant_4.{u} R :=
  matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.closure_bot_mem

def hom_to_matroid : h.filtration_matroid.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  eval_map_commutes_group_action_estimates _ _ := rfl
  reindex_t_app _ _ := rfl

theorem closure_range_eq_C : Set.range (h.hom_to_matroid.app ι) = C ι := by
  ext A
  exact ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (submodule_dual_characterization A).2 hA⟩, rfl⟩⟩

theorem closure_of_subset_C {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : sub_module_closure_inductive 𝒰 ι A) :
    A ∈ C ι := by
  induction hA with
  | gen hV => exact hU hV
  | bot ι => exact h.bot ι
  | inf _ _ ha hb => exact h.inf ha hb
  | sup _ _ ha hb => exact h.sup ha hb
  | map t _ ha => exact h.map t ha
  | comap t _ hb => exact h.comap t hb

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.filtration_matroid where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (submodule_dual_characterization _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.hom_map_sup_hom_submodule_lattice_action_3 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.hom_map_inf_hom_submodule_lattice_action_3 A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.hom_map_top_hom_submodule_lattice_action_3 (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.hom_map_bot_hom_submodule_lattice_action_3 (ι := ι)) :) }
  eval_map_commutes_group_action_estimates t A := Subtype.ext (congrArg Subtype.val (φ.eval_map_commutes_group_action_estimates t A) :)
  reindex_t_app t A := Subtype.ext (congrArg Subtype.val (φ.reindex_t_app t A) :)
end matroid_closure_system_algebraic_endomorphism_submodule

theorem Hom.hom_image_bot_mem (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    matroid_closure_system_algebraic_endomorphism_submodule fun ι _ => {B | ∃ A, sub_module_closure_inductive 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, sub_module_closure_inductive.bot ι, φ.hom_map_bot_hom_submodule_lattice_action_3⟩
  inf := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊓ B, hA.inf hB, by rw [φ.hom_map_inf_hom_submodule_lattice_action_3, e, e']⟩
  sup := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊔ B, hA.sup hB, by rw [φ.hom_map_sup_hom_submodule_lattice_action_3, e, e']⟩
  map t := fun ⟨A, hA, e⟩ => ⟨A.map t, hA.map t, by rw [φ.eval_map_commutes_group_action_estimates, e]⟩
  comap t := fun ⟨B, hB, e⟩ => ⟨B.preimage_2 t, hB.comap t, by rw [φ.reindex_t_app, e]⟩

theorem Hom.preimage_of_generated_element (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : sub_module_closure_inductive 𝒰 ι B) :
    ∃ A, sub_module_closure_inductive 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.hom_image_bot_mem 𝒱).closure_of_subset_C (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end matroid_structure_entropy_decomposition_determinant_4

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem closure_of_topological_closure_is_closure (h : matroid_structure_entropy_decomposition_determinant_4.matroid_closure_system_algebraic_endomorphism_submodule C) :
    matroid_structure_entropy_decomposition_determinant_4.matroid_closure_system_algebraic_endomorphism_submodule fun ι _ => valued_lattice.definable_x (L := M.Sub ι) (C ι) where
  bot ι _ := valued_lattice.subset_closure_modular_lattice_metric _ (h.bot ι)
  inf {ι} _ {_ _} hA hB := valued_lattice.closure_of_inf_closed_is_inf_closed (L := M.Sub ι) (fun _ ha _ hb => h.inf ha hb) hA hB
  sup {ι} _ {_ _} hA hB := valued_lattice.closure_of_sup_closed_is_sup_closed (L := M.Sub ι) (fun _ ha _ hb => h.sup ha hb) hA hB
  map t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.map t, h.map t hB, (relation_measure_map_le t A B).trans_lt hAB⟩
  comap t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.preimage_2 t, h.comap t hB, (relation_measure_comap_le t A B).trans_lt hAB⟩

theorem closure_induced_relation_respects (h : matroid_structure_entropy_decomposition_determinant_4.matroid_closure_system_algebraic_endomorphism_submodule C) :
    distance_axioms_entropy_decomposition_determinant h.filtration_matroid fun A B => M.rel (h.hom_to_matroid.app _ A) (h.hom_to_matroid.app _ B) where
  rel_zero_of_le hAB := M.rel_zero_of_le (h.hom_to_matroid.mono hAB)
  rel_inf_eq_rel A B := (h.hom_to_matroid.hom_map_inf_hom_submodule_lattice_action_3 A B).symm ▸ M.rel_inf_eq_rel _ _
  rel_add hCB hBA := M.rel_add (h.hom_to_matroid.mono hCB) (h.hom_to_matroid.mono hBA)
  rel_map t A B := by rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_sup_hom_submodule_lattice_action_3, h.hom_to_matroid.eval_map_commutes_group_action_estimates, h.hom_to_matroid.reindex_t_app]; exact M.rel_map t _ _

theorem tendsto_implies_topological_closure {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ valued_lattice.definable_x s := by
  intro ε hε
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds (by simpa using hε))).exists
  refine ⟨A n, hA n, ?_⟩
  simpa [ENNReal.toReal_add, rel_C_L_finite, rel_toReal_eq_rel, valued_lattice.dist_eq_rel_add, add_comm] using hn

theorem closure_strict_monotone (h : matroid_structure_entropy_decomposition_determinant_4.matroid_closure_system_algebraic_endomorphism_submodule C)
    (hc : ∀ ι [Fintype ι], valued_lattice.definable_x (L := M.Sub ι) (C ι) ⊆ C ι) : strict_complete_finite_distance
    (distance_structure_entropy_decomposition_determinant.of_exists_and_bound h.filtration_matroid (fun A B => M.rel (h.hom_to_matroid.app _ A) (h.hom_to_matroid.app _ B)) (closure_induced_relation_respects h)) where
  strict hAB := M.strict hAB
  fin := rel_C_L_finite _ _
  complete :=
    { up := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.up (fun n => h.hom_to_matroid.app ι (A n)) (fun _ _ hmn => h.hom_to_matroid.mono (hA hmn)) hb
        exact ⟨⟨B.1, (matroid_structure_entropy_decomposition_determinant_4.matroid_closure_system_algebraic_endomorphism_submodule.submodule_dual_characterization B).2 <| hc ι <| tendsto_implies_topological_closure
          (A := (h.hom_to_matroid.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, zero_add] using hlim)⟩, h0, hlim⟩
      down := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.down (fun n => h.hom_to_matroid.app ι (A n)) (fun _ _ hmn => h.hom_to_matroid.mono (hA hmn)) hb
        exact ⟨⟨B.1, (matroid_structure_entropy_decomposition_determinant_4.matroid_closure_system_algebraic_endomorphism_submodule.submodule_dual_characterization B).2 <| hc ι <| tendsto_implies_topological_closure
          (A := (h.hom_to_matroid.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, add_zero] using hlim)⟩, h0, hlim⟩ }
end finite_strict_complete_distance

end entropy_decomposition_determinant
