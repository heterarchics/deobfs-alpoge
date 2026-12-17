module

public import Proofs.matroid_valuation_modular

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M N : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι : Type} [hι : Fintype ι]

structure matroid_closure_system_algebraic_endomorphism_submodule (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.reindex_T t ∈ C ι

theorem matroid_closure_from_family (𝒰 : Set (M.Sub Unit)) : matroid_closure_system_algebraic_endomorphism_submodule fun ι _ => {A | sub_module_closure_inductive 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩

namespace matroid_closure_system_algebraic_endomorphism_submodule
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem subtype_mem_iff_exists_witness (A : M.Sub ι) : (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩

variable (h : matroid_closure_system_algebraic_endomorphism_submodule C)
include h

theorem phi_bot_mem : submodule_family_closed R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (subtype_mem_iff_exists_witness ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (subtype_mem_iff_exists_witness (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (subtype_mem_iff_exists_witness (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (subtype_mem_iff_exists_witness (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  mem_comap_of_mem_valuation_subring := fun t A ⟨a, ha⟩ => (subtype_mem_iff_exists_witness (Sub.reindex_T t ⟨A, a⟩)).2 (h.comap t ha)

def filtration_matroid : matroid_structure_entropy_decomposition_determinant_2.{u} R :=
  matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.phi_bot_mem

def subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra : h.filtration_matroid.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  graded_component_homomorphism_compat _ _ := rfl
  reindex_t_app _ _ := rfl

theorem range_of_hom_eq_closures : Set.range (h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (subtype_mem_iff_exists_witness A).2 hA⟩, rfl⟩⟩

theorem generated_from_subset_implies_membership {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : sub_module_closure_inductive 𝒰 ι A) : A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.filtration_matroid where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (subtype_mem_iff_exists_witness _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.hom_map_sup_hom_submodule_lattice_action_2 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.hom_map_inf_hom_submodule_lattice_action_2 A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.hom_map_top_hom_submodule_lattice_action_2 (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.hom_map_bot_hom_submodule_lattice_action_2 (ι := ι)) :) }
  graded_component_homomorphism_compat t A := Subtype.ext (congrArg Subtype.val (φ.graded_component_homomorphism_compat t A) :)
  reindex_t_app t A := Subtype.ext (congrArg Subtype.val (φ.reindex_t_app t A) :)
end matroid_closure_system_algebraic_endomorphism_submodule

theorem Hom.image_family_contains_bot (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    matroid_closure_system_algebraic_endomorphism_submodule fun ι _ => {B | ∃ A, sub_module_closure_inductive 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, .bot ι, φ.hom_map_bot_hom_submodule_lattice_action_2⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.hom_map_inf_hom_submodule_lattice_action_2 A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.hom_map_sup_hom_submodule_lattice_action_2 A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.graded_component_homomorphism_compat t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.reindex_t_app t A⟩

theorem Hom.preimage_of_generated_element (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : sub_module_closure_inductive 𝒰 ι B) :
    ∃ A, sub_module_closure_inductive 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.image_family_contains_bot 𝒱).generated_from_subset_implies_membership (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end matroid_structure_entropy_decomposition_determinant_2

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem topology_from_matroid_is_matroid (h : matroid_structure_entropy_decomposition_determinant_2.matroid_closure_system_algebraic_endomorphism_submodule C) : matroid_structure_entropy_decomposition_determinant_2.matroid_closure_system_algebraic_endomorphism_submodule fun ι _ => valued_lattice.epsilon_closure (L := M.Sub ι) (C ι) where
  bot ι _ := valued_lattice.subset_epsilon_closure _ (h.bot ι)
  inf a b := valued_lattice.inf_closed_epsilon_closure (fun _ a _ b => h.inf a b) a b
  sup a b := valued_lattice.sup_closed_epsilon_closure (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (rel_map_le_matroid_filtration_valuation t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.reindex_T t, h.comap t hB, (rel_comap_le_matroid_filtration_valuation t A B).trans_lt d⟩

theorem rel_composition_is_matroid_morphism (h : matroid_structure_entropy_decomposition_determinant_2.matroid_closure_system_algebraic_endomorphism_submodule C) :
    distance_axioms_entropy_decomposition_determinant h.filtration_matroid fun A B => M.rel (h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.app _ A) (h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.app _ B) where
  rel_eq_zero_of_le_modular_lattice_metric l := M.rel_eq_zero_of_le_modular_lattice_metric (h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.mono l)
  rel_inf_eq_rel A B := by rw [h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.hom_map_inf_hom_submodule_lattice_action_2, M.rel_inf_eq_rel]
  rel_add l l' := M.rel_add (h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.mono l) (h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.mono l')
  rel_map t A B := by rw [h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.hom_map_sup_hom_submodule_lattice_action_2, h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.graded_component_homomorphism_compat, h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.reindex_t_app, M.rel_map]

theorem limit_of_approximate_sequence_in_closure {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ valued_lattice.epsilon_closure s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [rel_eq_ofReal, rel_eq_ofReal, ← ENNReal.ofReal_add (valued_lattice.rel_nonneg_modular_lattice_metric_2 ..) (valued_lattice.rel_nonneg_modular_lattice_metric_2 ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.symmetric_rel_decomposition]

theorem strict_morphism_from_matroid (h : matroid_structure_entropy_decomposition_determinant_2.matroid_closure_system_algebraic_endomorphism_submodule C) (hc : ∀ ι [Fintype ι], valued_lattice.epsilon_closure (L := M.Sub ι) (C ι) ⊆ C ι) : strict_complete_finite_distance
    (distance_structure_entropy_decomposition_determinant.of_fintype_sum h.filtration_matroid (fun A B => M.rel (h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.app _ A) (h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.app _ B)) (rel_composition_is_matroid_morphism h)) where
  strict e := M.strict e
  complete := distance_structure_entropy_decomposition_determinant.cauchy_implies_convergent fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.full_limit_construction (fun n => h.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.range_of_hom_eq_closures.ge (hc ι (limit_of_approximate_sequence_in_closure (fun n => h.range_of_hom_eq_closures.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end finite_strict_complete_distance

end entropy_decomposition_determinant
