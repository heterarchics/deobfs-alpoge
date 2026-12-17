module
public import Proofs.scaled_valuation_construction

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

attribute [local instance 2000] Pi.Function.module matroid_structure_entropy_decomposition_determinant_4.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : ring_like_structure_on_relation)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def field_submodule_set (κ : Type) : Set (Submodule O (κ → derivation_basis_structure ω T.W)) :=
  {S | S.restrictScalars ℤ ∈ field_submodule_collection ω T κ}

theorem field_submodule_map_characterization {S : Submodule O (κ → derivation_basis_structure ω T.W)} :
    S ∈ field_submodule_set ω T κ ↔
      (S.restrictScalars ℤ).map (p_adics_uncountable ω T.W κ : (κ → derivation_basis_structure ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) :=
  ⟨fun h => h.1, fun h => ⟨h, fun a _ hx => S.smul_mem a hx⟩⟩

theorem field_submodule_topology_instance : DistinguishedSubmoduleSet O (derivation_basis_structure ω T.W) (field_submodule_set ω T) where
  bot_mem ι _ := by
    change (⊥ : Submodule O (ι → derivation_basis_structure ω T.W)).restrictScalars ℤ ∈ field_submodule_collection ω T ι
    rw [Submodule.restrictScalars_bot]
    exact (submodule_collection_is_filter ω T).bot_mem ι
  inf_mem {ι} _ S S' hS hS' := by
    change (S ⊓ S').restrictScalars ℤ ∈ field_submodule_collection ω T ι
    have e : (S ⊓ S').restrictScalars ℤ = S.restrictScalars ℤ ⊓ S'.restrictScalars ℤ :=
      Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact (submodule_collection_is_filter ω T).inf_mem hS hS'
  sup_mem {ι} _ S S' hS hS' := by
    change (S ⊔ S').restrictScalars ℤ ∈ field_submodule_collection ω T ι
    have e : (S ⊔ S').restrictScalars ℤ = S.restrictScalars ℤ ⊔ S'.restrictScalars ℤ := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_sup]
    rw [e]
    exact (submodule_collection_is_filter ω T).sup_mem hS hS'
  map_mem t S hS := by
    rw [field_submodule_map_characterization, restrict_scalars_map_commutation_O]
    exact T.map_mem _ ((field_submodule_map_characterization ω T).mp hS)
  mem_comap_of_mem_valuation_subring t S hS := by
    rw [field_submodule_map_characterization, restrict_scalars_comap_commutation_O]
    exact T.mem_comap_of_mem_valuation_subring _ ((field_submodule_map_characterization ω T).mp hS)

def field_submodule_lattice : matroid_structure_entropy_decomposition_determinant_4 O := matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound (derivation_basis_structure ω T.W) (field_submodule_set ω T) (field_submodule_topology_instance ω T)

def lift_sub_to_O_submodule (A : (filter_from_submodule_collection ω T).Sub κ) : Submodule O (κ → derivation_basis_structure ω T.W) where
  carrier := ((A.1 : Submodule ℤ (κ → (filter_from_submodule_collection ω T).W)) : Set (κ → (filter_from_submodule_collection ω T).W))
  add_mem' hx hy := A.1.add_mem hx hy
  zero_mem' := A.1.zero_mem
  smul_mem' a x hx := A.2.2 a x hx

def field_submodule_order_iso (κ : Type) [Fintype κ] : (field_submodule_lattice ω T).Sub κ ≃o (filter_from_submodule_collection ω T).Sub κ where
  toFun S := ⟨S.1.restrictScalars ℤ, S.2⟩
  invFun A := ⟨lift_sub_to_O_submodule ω T A, by
    change (lift_sub_to_O_submodule ω T A).restrictScalars ℤ ∈ field_submodule_collection ω T κ
    have e : (lift_sub_to_O_submodule ω T A).restrictScalars ℤ = A.1 := Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact A.2⟩
  left_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  right_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  map_rel_iff' := Iff.rfl

def field_submodule_distance (f : ℕ) {κ : Type} [Fintype κ] (A B : (field_submodule_lattice ω T).Sub κ) : ℝ≥0∞ :=
  scaled_relation_div ω T f (field_submodule_order_iso ω T κ A) (field_submodule_order_iso ω T κ B)

theorem map_transforms_forward (t : Matrix κ' κ O) (A : (field_submodule_lattice ω T).Sub κ) :
    map_submodule_to_product_type ω T κ' (field_submodule_order_iso ω T κ' (A.map t)) = subobject_map_matrix T ω t (map_submodule_to_product_type ω T κ (field_submodule_order_iso ω T κ A)) :=
  Subtype.ext (restrict_scalars_map_commutation_O ω T.W t A.1)

theorem comap_transforms_backward (t : Matrix κ' κ O) (B : (field_submodule_lattice ω T).Sub κ') :
    map_submodule_to_product_type ω T κ (field_submodule_order_iso ω T κ (B.preimage_2 t)) = subobject_comap_matrix T ω t (map_submodule_to_product_type ω T κ' (field_submodule_order_iso ω T κ' B)) :=
  Subtype.ext (restrict_scalars_comap_commutation_O ω T.W t B.1)

theorem field_valuation_satisfies_distance_axioms (f : ℕ) : distance_axioms_entropy_decomposition_determinant (field_submodule_lattice ω T) (field_submodule_distance ω T f) where
  rel_zero_of_le h := (scaled_relation_is_measure ω T f).rel_zero_of_le ((field_submodule_order_iso ω T _).monotone h)
  rel_inf_eq_rel A B := by
    rw [field_submodule_distance, field_submodule_distance, map_inf]
    exact (scaled_relation_is_measure ω T f).rel_inf_eq_rel _ _
  rel_add hCB hBA := (scaled_relation_is_measure ω T f).rel_add ((field_submodule_order_iso ω T _).monotone hCB) ((field_submodule_order_iso ω T _).monotone hBA)
  rel_map t A B := by
    rw [field_submodule_distance, field_submodule_distance, scaled_relation_div, scaled_relation_div, map_sup, field_map_sup, map_transforms_forward, comap_transforms_backward, subobject_map_matrix, subobject_comap_matrix, T.rel_map]

def field_valuation_def_field_valuation_galois_3 (f : ℕ) : distance_structure_entropy_decomposition_determinant O := distance_structure_entropy_decomposition_determinant.of_exists_and_bound (field_submodule_lattice ω T) (field_submodule_distance ω T f) (field_valuation_satisfies_distance_axioms ω T f)

theorem submodule_map_restrict_scalars (t : Matrix κ' κ ℤ) (S : Submodule O (κ → derivation_basis_structure ω T.W)) :
    (S.map (multiplicative_action_instance (derivation_basis_structure ω T.W) (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).map (multiplicative_action_instance (derivation_basis_structure ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, integer_matrix_action_coercion]

theorem submodule_comap_restrict_scalars (t : Matrix κ' κ ℤ) (S : Submodule O (κ' → derivation_basis_structure ω T.W)) :
    (S.comap (multiplicative_action_instance (derivation_basis_structure ω T.W) (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).comap (multiplicative_action_instance (derivation_basis_structure ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, integer_matrix_action_coercion]

theorem sub_map_matrix_commute (t : Matrix κ' κ ℤ) (A : (field_submodule_lattice ω T).Sub κ) :
    field_submodule_order_iso ω T κ' (A.map (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) = (field_submodule_order_iso ω T κ A).map t :=
  Subtype.ext (submodule_map_restrict_scalars ω T t A.1)

theorem sub_comap_matrix_commute (t : Matrix κ' κ ℤ) (B : (field_submodule_lattice ω T).Sub κ') :
    field_submodule_order_iso ω T κ (B.preimage_2 (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) = (field_submodule_order_iso ω T κ' B).preimage_2 t :=
  Subtype.ext (submodule_comap_restrict_scalars ω T t B.1)

theorem sub_direct_sum_commute (A : (field_submodule_lattice ω T).Sub κ) (B : (field_submodule_lattice ω T).Sub κ') :
    field_submodule_order_iso ω T (κ ⊕ κ') (A.sum_submodule B) = (field_submodule_order_iso ω T κ A).sum_submodule (field_submodule_order_iso ω T κ' B) :=
  Subtype.ext (Submodule.ext fun _ => Iff.rfl)

end additive_combinatorics_sieve.Field
