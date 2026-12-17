module
public import Proofs.submodule_map_commutation

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

attribute [local instance 2000] Pi.Function.module matroid_structure_entropy_decomposition_determinant_4.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : ring_like_structure_on_relation)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def field_submodule_collection (κ : Type) : Set (Submodule ℤ (κ → derivation_basis_structure ω T.W)) :=
  {A | A.map (p_adics_uncountable ω T.W κ : (κ → derivation_basis_structure ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) ∧
    ∀ a : O, ∀ x ∈ A, a • x ∈ A}

theorem submodule_collection_is_filter : DistinguishedSubmoduleSet ℤ (derivation_basis_structure ω T.W) (field_submodule_collection ω T) where
  bot_mem ι _ := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_bot]
      exact T.bot_mem (ι × D)
    · rw [(Submodule.mem_bot ℤ).mp hx, smul_zero]
      exact Submodule.zero_mem _
  inf_mem hA hB := by
    refine ⟨?_, fun a x hx => ⟨hA.2 a x hx.1, hB.2 a x hx.2⟩⟩
    rw [Submodule.map_inf _ (p_adics_uncountable ω T.W _).injective]
    exact T.inf_mem hA.1 hB.1
  sup_mem hA hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_sup]
      exact T.sup_mem hA.1 hB.1
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add]
      exact Submodule.add_mem_sup (hA.2 a y hy) (hB.2 a z hz)
  map_mem t A hA := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [map_commutation_matrix]
      exact T.map_mem _ hA.1
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [scalar_mul_compatibility]
      exact Submodule.mem_map_of_mem (hA.2 a y hy)
  mem_comap_of_mem_valuation_subring t B hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [comap_map_commutation]
      exact T.mem_comap_of_mem_valuation_subring _ hB.1
    · rw [Submodule.mem_comap, ← scalar_mul_compatibility]
      exact hB.2 a _ hx

def filter_from_submodule_collection : matroid_structure_entropy_decomposition_determinant_4 ℤ := matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound (derivation_basis_structure ω T.W) (field_submodule_collection ω T) (submodule_collection_is_filter ω T)

def map_submodule_to_product_type (κ : Type) [Fintype κ] (A : (filter_from_submodule_collection ω T).Sub κ) : T.Sub (κ × D) :=
  ⟨A.1.map (p_adics_uncountable ω T.W κ : (κ → derivation_basis_structure ω T.W) →ₗ[ℤ] (κ × D → T.W)), A.2.1⟩

theorem field_map_order_iff {A B : (filter_from_submodule_collection ω T).Sub κ} : map_submodule_to_product_type ω T κ A ≤ map_submodule_to_product_type ω T κ B ↔ A ≤ B :=
  Submodule.map_le_map_iff_of_injective (p_adics_uncountable ω T.W κ).injective _ _

theorem field_map_inf (A B : (filter_from_submodule_collection ω T).Sub κ) : map_submodule_to_product_type ω T κ (A ⊓ B) = map_submodule_to_product_type ω T κ A ⊓ map_submodule_to_product_type ω T κ B :=
  Subtype.ext (Submodule.map_inf _ (p_adics_uncountable ω T.W κ).injective)

theorem field_map_sup (A B : (filter_from_submodule_collection ω T).Sub κ) : map_submodule_to_product_type ω T κ (A ⊔ B) = map_submodule_to_product_type ω T κ A ⊔ map_submodule_to_product_type ω T κ B :=
  Subtype.ext (Submodule.map_sup _ _ _)

theorem field_map_matrix_compat (t : Matrix κ' κ ℤ) (A : (filter_from_submodule_collection ω T).Sub κ) :
    map_submodule_to_product_type ω T κ' (A.map t) = subobject_map_matrix T ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t) (map_submodule_to_product_type ω T κ A) :=
  Subtype.ext (map_commutation_matrix ω T.W t A.1)

theorem field_map_comap_compat (t : Matrix κ' κ ℤ) (B : (filter_from_submodule_collection ω T).Sub κ') :
    map_submodule_to_product_type ω T κ (B.preimage_2 t) = subobject_comap_matrix T ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t) (map_submodule_to_product_type ω T κ' B) :=
  Subtype.ext (comap_map_commutation ω T.W t B.1)

theorem field_map_sum_compat [DecidableEq ((κ ⊕ κ') × D)] (A : (filter_from_submodule_collection ω T).Sub κ) (B : (filter_from_submodule_collection ω T).Sub κ') :
    map_submodule_to_product_type ω T (κ ⊕ κ') (A.sum_submodule B) =
      ((map_submodule_to_product_type ω T κ A).sum_submodule (map_submodule_to_product_type ω T κ' B)).map (equiv_permutation_matrix (Equiv.sumProdDistrib κ κ' D).symm) :=
  Subtype.ext (direct_sum_map_commutation ω T.W A.1 B.1)

theorem field_map_range_characterization [DecidableEq κ] (S : T.Sub (κ × D)) : S ∈ Set.range (map_submodule_to_product_type ω T κ) ↔ stable_under_scalars T ω S := by
  constructor
  · rintro ⟨A, rfl⟩ a y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨a • x, A.2.2 a x hx, curry_scalar_action_as_matrix ω T.W a x⟩
  · intro hS
    have hA : (S.1.map ((p_adics_uncountable ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → derivation_basis_structure ω T.W))).map
        (p_adics_uncountable ω T.W κ : (κ → derivation_basis_structure ω T.W) →ₗ[ℤ] (κ × D → T.W)) = S.1 := by
      ext y
      rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    refine ⟨⟨S.1.map ((p_adics_uncountable ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → derivation_basis_structure ω T.W)), ⟨?_, fun a x hx => ?_⟩⟩,
      Subtype.ext hA⟩
    · have h2 := S.2
      rw [← hA] at h2
      exact h2
    · obtain ⟨y, hy, rfl⟩ :=
        (Submodule.mem_map (f := ((p_adics_uncountable ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → derivation_basis_structure ω T.W)))).mp hx
      refine (Submodule.mem_map (f := ((p_adics_uncountable ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → derivation_basis_structure ω T.W)))).mpr
        ⟨multiplicative_action_instance T.W (at_4 ω (a • (1 : Matrix κ κ O))) y, hS a (Submodule.mem_map_of_mem hy), ?_⟩
      apply (p_adics_uncountable ω T.W κ).injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, curry_scalar_action_as_matrix, LinearEquiv.apply_symm_apply]

end additive_combinatorics_sieve.Field
