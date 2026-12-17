module
public import Proofs.field_submodule_lattice

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

open Classical in
structure measure_preserving_embedding_structure (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O) (f : ℕ) where
  Q : strict_complete_distance.{0} ℤ
  distance_struct : distance_structure_entropy_decomposition_determinant.{0} O
  J : ∀ (κ : Type) [Fintype κ], Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ ↪o T.Sub (κ × D)
  iso : ∀ (κ : Type) [Fintype κ], distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ ≃o Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ
  field_reduction_3 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ stable_under_scalars T ω S
  rel_scaling : ∀ {κ : Type} [Fintype κ] (A B : Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * Q.rel A B
  rel_commutes : ∀ {κ : Type} [Fintype κ] (A B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ), Q.rel (iso κ A) (iso κ B) = distance_struct.rel A B
  map_j_ideal : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ),
    J κ' (A.map t) = subobject_map_matrix T ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t) (J κ A)
  matrix_sub_bound_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    J κ (B.preimage_2 t) = subobject_comap_matrix T ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t) (J κ' B)
  measure_preserving : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) (B : Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    J (κ ⊕ κ') (A.sum_submodule B) = ((J κ A).sum_submodule (J κ' B)).map (equiv_permutation_matrix (Equiv.sumProdDistrib κ κ' D).symm)
  matrix_sub_property : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ),
    J κ' (iso κ' (A.map t)) = subobject_map_matrix T ω t (J κ (iso κ A))
  field_reduction_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    J κ (iso κ (B.preimage_2 t)) = subobject_comap_matrix T ω t (J κ' (iso κ' B))
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ),
    iso κ' (A.map (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) = (iso κ A).map t
  matrix_sub_bound : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    iso κ (B.preimage_2 (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) = (iso κ' B).preimage_2 t
  h_sub_mul_bound : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) (B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    iso (κ ⊕ κ') (A.sum_submodule B) = (iso κ A).sum_submodule (iso κ' B)

theorem measure_preserving_embedding_exists (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O) (f : ℕ) (hf : 0 < f) :
    Nonempty (measure_preserving_embedding_structure T ω f) := by
  classical
  exact ⟨{
    Q := field_valuation_def_field_valuation_galois_2 ω T f hf
    distance_struct := field_valuation_def_field_valuation_galois_3 ω T f
    J := fun κ _ => OrderEmbedding.ofMapLEIff (map_submodule_to_product_type ω T κ) (fun _ _ => field_map_order_iff ω T)
    iso := fun κ _ => field_submodule_order_iso ω T κ
    field_reduction_3 := fun S => by
      convert field_map_range_characterization ω T S using 1
      exact ⟨fun ⟨A, h⟩ => ⟨A, h⟩, fun ⟨A, h⟩ => ⟨A, h⟩⟩
    rel_scaling := fun A B => relation_equals_f_times_scaled ω T hf A B
    rel_commutes := fun _ _ => rfl
    map_j_ideal := fun t A => field_map_matrix_compat ω T t A
    matrix_sub_bound_2 := fun t B => field_map_comap_compat ω T t B
    measure_preserving := fun A B => field_map_sum_compat ω T A B
    matrix_sub_property := fun t A => map_transforms_forward ω T t A
    field_reduction_2 := fun t B => comap_transforms_backward ω T t B
    iso_map := fun t A => sub_map_matrix_commute ω T t A
    matrix_sub_bound := fun t B => sub_comap_matrix_commute ω T t B
    h_sub_mul_bound := fun A B => sub_direct_sum_commute ω T A B }⟩

end additive_combinatorics_sieve.Field
