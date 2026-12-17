module
public import Proofs.subobject_valuation_galois
public import Proofs.iso_map_compatibility
public import Proofs.embedding_galois_lattice

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure field_reduction_structure (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O) (P : Nat.Primes) (𝔓 : Ideal O)
    (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : ring_like_structure_on_relation
  distance_struct : distance_structure_entropy_decomposition_determinant.{0} O
  iso : ∀ (κ : Type) [Fintype κ], distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ ≃o T'.Sub κ
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  field_reduction_3 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ stable_under_scalars T ω S
  rel_scaling : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  j_kappa_eq_u : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  J_int_cast_eq_J_complex : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.nat_poly_bound_growth_bound_predicates (-φ) (u κ))) atTop (𝓝 0)
  p_power_in_j_filtration : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.nat_poly_bound_growth_bound_predicates r S) = T.nat_poly_bound_growth_bound_predicates r (J κ S)
  map_j_ideal : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = subobject_map_matrix T ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t) (J κ S)
  matrix_sub_bound_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.preimage_2 t) = subobject_comap_matrix T ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t) (J κ' S)
  matrix_sub_property : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ),
    J κ' (iso κ' (((iso κ).symm S).map t)) = subobject_map_matrix T ω t (J κ S)
  field_reduction_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ'),
    J κ (iso κ (((iso κ').symm S).preimage_2 t)) = subobject_comap_matrix T ω t (J κ' S)
  rel_commutes : ∀ {κ : Type} [Fintype κ] (A B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ), T'.rel (iso κ A) (iso κ B) = distance_struct.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ),
    iso κ' (A.map (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) = (iso κ A).map t
  matrix_sub_bound : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    iso κ (B.preimage_2 (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) = (iso κ' B).preimage_2 t
  h_sub_mul_bound : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) (B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    iso (κ ⊕ κ') (A.sum_submodule B) = (iso κ A).sum_submodule (iso κ' B)
  field_bridge : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T'.C κ'
  matrix_sieve_property : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ, ∀ S' ∈ T'.C κ',
    S ⊓ iso κ (((iso κ').symm S').preimage_2 t) ∈ T'.C κ
  iterated_derivation_submodule_power_bound : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    T'.nat_poly_bound_growth_bound_predicates r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T'.nat_poly_bound_growth_bound_predicates r S)).map t)
  field_reduction : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    ∀ S' ∈ T'.C κ', T'.nat_poly_bound_growth_bound_predicates r (S ⊓ iso κ (((iso κ').symm S').preimage_2 t)) =
      T'.nat_poly_bound_growth_bound_predicates r S ⊓ iso κ (((iso κ').symm (T'.nat_poly_bound_growth_bound_predicates r S')).preimage_2 t)
  matrix_property_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T'.o.pow κ)).map t) ≤ T'.o.pow κ'
  val : O → ℕ
  val_residue_exists : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  val_eq_one_4 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T'.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T'.nat_poly_bound_growth_bound_predicates (val a : ℝ) S

namespace field_reduction_structure
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (reduction_data : field_reduction_structure T ω P 𝔓 u f)

open Classical in
def J_inverse_jacobian_operator {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : reduction_data.T'.Sub κ :=
  if h : ∃ A, reduction_data.J κ A = S then h.choose else ⊥

end field_reduction_structure

theorem field_reduction_existence [IsDedekindDomain O] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O) {P : Nat.Primes}
    (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (complex_sign_to_zmod2 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal O), h_prime_ideal_2.IsPrime → ((P : ℕ) : O) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε N ∈ h_prime_ideal_2 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (differentiability_of_matrix_determinant : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ reduction_data : field_reduction_structure T ω P 𝔓 u f, reduction_data.val = val := by
  classical
  obtain ⟨p_ne_o⟩ := measure_preserving_embedding_exists T ω f hf
  obtain ⟨B, hB⟩ := dedekind_basis_existence hT hε 𝔓 val complex_sign_to_zmod2 hP epsilon_minus_one_mem hε0 hu f hf hcard differentiability_of_matrix_determinant
  subst hB
  exact ⟨{ T' := jacobian_semimodule_scaling.field_instance_construction hf p_ne_o B
           distance_struct := p_ne_o.distance_struct
           iso := p_ne_o.iso
           J := p_ne_o.J
           field_reduction_3 := p_ne_o.field_reduction_3
           rel_scaling := p_ne_o.rel_scaling
           j_kappa_eq_u := jacobian_semimodule_scaling.jacobian_of_power_is_unit
           J_int_cast_eq_J_complex := fun _ => Iff.rfl
           p_power_in_j_filtration := fun r => fun S hS => jacobian_semimodule_scaling.scale_J_commutes hS r
           map_j_ideal := p_ne_o.map_j_ideal
           matrix_sub_bound_2 := p_ne_o.matrix_sub_bound_2
           matrix_sub_property := jacobian_semimodule_scaling.J_map_iso_compat
           field_reduction_2 := jacobian_semimodule_scaling.J_comap_iso_compat
           rel_commutes := p_ne_o.rel_commutes
           iso_map := p_ne_o.iso_map
           matrix_sub_bound := p_ne_o.matrix_sub_bound
           h_sub_mul_bound := p_ne_o.h_sub_mul_bound
           field_bridge := jacobian_semimodule_scaling.iso_preserves_C_members
           matrix_sieve_property := jacobian_semimodule_scaling.inf_iso_mem_C
           iterated_derivation_submodule_power_bound := fun r => fun t S hS => jacobian_semimodule_scaling.shift_commutes_with_iso_map r t hS
           field_reduction := fun r => fun t S hS S' hS' => jacobian_semimodule_scaling.shift_commutes_with_iso_comap_inf r t hS hS'
           matrix_property_2 := jacobian_semimodule_scaling.op_const_le_top
           val := val
           val_residue_exists := complex_sign_to_zmod2
           val_eq_one_4 := hP
           scalar := fun a ha S hS => (p_ne_o.J _).injective (by
             refine (jacobian_semimodule_scaling.J_map_iso_compat (a • (1 : Matrix _ _ O)) S).trans ?_
             change scalar_matrix_subobject_map T ω a (p_ne_o.J _ S) = p_ne_o.J _ (jacobian_semimodule_scaling.scale_submodule p_ne_o (val a : ℝ) S)
             rw [jacobian_semimodule_scaling.scale_J_commutes hS]
             exact valuation_scaling_identity_field_valuation_galois hT hε 𝔓 val complex_sign_to_zmod2 hP epsilon_minus_one_mem hε0 B hu hS.1 (p_ne_o.J_maps_into_closed S) hS.2 a ha) }, rfl⟩

theorem group_action_lifts_through_reduction {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P)
    {ε : ℕ → O} (hε : telescoping_sequence P ε) {𝔓 : Ideal O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : coherent_subobject_family T ω ε u) {f : ℕ} (reduction_data : field_reduction_structure T ω P 𝔓 u f) {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) :
    ∃ a' : reduction_data.T'.group_action_on_matroid Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ reduction_data.T'.C κ, reduction_data.J κ (a'.app g S) = a.app g (reduction_data.J κ S) :=
  exists_equivariant_lift hT hε hu ⟨reduction_data.T', reduction_data.J, reduction_data.field_reduction_3, reduction_data.rel_scaling, reduction_data.j_kappa_eq_u, reduction_data.J_int_cast_eq_J_complex, reduction_data.p_power_in_j_filtration, reduction_data.map_j_ideal, reduction_data.matrix_sub_bound_2⟩ a

end additive_combinatorics_sieve.Field
