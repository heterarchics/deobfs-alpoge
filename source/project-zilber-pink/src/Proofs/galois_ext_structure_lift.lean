module
public import Proofs.torsion_subgroup_construction
public import Proofs.prime_ideal_factorization_ring_int
public import Proofs.padic_val_matrix_rel

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

structure ext_structure_field_ext_galois_submodule (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) where
  ε : ℕ → 𝓞 L
  hε : telescoping_sequence P ε
  epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N
  hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε N ∈ h_prime_ideal_2 ^ N
  u : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  u' : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  hu : coherent_subobject_family (h.A.pl P).T h.ω ε u
  hu' : coherent_subobject_family (h.A.pl P).T h.ω (fun N => 1 - ε N) u'
  hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ ramification_index_log L P 𝔓
  reduction_data : field_reduction_structure (h.A.pl P).T h.ω P 𝔓 u (ramification_index_log L P 𝔓)
  a : reduction_data.T'.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
  ha : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ], ∀ S ∈ reduction_data.T'.C κ,
    reduction_data.J κ (a.app g S) = (h.A.universal_parametrization_main P).app g (reduction_data.J κ S)

theorem one_minus_eps_preserves_property {O : Type} [CommRing O] {P : ℕ} {ε : ℕ → O} (hε : telescoping_sequence P ε) :
    telescoping_sequence P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · have h1 : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
    rw [h1]
    exact (hε N).1
  · have h2 : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
    rw [h2]
    exact neg_mem (hε N).2

theorem ext_structure_field_ext_galois_submodule.omega_S_nonempty {P : Nat.Primes} (hP : good_function_structure_probabilistic_independence_bounds L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h_witness_3_3 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) : Nonempty (h.ext_structure_field_ext_galois_submodule P 𝔓) := by
  obtain ⟨ε, hε, epsilon_minus_one_mem, hε0⟩ := exists_convergent_sequence_mod_prime hP 𝔓 h_witness_3_3
  obtain ⟨val, complex_sign_to_zmod2, neg_j_matrix_linear_form⟩ := exists_p_adic_valuation hP 𝔓 h_witness_3_3
  obtain ⟨hf, hcard⟩ := residue_field_cardinality_field_valuation_galois (L := L) 𝔓 h_witness_3_3
  obtain ⟨u, hu⟩ := exists_sub_with_property (h.A.pl P).T h.ω (h.A.val_is_valuation P) hε
  obtain ⟨u', hu'⟩ := exists_sub_with_property (h.A.pl P).T h.ω (h.A.val_is_valuation P) (one_minus_eps_preserves_property hε)
  obtain ⟨reduction_data, -⟩ := field_reduction_existence (h.A.pl P).T h.ω (h.A.val_is_valuation P) hε 𝔓 val complex_sign_to_zmod2 neg_j_matrix_linear_form epsilon_minus_one_mem hε0 hu
    (ramification_index_log L P 𝔓) hf hcard (fun p hp => entropy_decomposition_determinant.eigenvalue_scaling_condition_p_adic_valuation_galois_2.rel_pow_map_equals_padic_val_det h.A P hp)
  obtain ⟨a, ha⟩ := group_action_lifts_through_reduction (h.A.val_is_valuation P) hε hu reduction_data (h.A.universal_parametrization_main P)
  exact ⟨⟨ε, hε, epsilon_minus_one_mem, hε0, u, u', hu, hu', hcard, reduction_data, a, ha⟩⟩

end Ext

end additive_combinatorics_sieve.Field
