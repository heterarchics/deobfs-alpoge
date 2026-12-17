module
public import Proofs.matrix_subobject_actions
public import Proofs.omega_valuation_bounds
public import Proofs.valuation_submodule_bounds
public import Proofs.matrix_valuation_galois
public import Proofs.valuation_lattice_bounds
public import Proofs.basis_induced_submodule_map
public import Proofs.scalar_matrix_embedding
public import Proofs.p_adic_approximation_decomp
public import Proofs.epsilon_coprime_approx

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem exists_sub_with_property {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε) :
    ∃ u, coherent_subobject_family T ω ε u :=
  exists_convergent_subsequence T ω hT hε

theorem sub_satisfies_two_properties {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) :
    T.is_admissible_sub (u κ) ∧ stable_under_scalars T ω (u κ) :=
  field_tower_property_implies_conjunction T ω hT hε hu

theorem matrix_action_le_sub {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) (t : Matrix κ' κ O) :
    subobject_map_matrix T ω t (u κ) ≤ u κ' :=
  matrix_valuation_leq_sub T ω hT hε hu t

theorem group_action_fixes_sub_field_valuation_galois_3 {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) {Γ : Type} [Group Γ]
    (a : T.group_action_on_matroid Γ) (g : Γ) : a.app g (u κ) = u κ :=
  group_action_fixes_sub_field_valuation_galois_2 T ω hT hε hu a g

theorem sup_inf_complement_decomposition {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u)
    (hu' : coherent_subobject_family T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ :=
  field_complementary_decomposition T ω hT hε hu hu'

theorem valuation_identity_at_prime [IsDedekindDomain O] {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O}
    (hε : telescoping_sequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (complex_sign_to_zmod2 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal O), h_prime_ideal_2.IsPrime → ((P : ℕ) : O) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε N ∈ h_prime_ideal_2 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : stable_under_scalars T ω S) (φ : ℝ) (hle : S ≤ T.nat_poly_bound_growth_bound_predicates (-φ) (u κ)) (a : O) (ha : a ≠ 0) :
    scalar_matrix_subobject_map T ω a S = T.nat_poly_bound_growth_bound_predicates (val a : ℝ) S := by
  have hP0 : ((P : ℕ) : ℤ) ^ val a ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.prop.pos.ne')
  have h_find_spec_3 : scalar_matrix_subobject_map T ω (((P : ℕ) : O) ^ val a) S = T.nat_poly_bound_growth_bound_predicates (val a : ℝ) S := by
    have h := padic_val_scaling_identity T ω hT S hS (((P : ℕ) : ℤ) ^ val a) hP0
    have : Fact (P : ℕ).Prime := ⟨P.prop⟩
    push_cast at h
    rw [h]
    congr 1
    simp [padicValInt]
  apply le_antisymm
  · rw [← h_find_spec_3]
    exact basis_map_congruence_bound T ω hT hu S hS hst φ hle a _
      (fun N => (p_adic_approximation_decomposition hε 𝔓 val complex_sign_to_zmod2 hP epsilon_minus_one_mem hε0 a ha N).1)
  · rw [← h_find_spec_3]
    exact basis_map_congruence_bound T ω hT hu S hS hst φ hle _ a
      (fun N => (p_adic_approximation_decomposition hε 𝔓 val complex_sign_to_zmod2 hP epsilon_minus_one_mem hε0 a ha N).2)

theorem valuation_identity_unit_at_prime [IsDedekindDomain O] {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O}
    (hε : telescoping_sequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal O), h_prime_ideal_2.IsPrime → ((P : ℕ) : O) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε N ∈ h_prime_ideal_2 ^ N)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : coherent_subobject_family T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hst : stable_under_scalars T ω S) (φ : ℝ) (hle : S ≤ T.nat_poly_bound_growth_bound_predicates (-φ) (u' κ))
    (a : O) (ha : ∀ h_prime_ideal_2 : Ideal O, h_prime_ideal_2.IsPrime → ((P : ℕ) : O) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → a ∉ h_prime_ideal_2) :
    scalar_matrix_subobject_map T ω a S = S := by
  refine le_antisymm (hst a) ?_
  have h1 := basis_map_congruence_bound T ω hT hu' S hS hst φ hle 1 a
    (fun N => epsilon_approximation_coprime_decomposition hε 𝔓 epsilon_minus_one_mem hε0 a ha N)
  rwa [field_unit_sub_id] at h1

end additive_combinatorics_sieve.Field
