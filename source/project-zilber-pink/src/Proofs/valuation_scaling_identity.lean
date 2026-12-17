module
public import Proofs.scalar_submodule_action
public import Proofs.subobject_valuation_galois

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem valuation_scaling_identity_field_valuation_galois [IsDedekindDomain O] {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (complex_sign_to_zmod2 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal O), h_prime_ideal_2.IsPrime → ((P : ℕ) : O) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε N ∈ h_prime_ideal_2 ^ N)
    {f : ℕ} (B : field_structure_field_valuation_galois T ω f) (hu : coherent_subobject_family T ω ε B.u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : T.Sub (κ × D)} (hX : X ∈ T.C (κ × D)) (hst : stable_under_scalars T ω X) (hIn : B.monotone_predicate_le X) (a : O) (ha : a ≠ 0) :
    scalar_matrix_subobject_map T ω a X = T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X := by
  have hC : ∀ φ : ℝ, X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ) ∈ T.C (κ × D) := fun φ =>
    (T.C _).inf_mem hX (T.power_in_span _ _ B.u_is_closed)
  have hS : ∀ φ : ℝ, stable_under_scalars T ω (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) := fun φ =>
    closed_under_inf_field_valuation_galois (h := hst) (h' := smul_preserved B.u_is_closed (B.u_range_countable κ) _)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ φ : ℝ, scalar_matrix_subobject_map T ω a (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) = T.nat_poly_bound_growth_bound_predicates (val a : ℝ) (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) :=
    fun φ => valuation_identity_at_prime T ω hT hε 𝔓 val complex_sign_to_zmod2 hP epsilon_minus_one_mem hε0 hu _ (hC φ) (hS φ) φ inf_le_right a ha
  have hlim : Tendsto (fun φ : ℝ => T.rel X (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ))) atTop (𝓝 0) :=
    hIn.congr (fun φ => (T.rel_inf_eq_rel _ _).symm)
  have implies_sum_bounds : ∀ φ : ℝ, scalar_matrix_subobject_map T ω a (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) ≤ scalar_matrix_subobject_map T ω a X := fun φ =>
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_left
  have inv_decomp_hypotheses : ∀ φ : ℝ, scalar_matrix_subobject_map T ω a (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) ≤ T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X := fun φ => by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting φ]
    exact (ring_like_structure_on_relation.strict_mono_iff _ (hC φ) hX).2 inf_le_left
  have cross_product_proportionality : ∀ φ : ℝ, T.rel (scalar_matrix_subobject_map T ω a X) (T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X) ≤ T.rel X (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (scalar_matrix_subobject_map T ω a X) (T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X)
          ≤ T.rel (scalar_matrix_subobject_map T ω a X) (scalar_matrix_subobject_map T ω a (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)))
            + T.rel (scalar_matrix_subobject_map T ω a (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ))) (T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X) :=
            distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
        _ = T.rel (scalar_matrix_subobject_map T ω a X) (scalar_matrix_subobject_map T ω a (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ))) := by
            rw [T.rel_zero_of_le (inv_decomp_hypotheses φ), add_zero]
        _ ≤ T.rel X (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) := distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _
  have graded_eigenvector_fixed : ∀ φ : ℝ, T.rel (T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X) (scalar_matrix_subobject_map T ω a X) ≤ T.rel X (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X) (scalar_matrix_subobject_map T ω a X)
          ≤ T.rel (T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X) (scalar_matrix_subobject_map T ω a (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)))
            + T.rel (scalar_matrix_subobject_map T ω a (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ))) (scalar_matrix_subobject_map T ω a X) :=
            distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
        _ = T.rel (T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X) (T.nat_poly_bound_growth_bound_predicates (val a : ℝ) (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ))) := by
            rw [T.rel_zero_of_le (implies_sum_bounds φ), add_zero, eval2_homogeneous_scaling_compatible_embedding_lifting φ]
        _ = T.rel X (X ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) := ring_like_structure_on_relation.rel_scaled_by_t _ hX (hC φ)
  have h1 : T.rel (scalar_matrix_subobject_map T ω a X) (T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X) ≤ 0 := ge_of_tendsto' hlim cross_product_proportionality
  have h2 : T.rel (T.nat_poly_bound_growth_bound_predicates (val a : ℝ) X) (scalar_matrix_subobject_map T ω a X) ≤ 0 := ge_of_tendsto' hlim graded_eigenvector_fixed
  exact le_antisymm (T.strict (le_antisymm h1 bot_le)) (T.strict (le_antisymm h2 bot_le))

end additive_combinatorics_sieve.Field
