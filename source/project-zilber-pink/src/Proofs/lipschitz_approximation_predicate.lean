module
public import Proofs.galois_field_data_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

private theorem reduction_is_lipschitz (P : Nat.Primes) (x y : w.W.M.F) : dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P y) ≤ dist x y := by
  unfold truncated_composition_in_kernel
  split_ifs with hP
  · exact w.map_is_lipschitz_one_lattice_configuration_box_element _ x y
  · simp only [dist_self]
    exact dist_nonneg

theorem permutation_encoding_structure.mono {ω : prime_weight_structure} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : saturation_set → uniform_ball w.D q}
    {x : w.W.M.F} {e e' τ τ' ε ε' : ℝ} (h : w.permutation_encoding_structure ω n a β X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ)
    (hε : ε ≤ ε') : w.permutation_encoding_structure ω n a β X x e' τ' ε' := by
  unfold permutation_encoding_structure prime_weight_structure.weight_exception_sum_bound at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem permutation_encoding_structure.perturbation {ω : prime_weight_structure} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : saturation_set → uniform_ball w.D q}
    {x x' : w.W.M.F} {e τ ε r : ℝ} (h : w.permutation_encoding_structure ω n a β X x e τ ε) (hx : dist x x' ≤ r) :
    w.permutation_encoding_structure ω n a β X x' (e + r) τ ε := by
  unfold permutation_encoding_structure prime_weight_structure.weight_exception_sum_bound at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.truncated_composition_in_kernel P x') (w.omega_is_good.span_membership_set P n a E)
        ≤ dist (w.truncated_composition_in_kernel P x') (w.truncated_composition_in_kernel P x) + dist (w.truncated_composition_in_kernel P x) (w.omega_is_good.span_membership_set P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (reduction_is_lipschitz w P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem approximation_structure_field_sieve_construction.mono {ω : prime_weight_structure} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.approximation_structure_field_sieve_construction ω β q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.approximation_structure_field_sieve_construction ω β q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.valid_implies_well_formed, ζ.fix, fun X hX => ?_, fun X hX => permutation_encoding_structure.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem approximation_structure_field_sieve_construction.step_mean {ω : prime_weight_structure} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.approximation_structure_field_sieve_construction ω β q n a R B e τ ε) {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) : (ζ.Y X).step_mean = 0 := by
  exact (ζ.valid_implies_well_formed X hX).step_mean

theorem approximation_structure_field_sieve_construction.Z_is_equivalence {ω : prime_weight_structure} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.approximation_structure_field_sieve_construction ω β q n a R B e τ ε) : eqv_and_measurable_structure ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.valid_implies_well_formed E hE⟩

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
