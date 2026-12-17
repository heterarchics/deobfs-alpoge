module
public import Proofs.exceptional_set_density_sieve
public import Proofs.rational_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve)

theorem permutation_encoding_structure.mono {ω : prime_weight_structure} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} {X : saturation_set → ZMod q} {x : w.A.M.F}
    {e e' τ τ' ε ε' : ℝ} (h : w.permutation_encoding_structure ω n a X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ) (hε : ε ≤ ε') :
    w.permutation_encoding_structure ω n a X x e' τ' ε' := by
  unfold permutation_encoding_structure prime_weight_structure.weight_exception_sum_bound at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem permutation_encoding_structure.perturbation {ω : prime_weight_structure} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} {X : saturation_set → ZMod q} {x x' : w.A.M.F}
    {e τ ε r : ℝ} (h : w.permutation_encoding_structure ω n a X x e τ ε) (hx : dist x x' ≤ r) : w.permutation_encoding_structure ω n a X x' (e + r) τ ε := by
  unfold permutation_encoding_structure prime_weight_structure.weight_exception_sum_bound at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.A.field_map P x') (w.span_membership_set P n a E)
        ≤ dist (w.A.field_map P x') (w.A.field_map P x) + dist (w.A.field_map P x) (w.span_membership_set P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (map_is_lipschitz_one_lattice_configuration_box_element P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem approximation_structure_field_sieve_construction.mono {ω : prime_weight_structure} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.approximation_structure_field_sieve_construction ω q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.approximation_structure_field_sieve_construction ω q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix, fun X hX => ?_, fun X hX => permutation_encoding_structure.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem approximation_structure_field_sieve_construction.valid_implies_well_formed {ω : prime_weight_structure} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.approximation_structure_field_sieve_construction ω q n a R B e τ ε) {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) : is_nonpositive_on_special_set (ζ.Y X) := by
  exact zero_norm_implies_special_property (ζ.mean X hX)

theorem approximation_structure_field_sieve_construction.Z_is_equivalence {ω : prime_weight_structure} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.approximation_structure_field_sieve_construction ω q n a R B e τ ε) : eqv_and_measurable_structure ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.valid_implies_well_formed w hE⟩

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve
