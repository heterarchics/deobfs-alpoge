module

public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}

namespace full_sieve_construction

variable (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (v : R.supp → Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L)
  (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q')

open Classical in
def cochain_value (p : place_type_measure_minkowski_constructions L) : (R.dense_embedding p).X :=
  if hp : p ∈ R.supp then
    if K₀ < (p.1.P : ℕ) then (R.dense_embedding p).base_point (R.convolution_like_def p hp (v ⟨p, hp⟩) X full_theorem_hypotheses_bundle) else (R.dense_embedding p).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)
  else filtration_data_field_galois_approximation.o

theorem coboundary_vanishes (p : place_type_measure_minkowski_constructions L) : (R.dense_embedding p).lub_value (R.cochain_value v X full_theorem_hypotheses_bundle p) = 0 := by
  unfold cochain_value
  split_ifs
  · exact ((R.dense_embedding p).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound _ (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)).2.1
  · exact ((R.dense_embedding p).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound _ (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)).2.1
  · exact (R.dense_embedding p).pair_equiv_fin_mul.rank_zero_eq_zero

def cochain_high_degree : finite_support_family R.dense_embedding where
  supp := R.supp
  n := R.cochain_value v X full_theorem_hypotheses_bundle
  lub_value := R.coboundary_vanishes v X full_theorem_hypotheses_bundle

open Classical in
def cochain_modified : finite_support_family R.dense_embedding where
  supp := R.supp
  n := fun p => if K₀ < (p.1.P : ℕ) then filtration_data_field_galois_approximation.o else R.cochain_value v X full_theorem_hypotheses_bundle p
  lub_value := fun p => by
    split_ifs
    · exact (R.dense_embedding p).pair_equiv_fin_mul.rank_zero_eq_zero
    · exact R.coboundary_vanishes v X full_theorem_hypotheses_bundle p

theorem cochain_value_high_degree_eq (p : R.supp) (hp : K₀ < (p.1.1.P : ℕ)) :
    R.cochain_value v X full_theorem_hypotheses_bundle p.1 = (R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) := by
  unfold cochain_value
  rw [dif_pos p.2, if_pos hp]

theorem cochain_value_degree_eq_eq (p : R.supp) (hp : (p.1.1.P : ℕ) = Q) :
    R.cochain_value v X full_theorem_hypotheses_bundle p.1 = (R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) := by
  have hQ := R.q_le_k0
  unfold cochain_value
  rw [dif_pos p.2, if_neg (by omega)]

theorem modified_cochain_zero_on_low_degree {p : place_type_measure_minkowski_constructions L} (hp : p ∈ R.large_primes_in_support) : (R.cochain_modified v X full_theorem_hypotheses_bundle).n p = filtration_data_field_galois_approximation.o := by
  have h := (Finset.mem_filter.1 hp).2
  simp only [cochain_modified, if_pos h]

theorem modified_cochain_eq_on_high_degree {p : place_type_measure_minkowski_constructions L} (hp : p ∈ R.special_primes_in_support) : (R.cochain_modified v X full_theorem_hypotheses_bundle).n p = (R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p := by
  have h := (Finset.mem_filter.1 hp).2
  have hQ := R.q_le_k0
  simp only [cochain_modified, cochain_high_degree, if_neg (show ¬ K₀ < (p.1.P : ℕ) by omega)]

open Classical in
theorem support_partition : R.large_primes_in_support ∪ R.special_primes_in_support = R.supp := by
  ext p
  simp only [large_primes_in_support, special_primes_in_support, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hp
    by_cases h : K₀ < (p.1.P : ℕ)
    · exact Or.inl ⟨hp, h⟩
    · right
      refine ⟨hp, ?_⟩
      rcases (R.mem_supp p).1 hp with h' | h'
      · exact absurd h'.1 h
      · exact h'

theorem support_parts_disjoint : Disjoint R.large_primes_in_support R.special_primes_in_support := by
  have hQ := R.q_le_k0
  refine Finset.disjoint_filter.2 fun p _ h1 h2 => ?_
  omega

theorem multiset_cardinality_eq_n (f : place_type_measure_minkowski_constructions L → ℝ) : ∑ p ∈ R.min_as_double_indicator_sum, f p.1 = ∑ p ∈ R.large_primes_in_support, f p := by
  unfold min_as_double_indicator_sum large_primes_in_support
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if K₀ < (p.1.P : ℕ) then f p else 0)

theorem sum_over_low_degree_subset (f : place_type_measure_minkowski_constructions L → ℝ) : ∑ p ∈ R.special_primes_attached, f p.1 = ∑ p ∈ R.special_primes_in_support, f p := by
  unfold special_primes_attached special_primes_in_support
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if (p.1.P : ℕ) = Q then f p else 0)

theorem high_degree_member_bound {p : R.supp} (hp : p ∈ R.min_as_double_indicator_sum) : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2

theorem low_degree_member_eq {p : R.supp} (hp : p ∈ R.special_primes_attached) : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2

end full_sieve_construction

end spectral_character_approximation
