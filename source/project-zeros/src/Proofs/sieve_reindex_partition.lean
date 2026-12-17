module
public import Proofs.multidim_sieve_data

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.partition_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

def unit_empty_equiv_fin_two : root_continuity_and_factorization Unit Empty (Fin 2) := (Equiv.sumEmpty _ _).trans (Equiv.punitProd _)

variable {Pl h_pl_type σ : Type} (e : root_continuity_and_factorization Pl h_pl_type σ)

def index_pair_from_pi (π : Pl) (i : Fin 2) : σ := e (Sum.inl (π, i))

theorem index_pair_injective_partition_equidistribution (π : Pl) : Function.Injective (index_pair_from_pi e π) := fun i j hij => by
  have h := e.injective hij
  simpa using h

def neighborhood_measure_from_union (g : Parameters) (m l L : ℕ) : ℕ → ℝ → ℝ≥0 := additive_combinatorics_sieve.sigma_reindexed_sum m (⋃ i ∈ Finset.Ico l (l + L), g.pairing_map i)

theorem reindex_sieve_property [Fintype σ] {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ}
    {N Q : σ → ℕ} {H : ℝ} (h : sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H) (π : Pl) :
    sieve_data_structure_multidimensional_sieve c sc g unit_empty_equiv_fin_two (fun i => st (index_pair_from_pi e π i)) m l L q₀ (fun i => N (index_pair_from_pi e π i))
      (fun i => Q (index_pair_from_pi e π i)) H where
  prime := h.prime
  prime_norm_leq_threshold := h.prime_norm_leq_threshold
  weight_formula_mid_range := h.weight_formula_mid_range
  exp_ceil_log_over_eta_bound := h.exp_ceil_log_over_eta_bound
  depth := h.depth
  iterative_join := fun _ => h.iterative_join _
  le_one := fun _ => h.le_one _
  tiles := fun _ => h.tiles _
  supp := fun _ => h.supp _
  span_abbrev := fun _ m μ => h.span_abbrev π m μ
  n_at_least_eight := fun _ => h.n_at_least_eight _
  q_lower_bound := fun _ => h.q_lower_bound _
  log_q_bound_4 := fun _ => h.log_q_bound_4 _
  j_n_bound := fun _ => h.j_n_bound π
  q_lower_bound_4 := fun _ => h.q_lower_bound_4 _
  H_at_least_one := h.H_at_least_one
  h_log_bound_128 := h.h_log_bound_128
  card_le := by
    have hc := Fintype.card_le_of_injective _ (index_pair_injective_partition_equidistribution e π)
    calc (Fintype.card (Fin 2) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hc
      _ ≤ _ := h.card_le

end spectral_character_approximation.global_zeta_properties.partition_equidistribution
