module

public import Proofs.truncated_product_moment
import Proofs.density_parameter_bound

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds.index_reindexing_preservation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private theorem index_reindexing_preserves_property {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {ν ν' : Type} [Fintype ν] [Fintype ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, decreasing_truncated_sequence_prop sc.n (a' p))
    {V : ν → product_finite_type → 𝓞 L} {V' : ν' → product_finite_type → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.good_reduction_element sc a V x) : w.good_reduction_element sc a' V' x := by
  obtain ⟨hm, hA, finite_prod_swap⟩ := h
  refine ⟨hm, hA, prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) finite_prod_swap le_rfl fun P _ hP E' h_k_exists_2 => ?_⟩
  let e₀ : ν × (L ≃ₐ[ℚ] L) → ν' × (L ≃ₐ[ℚ] L) := fun p => (e p.1, p.2)
  have he₀ : Function.Injective e₀ := he.prodMap Function.injective_id
  have hU : uniform_random_variable fun o p => E' (e₀ p) o := by
    let f : (ν' × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) →+ (ν × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x β => x (e₀ β), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y =>
      ⟨Function.extend e₀ y 0, funext fun β => he₀.extend_apply y 0 β⟩
    exact h_k_exists_2.1.comp (surjective_add_hom_is_measurable f hf)
  have hE : w.evasion_condition_field_sieve_construction_2 P sc.n sc.τ (fun p => E' (e₀ p)) V := by
    refine ⟨hU, fun α τ' => ?_⟩
    have h1 := h_k_exists_2.2 (e α) τ'
    rw [hV α] at h1
    exact h1
  have a_ne_zero : ∀ β, (∀ p ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), e₀ p ≠ β) → a' β = 0 := by
    rintro ⟨j, τ⟩ hβ
    refine ha0 j (fun i hi => hβ (i, τ) (Finset.mem_univ _) ?_) τ
    simp only [e₀, hi]
  have hsum : (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sc.n (a' i) (E' i)) =
      span_of_finset_pairwise Finset.univ fun p => w.omega_is_good.parallel_set P sc.n (a p) (E' (e₀ p)) := by
    rw [← w.sum_extension_by_zero_padding P sc.n a' hs E' h_k_exists_2.1 Finset.univ e₀ (fun i _ j _ hij => he₀ hij) a_ne_zero]
    refine congrArg (span_of_finset_pairwise Finset.univ) (funext fun p => ?_)
    obtain ⟨i, τ⟩ := p
    simp only [e₀, hae]
  exact (le_of_eq (congrArg (dist (w.residual_map P x)) hsum)).trans (hP _ hE)

theorem index_reindexing_preserves_property_decidable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν']
    [DecidableEq ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, decreasing_truncated_sequence_prop sc.n (a' p))
    {V : ν → product_finite_type → 𝓞 L} {V' : ν' → product_finite_type → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.good_reduction_element sc a V x) : w.good_reduction_element sc a' V' x :=
  index_reindexing_preserves_property e he hae ha0 hs hV h

end spectral_character_approximation.lattice_approximation_and_height_bounds.index_reindexing_preservation
