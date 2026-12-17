module
public import Proofs.finite_measure_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.ramification_height.prime_ideal_ramification_decomposition
open Finset NumberField IsDedekindDomain Module
open scoped Classical

variable (K' K : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K' K]

def derivative_region (q : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K') where
  asIdeal := q.asIdeal.under (𝓞 K')
  isPrime := inferInstance
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 K') q.ne_bot

omit [NumberField K] [NumberField K'] in
theorem contracted_ideal_lies_over (q : HeightOneSpectrum (𝓞 K)) : q.asIdeal.LiesOver (derivative_region K' K q).asIdeal := ⟨rfl⟩

attribute [local instance] contracted_ideal_lies_over

theorem valuation_ramification_index_relation (q : HeightOneSpectrum (𝓞 K)) (x : K') :
    valuation_log_val q (algebraMap K' K x) = (q.asIdeal.ramificationIdx (𝓞 K') : ℤ) * valuation_log_val (derivative_region K' K q) x := by
  rw [valuation_log_val, valuation_log_val, ← HeightOneSpectrum.valuation_liesOver K (derivative_region K' K q) q x, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx (derivative_region K' K q).asIdeal q.asIdeal (derivative_region K' K q).ne_bot,
    nsmul_eq_mul]
  ring

theorem residue_degree_inertia_degree_relation (q : HeightOneSpectrum (𝓞 K)) :
    local_height_weight q = (q.asIdeal.inertiaDeg (𝓞 K') : ℝ) * local_height_weight (derivative_region K' K q) := by
  rw [local_height_weight, local_height_weight, ← Ideal.absNorm_pow_inertiaDeg (derivative_region K' K q).asIdeal q.asIdeal, Nat.cast_pow,
    Real.log_pow]

omit [NumberField K] in
theorem height_one_spectrum_surjective (p : HeightOneSpectrum (𝓞 K')) : ∃ q, derivative_region K' K q = p := by
  have : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p.asIdeal
  have kernel_nonzero : Q ≠ ⊥ := by
    rintro rfl
    exact p.ne_bot (by rw [hQp.over, Ideal.under_def, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective _ _)])
  exact ⟨⟨Q, hQ.isPrime, kernel_nonzero⟩, HeightOneSpectrum.ext hQp.over.symm⟩

theorem sum_ef_bounded_by_finrank (p : HeightOneSpectrum (𝓞 K'))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ q ∈ T, derivative_region K' K q = p) :
    ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') ≤ finrank K' K := by
  set g : Ideal (𝓞 K) → ℕ := fun I => I.ramificationIdx (𝓞 K') * I.inertiaDeg (𝓞 K')
  have hinj : Set.InjOn (fun q : HeightOneSpectrum (𝓞 K) => q.asIdeal) T :=
    fun a _ b _ h => HeightOneSpectrum.ext h
  have hsub : T.image (fun q => q.asIdeal) ⊆ (p.asIdeal.primesOver (𝓞 K)).toFinset := by
    intro I hI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hI
    rw [Set.mem_toFinset]
    refine ⟨q.isPrime, ⟨?_⟩⟩
    rw [← hT q hq]
    rfl
  have h_sum_bound_11 : ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I = finrank K' K := by
    rw [IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K,
      ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)]
    exact Finset.sum_subtype _ (fun _ => Set.mem_toFinset) g
  calc ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K')
      = ∑ I ∈ T.image (fun q => q.asIdeal), g I := (Finset.sum_image (f := g) hinj).symm
    _ ≤ ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = finrank K' K := h_sum_bound_11

theorem decomposition_data_exists_prime_ideal_ramification_decomposition : ∃ (u : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K'))
    (e f : HeightOneSpectrum (𝓞 K) → ℕ), (∀ q, 0 < e q) ∧ (∀ q, 0 < f q) ∧
    (∀ q (x : K'), valuation_log_val q (algebraMap K' K x) = e q * valuation_log_val (u q) x) ∧
    (∀ q, local_height_weight q = f q * local_height_weight (u q)) ∧ (∀ p, ∃ q, u q = p) ∧
    ∀ p (T : Finset (HeightOneSpectrum (𝓞 K))), (∀ q ∈ T, u q = p) →
      ∑ q ∈ T, e q * f q ≤ finrank K' K :=
  ⟨derivative_region K' K, fun q => q.asIdeal.ramificationIdx (𝓞 K'), fun q => q.asIdeal.inertiaDeg (𝓞 K'),
    fun q => Ideal.ramificationIdx_pos q.asIdeal (𝓞 K'), fun q => Ideal.inertiaDeg_pos q.asIdeal (𝓞 K'),
    valuation_ramification_index_relation K' K, residue_degree_inertia_degree_relation K' K, height_one_spectrum_surjective K' K, sum_ef_bounded_by_finrank K' K⟩

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.ramification_height.prime_ideal_ramification_decomposition
