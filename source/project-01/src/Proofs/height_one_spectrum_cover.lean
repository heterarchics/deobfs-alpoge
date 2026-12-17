module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer
open NumberField IsDedekindDomain Module
open scoped Nat

def height_one_spectrum_condition {g M : ℕ} {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (δ : ℕ) {L' : Type} [Field L']
    [NumberField L'] (K' : Type) [Field K'] [Algebra L' K'] [Algebra (intermediate_field_from_ratio hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∃ (a : Fin (g + 1) → derivation_rank_kernel_structure g M → L') (u₀ : Fin g → L') (r : ℕ)
    (O : Subalgebra (𝓞 L') K'),
    r ^ g ∣ δ ! ^ (6 * g) ∧ (∀ j c, w'.valuation L' (a j c) ≤ 1) ∧
    sum_over_coefficient_times_generator hM ρ (a 0) ≠ (0 : K') ∧
    (∀ c, algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) /
      sum_over_coefficient_times_generator hM ρ (a 0) ∈ O) ∧
    smooth_frame_structure w' O fun i => (sum_over_coefficient_times_generator hM ρ (a i.succ) / sum_over_coefficient_times_generator hM ρ (a 0) -
      algebraMap L' K' (u₀ i)) / r

def exterior_power_derivations : Prop := scalar_compat_under_base_change →
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : derivation_rank_kernel_structure g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (m m₀ : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (a : L) (N₁ δ : ℕ),
    y ≠ 0 → exterior_power_integral_condition hM ρ y m₀ N₁ →
    m.eval_2 = algebraMap L (intermediate_field_from_ratio hM ρ) a • m₀.eval_2 →
    (∀ x : intermediate_field_from_ratio hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
      [Algebra (intermediate_field_from_ratio hM ρ) K'] (j : L →+* L'),
      commuting_square_compatible j (algebraMap L (intermediate_field_from_ratio hM ρ)) (algebraMap L' K')
        (algebraMap (intermediate_field_from_ratio hM ρ) K') →
      ∀ w' : HeightOneSpectrum (𝓞 L'), height_one_spectrum_condition hM ρ δ K' w' →
      ∀ c ∈ integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K'), ∃ b,
        w'.valuation L' (c * j (a * (N₁ * δ ! ^ (6 * g) : ℕ))) ≤ w'.valuation L' (j (y b)) ^ 2

def local_valuation_approximation_adjoin : Prop := valuation_subring_extension_property_gaussian_theta_transformations → transcendence_basis_extension_property_gaussian_theta_transformations → smooth_formally_etale_criteria →
  formally_smooth_valuation_extension → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (zero_cocycle hM)) ≠ 0 → algebraic_independence_finite_rank hM ρ δ →
    (∀ x : intermediate_field_from_ratio hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → intermediate_field_from_ratio hM ρ, IsTranscendenceBasis L x) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)),
      base_change_transfer L (intermediate_field_from_ratio hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (intermediate_field_from_ratio hM ρ) K').comp (algebraMap L (intermediate_field_from_ratio hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@compatible_valuations L L' _ _ _ _ j.toAlgebra w w') →
          height_one_spectrum_condition hM ρ δ K' w'

def height_one_spectrum_transfer_2 : Prop := transcendence_basis_extension_property_gaussian_theta_transformations → formally_smooth_valuation_extension → trivial_approximation_bound_condition → factorial_power_approximation_bound_condition → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (zero_cocycle hM)) ≠ 0 → algebraic_independence_finite_rank hM ρ δ →
    (∀ x : intermediate_field_from_ratio hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → intermediate_field_from_ratio hM ρ, IsTranscendenceBasis L x) →
    ∀ w : HeightOneSpectrum (𝓞 L),
      base_change_transfer L (intermediate_field_from_ratio hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (intermediate_field_from_ratio hM ρ) K').comp (algebraMap L (intermediate_field_from_ratio hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), @compatible_valuations L L' _ _ _ _ j.toAlgebra w w' →
          height_one_spectrum_condition hM ρ δ K' w'

def covering_lemma : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'],
    (L →+* L') → HeightOneSpectrum (𝓞 L') → Prop) (S : Finset (HeightOneSpectrum (𝓞 L))),
  base_change_transfer L K (fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@compatible_valuations L L' _ _ _ _ j.toAlgebra w w') →
      P L' K' j w') →
  (∀ w ∈ S, base_change_transfer L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), @compatible_valuations L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') →
  base_change_transfer L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), P L' K' j w'

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer
