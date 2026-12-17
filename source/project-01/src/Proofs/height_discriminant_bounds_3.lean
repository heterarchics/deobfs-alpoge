module
public import Proofs.gaussian_theta_index_types
public import Proofs.cone_witt_existence

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial NumberField Height Module

def height_bound_property_gaussian_theta_transformations (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N : ℕ), 𝒞.bounded_size_condition N → ∀ (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L'),
    (∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) →
    logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L' ≤
      𝒞.k₁ * logHeight t / finrank ℚ L + F N

def discriminant_bound_property_gaussian_theta_transformations (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d : ℕ), 𝒞.bounded_size_condition N → d ≤ N → ∀ (L L' : Type) [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'], finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) →
      Real.log |(discr L' : ℝ)| ≤
        finrank L L' * Real.log |(discr L : ℝ)| + F N * (logHeight t + finrank ℚ L)

def integral_scaling_with_height_control (F : ℕ → ℕ) : Prop :=
  ∀ (N d : ℕ) (ι : Type) [Fintype ι], d ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ t : ι → L, t ≠ 0 → ∀ H : ℝ,
      F N * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H →
      ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
        ∀ φ : L →+* ℂ, ∃ a, H - F N ≤ Real.log ‖φ (s * t a)‖ ∧
          ∀ a', Real.log ‖φ (s * t a')‖ ≤ H + F N

def integral_scaling_with_prime_control (F : ℕ → ℕ) : Prop :=
  ∀ (N d : ℕ) (ι : Type) [Fintype ι], d ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ t : ι → L, t ≠ 0 →
    ∀ S : Finset Nat.Primes,
      ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
        (∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
          ∃ a, w.valuation L (s * t a) = 1) ∧
        logHeight ![(1 : L), s] ≤ F N * (∑ a, logHeight ![(1 : L), t a] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def bezout_with_height_bound (F : ℕ → ℕ) : Prop :=
  ∀ (N d g : ℕ) (ι : Type) [Fintype ι], d ≤ N → g ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ (ω : ι → L) (S : Finset Nat.Primes), ω ≠ 0 → (∀ f, IsIntegral ℤ (ω f)) →
      (∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∃ f, w.valuation L (ω f) = 1) →
      ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
        (∀ f, ∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
          ((q : ℕ) : 𝓞 L) ∈ w.asIdeal → w.valuation L (A f) ≤ 1) ∧
        ∀ f, logHeight ![(1 : L), A f] ≤ F N * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def primitive_element_with_index_bound (c₀ F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → 0 < c₀ N ∧ ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ S : Finset Nat.Primes, ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≠ 0 ∧
      (∀ q ∈ S, padicValNat (q : ℕ) (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
        padicValNat (q : ℕ) (c₀ N)) ∧
      logHeight ![(1 : L), (θ : L)] ≤ F N * (Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def primitive_element_with_separation (F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ H : ℝ, F N * (Real.log |(discr L : ℝ)| + 1) ≤ H →
      ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
        (∀ φ : L →+* ℂ, Real.log ‖φ θ‖ ≤ H + F N) ∧
        (∀ φ ψ : L →+* ℂ, φ ≠ ψ → H - F N ≤ Real.log ‖φ θ - ψ θ‖) ∧
        logHeight ![(1 : L), (θ : L)] ≤ finrank ℚ L * (H + F N)

def auxiliary_bound_exists (F : ℕ → ℕ) : Prop :=
  ∀ (N d g : ℕ) (ι : Type) [Fintype ι], d ≤ N → g ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ (ω : ι → L) (B : ℝ),
      (∀ φ : L →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (F N * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L), A f] ≤ F N * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (B + 1))

def cone_extension_bound_gaussian_theta_transformations (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N : ℕ), 𝒞.bounded_size_condition N → ∀ (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L'),
    (∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) →
    (∀ s : L, (∀ a, IsIntegral ℤ (s * t a)) →
      ∀ j, IsIntegral ℤ (algebraMap L L' s ^ 𝒞.wt j * y j)) ∧
    ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp (F N) * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j

def separated_element_coefficient_bound (F : ℕ → ℕ) : Prop :=
  ∀ (N d C₁ : ℕ), d ≤ N → C₁ ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    (∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ → (∀ φ : L →+* ℂ, ‖φ θ‖ ≤ Real.exp C₁) →
      (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-(C₁ : ℝ)) ≤ ‖φ θ - ψ θ‖) →
      ∀ (α : L) (B : ℝ), (∀ φ : L →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
        ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
          ∀ k, |(c k : ℝ)| ≤ Real.exp (B + F N)) ∧
    ∀ (θ : 𝓞 L), IntermediateField.adjoin ℚ {(θ : L)} = ⊤ → ∀ (q : Nat.Primes) (α : L),
      (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        w.valuation L α ≤ 1) →
      ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * (θ : L) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤ padicValRat (q : ℕ) (c k)

def minpoly_coefficient_height_bound_gaussian_theta_transformations (F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ F N * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          F N * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def cone_frame_transfer (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g M N : ℕ), 𝒞.is_theta_compatible g M → 𝒞.bounded_size_condition N →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → (∃ f, extended_frame_determinant M τ f ≠ 0) →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
        (theta_equiv : 𝒞.θ ≃ derivation_rank_kernel_structure g M) (phi_equiv_frame : 𝒞.Φ ≃ Frame g M) (y' : 𝒞.η → L') (κ : ℂ),
        i'.comp (algebraMap L L') = i ∧ finrank L L' ≤ F N ∧ κ ≠ 0 ∧ y ≠ 0 ∧
        (∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map (y ∘ theta_equiv) y') G = 0) ∧
        (∃ α, aeval (𝒞.cone_combined_map (y ∘ theta_equiv) y') (𝒞.Δ α) ≠ 0) ∧
        ∀ f, i' (aeval (𝒞.cone_combined_map (y ∘ theta_equiv) y') (𝒞.W f)) = κ * extended_frame_determinant M τ (phi_equiv_frame f)

def exists_computable_growth_gaussian_theta_transformations_2 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ height_bound_property_gaussian_theta_transformations F

def exists_computable_growth_gaussian_theta_transformations_3 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ discriminant_bound_property_gaussian_theta_transformations F

def exists_computable_growth_gaussian_theta_transformations_4 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ integral_scaling_with_height_control F

def exists_computable_growth_gaussian_theta_transformations_5 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ integral_scaling_with_prime_control F

def exists_computable_growth_gaussian_theta_transformations_6 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ bezout_with_height_bound F

def exists_computable_growth_gaussian_theta_transformations_7 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ primitive_element_with_separation F

def exists_computable_growth_auxiliary_bound : Prop := ∃ F : ℕ → ℕ, Computable F ∧ auxiliary_bound_exists F

def exists_computable_growth_cone_extension_gaussian_theta_transformations_3 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ cone_extension_bound_gaussian_theta_transformations F

def exists_computable_growth_separated_element : Prop := ∃ F : ℕ → ℕ, Computable F ∧ separated_element_coefficient_bound F

def exists_computable_growth_minpoly_height_gaussian_theta_transformations_2 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ minpoly_coefficient_height_bound_gaussian_theta_transformations F

def exists_computable_growth_cone_frame_gaussian_theta_transformations_3 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ cone_frame_transfer F

def exists_computable_pair_satisfying_condition : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ primitive_element_with_index_bound c₀ F

end bounded_height_framework_2.gaussian_theta_transformations
