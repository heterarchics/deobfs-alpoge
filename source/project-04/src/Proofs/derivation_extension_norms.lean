import Mathlib
import Proofs.normalized_log_height_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G

open NumberField Polynomial

noncomputable section

def mv_polynomial_l1_norm_height_bounds_and_derivations {σ : Type} (f : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ f.support, (f.coeff m).natAbs

def univariate_polynomial_l1_norm (f : ℤ[X]) : ℕ :=
  ∑ i ∈ f.support, (f.coeff i).natAbs

def finsupp_l1_norm {ι : Type} (v : ι →₀ ℤ) : ℕ :=
  ∑ x ∈ v.support, (v x).natAbs

def low_rank_decomposition_circuit_complexity_encoding_3 {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f.totalDegree ≤ n ∧ mv_polynomial_l1_norm_height_bounds_and_derivations f ≤ 2 ^ n

def unique_extension_of_derivation_localization : Prop :=
  ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A),
    ∃! D' : Derivation R B B, ∀ a : A, D' (algebraMap A B a) = algebraMap A B (D a)

def unique_extension_of_derivation_finite_dim : Prop :=
  ∀ (R K L : Type) [CommRing R] [Field K] [Field L] [CharZero K] [Algebra R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] (D : Derivation R K K),
    ∃! D' : Derivation R L L, ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)

def valuation_admissibility_height_bounds_and_derivations {κ K : Type} [Field κ] [Field K] [Algebra κ K] (s : K)
    (v : AddValuation K (WithTop ℤ)) (π : K) : Prop :=
  (∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) ∧ 0 ≤ v s ∧ v π = 1

def derivation_preserves_polynomial_image {κ K : Type} [Field κ] [Field K] [Algebra κ K] (s : K)
    (d : Derivation ℤ K K) : Prop :=
  ∀ p : κ[X], ∃ q : κ[X], d (aeval s p) = aeval s q

def valuation_derivation_inequality : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), valuation_admissibility_height_bounds_and_derivations (κ := κ) s v π →
    ∀ d : Derivation ℤ K K, derivation_preserves_polynomial_image (κ := κ) s d →
      ∀ f : K, v f ≤ v (d f) +
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def derivation_valuation_ratio_property : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), valuation_admissibility_height_bounds_and_derivations (κ := κ) s v π →
    ∀ d : Derivation ℤ K K,
      (∀ c : κ, d (algebraMap κ K c) = 0) → d ≠ 0 →
        π / d π * d π = π ∧ ∀ g : K, 0 ≤ v g → 1 ≤ v (π / d π * d g)

def taylor_series_of_derivation_height_bounds_and_derivations {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L]
    (D : Derivation ℤ A A) (α : A →+* L) (b : A) : PowerSeries L :=
  PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) • α ((⇑D)^[j] b)

def taylor_series_ring_homomorphism : Prop :=
  ∀ (A L : Type) [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L),
    (∃ Φ : A →+* PowerSeries L, ∀ b, Φ b = taylor_series_of_derivation_height_bounds_and_derivations D α b) ∧
      ∀ b, PowerSeries.derivative (taylor_series_of_derivation_height_bounds_and_derivations D α b) = taylor_series_of_derivation_height_bounds_and_derivations D α (D b)

def derivation_coefficient_commutation : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℚ A] (D : Derivation ℤ A A) (b : A),
    taylor_series_of_derivation_height_bounds_and_derivations D (RingHom.id A) (D b) =
      PowerSeries.mk fun j => D (PowerSeries.coeff j (taylor_series_of_derivation_height_bounds_and_derivations D (RingHom.id A) b))

def power_series_compatibility_with_derivation : Prop :=
  ∀ (Y L : Type) [CommRing Y] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ Y Y) (S : Set Y),
    Subring.closure S = ⊤ → ∀ Φ : Y →+* PowerSeries L,
      (∀ g ∈ S, PowerSeries.derivative (Φ g) = Φ (D g)) →
        ∀ b, Φ b = taylor_series_of_derivation_height_bounds_and_derivations D ((PowerSeries.constantCoeff (R := L)).comp Φ) b

def taylor_expansion_mod_t_power_T : Prop :=
  ∀ (A O : Type) [CommRing A] [CommRing O] (D : Derivation ℤ A A) (α : A →+* O) (t : O) (T : ℕ),
    IsUnit (Nat.factorial T : O) →
      ∃ ψ : A →+* O ⧸ Ideal.span {t ^ T}, ∀ b : A,
        ψ b = Ideal.Quotient.mk _
          (∑ j ∈ Finset.range T, α ((⇑D)^[j] b) * t ^ j * Ring.inverse (Nat.factorial j : O))

def sum_bound_coeff_and_degree_height_bounds_and_derivations_2 : Prop :=
  ∀ (σ ι : Type) (s : Finset ι) (f : ι → MvPolynomial σ ℤ),
    mv_polynomial_l1_norm_height_bounds_and_derivations (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mv_polynomial_l1_norm_height_bounds_and_derivations (f i) ∧
      (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree

def product_bound_coeff_and_degree_height_bounds_and_derivations_2 : Prop :=
  ∀ (σ : Type) (f g : MvPolynomial σ ℤ),
    mv_polynomial_l1_norm_height_bounds_and_derivations (f * g) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations f * mv_polynomial_l1_norm_height_bounds_and_derivations g ∧ (f * g).totalDegree ≤ f.totalDegree + g.totalDegree

def partial_derivative_bound_coeff_and_degree_height_bounds_and_derivations_2 : Prop :=
  ∀ (σ : Type) (i : σ) (f : MvPolynomial σ ℤ),
    mv_polynomial_l1_norm_height_bounds_and_derivations (MvPolynomial.pderiv i f) ≤ f.totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations f ∧
      (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree

def bind1_bound_coeff_and_degree_height_bounds_and_derivations_2 : Prop :=
  ∀ (σ τ : Type) (f : MvPolynomial σ ℤ) (lam : σ → MvPolynomial τ ℤ),
    (∀ M : ℕ, 1 ≤ M → (∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ M) →
      mv_polynomial_l1_norm_height_bounds_and_derivations (MvPolynomial.bind₁ lam f) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations f * M ^ f.totalDegree) ∧
    ((∀ i, (lam i).totalDegree ≤ 1) → (MvPolynomial.bind₁ lam f).totalDegree ≤ f.totalDegree)

def dvr_uniformizer_order : Prop :=
  ∀ (ι : Type) (n h : ℕ) (Ψ : Fin n → ι →₀ ℤ) (i₀ : Fin n),
    (∀ i, finsupp_l1_norm (Ψ i) ≤ 2 ^ h) →
    (∃ v : Fin n → ℚ, v i₀ ≠ 0 ∧ ∀ x : ι, ∑ i, v i * (Ψ i x : ℚ) = 0) →
      ∃ w : Fin n → ℤ, w i₀ ≠ 0 ∧ (∀ i, |w i| ≤ 2 ^ (n * (2 * h + n))) ∧
        ∀ x : ι, ∑ i, w i * Ψ i x = 0

def flatten_integrality_preservation : Prop :=
  ∀ (n : ℕ) (P χ : MvPolynomial (Fin 11) ℤ), χ ≠ 0 → P ∣ χ → χ.totalDegree ≤ n →
    mv_polynomial_l1_norm_height_bounds_and_derivations P ≤ 2 ^ ((n + 1) ^ 11) * mv_polynomial_l1_norm_height_bounds_and_derivations χ

def extend_with_one {F ι : Type} [Field F] (ξ : ι → F) : Option ι → F :=
  fun o => o.elim 1 ξ

def finite_place_sum_le_log_height_height_bounds_and_derivations_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)) (b : F),
    ∑ w ∈ S, Real.log (w b)⁻¹ ≤ Height.logHeight₁ b

def height_bound_polynomial_evaluation_height_bounds_and_derivations_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (G : MvPolynomial ι ℤ)
    (ξ : ι → K),
    Height.logHeight₁ (MvPolynomial.aeval ξ G) ≤
      G.totalDegree * Height.logHeight (extend_with_one ξ) +
        Module.finrank ℚ K * Real.log (mv_polynomial_l1_norm_height_bounds_and_derivations G)

def height_bound_from_place_estimates_height_bounds_and_derivations_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (y : ι → K) (l : K) (k m n : ℕ)
    (c : ℝ), 1 ≤ n → 1 ≤ c →
    (∀ (v : FinitePlace K) (i : ι), v (y i) ≤ max 1 (v l) ^ k * ((v (n : K))⁻¹) ^ m) →
    (∀ (v : InfinitePlace K) (i : ι), v (y i) ≤ c * max 1 (v l) ^ k) →
      Height.logHeight (extend_with_one y) ≤
        k * Height.logHeight₁ l + Module.finrank ℚ K * (m * Real.log n + Real.log c)

def algebraic_element_height_bound_height_bounds_and_derivations_3 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : ℤ[X]) (l : F), G ≠ 0 → aeval l G = 0 →
    abs_log_height l ≤ Real.log (univariate_polynomial_l1_norm G) + Real.log G.natDegree

def divisor_count_cubed_bound : Prop :=
  ∀ n : ℕ, n.divisors.card ^ 3 ≤ 64 * n

open Classical in
def filtered_submodule_filtration : Prop :=
  ∀ (F : Type) [Field F] (w : AddValuation F (WithTop ℤ)) (s : Multiset F) (t : WithTop ℤ),
    w (s.esymm (s.filter fun x => w x ≤ t).card) = ((s.filter fun x => w x ≤ t).map w).sum

end

end elliptic_torsion_conjecture.G
