import Proofs.witt_vector_valuation_transfer
import Proofs.equigeneric_ideal_classes
import Proofs.homogeneous_ideal_properties

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence IntermediateField

namespace ideal_saturation_main_theorems.B

def derivation_log_divisor_existence : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (p q s : ℕ) (τ : Fin p → K)
  (z : Fin q → K) (c : Fin s → Fin q → K) (M : Fin s → Fin p → K), Over ℚ O → (∀ i, z i ≠ 0 ∧ ∀ j, c j i ∈ O) →
  (∀ (D : Derivation ℚ K K) j, ∑ a, M j a * D (τ a) = ∑ i, c j i * (D (z i) / z i)) →
    ∃ (q' : ℕ) (u : Fin q' → K) (Ξ : Fin s → Fin q' → K), (∀ i, u i ≠ 0 ∧ u i ∈ adjoin ℚ (Set.range τ) ∧ ∀ j, Ξ j i ∈ O ∧
      ((∀ l, O.valuation (z l) = 1) → O.valuation (u i) = 1 ∨ O.valuation (Ξ j i) < 1)) ∧
      ∀ (D : Derivation ℚ K K) j, ∑ a, M j a * D (τ a) = ∑ i, Ξ j i * (D (u i) / u i)

def derivation_decomposition_with_jacobian_ambient_hypotheses_valuation_transfer : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K) (g : Prop), Over ℚ O → AlgebraicIndependent ℚ τ →
  integral_condition_over_base ℚ O {z | g → O.valuation z = 1} τ π → ∃ (q : ℕ) (u : Fin q → K) (Ξ : Fin p → Fin q → K) (t : Fin p → Fin p → K),
    (∀ i, u i ≠ 0 ∧ u i ∈ adjoin ℚ (Set.range τ) ∧ ∀ j, Ξ j i ∈ O ∧
      (g → O.valuation (u i) = 1 ∨ O.valuation (Ξ j i) < 1)) ∧
    (∀ (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t j a * ∑ i, Ξ j i * (D (u i) / u i)) ∧
      ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (t ∘ I) ∈ O

def bounded_height_estimate_nonarchimedean : Prop := valuation_transfer_scheme fun K _ _ _ _ _ p m x ψ τ π => ∀ δ : Fin p → Derivation ℚ K K,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (q M₀ : ℕ) (z : Fin q → K) (T : Finset K), 0 < M₀ ∧
    (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧ ∀ (B : Subalgebra ℚ K) (F : Type) [Field F] [CharZero F] (φ : B →+* F)
    (ev : K → F) (v : AbsoluteValue F ℝ) (t : Fin m → Fin p → F) (a) (Λ : ℝ), (T : Set K) ⊆ B → (∀ u : B, ev u = φ u) →
    1 ≤ Λ → (∀ i l, v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ Λ) →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → v (ev (one_2 τ a) * rel_prod_x (ev ∘ π) t) ≤ M₀ * Λ ^ m) ∧ (IsNonarchimedean v →
        v (M₀ * (ev (one_2 τ a) * rel_prod_x (ev ∘ π) t)) ≤ Λ ^ m ∧ (v M₀ = 1 → (∀ i, v (ev (x i)) ≤ 1) →
        (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → (∀ b, v b < 1 → v b * Λ ≤ 1) →
        (∀ i l, v (ev (z l)) = 1 → v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ 1) →
          v (ev (one_2 τ a) * rel_prod_x (ev ∘ π) t) ≤ 1))

def height_bound_and_finite_place_inequality : Prop := (∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (τ : Fin p → K) (z : K), z ∈ adjoin ℚ (Set.range τ) →
    ∃ (R : MvPolynomial (Option (Fin p)) ℤ) (c : ℕ), aeval (fun o => o.elim z τ) R = 0 ∧
      aeval (fun o => o.elim z τ) (pderiv none R) ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : Option (Fin p) → F),
        aeval y R = 0 → aeval y (pderiv none R) ≠ 0 →
          Height.logHeight₁ (y none) ≤ c * (finrank ℚ F + ∑ a, Height.logHeight₁ (y (some a)))) ∧
  ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F) (b : F), w b < 1 →
    w b * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ 1

def height_bound_via_auxiliary_polynomial : Prop := valuation_transfer_scheme fun _ ι _ _ _ _ p _ x ψ τ _ => ∀ (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (r : ℕ), (∀ a, aeval x (w a) = aeval x u₀ * τ a) → ∃ (u : MvPolynomial ι ℚ) (c : ℝ),
    aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (M : ℕ), finrank ℚ F = r → 0 < M →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        ∀ a, Height.logHeight₁ (aeval y (w a) / aeval y u₀) ≤ c * (1 + Real.log M + Real.log |(discr F : ℝ)|)

section Defs
variable {N : ℕ} {K J : Type} [Field K]

def specializes_from_closed_point (G : J → exponential_map_posdef N K) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  good_hypothesis G x ∧ adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def existence_good_point_of_degree_n (n d : ℕ) (G : J → exponential_map_posdef N K) : Prop := homogeneous_effective_property n d 0 0 G ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x : Fin N → R), specializes_from_closed_point G x ∧ Algebra.trdeg K R = n ∧ derivation_approximation_framework.algebraic_elements_in_bottom K R ∧ GT.transcendence_basis_derivation_property K R

def existence_with_bounded_degree_polynomial (n c : ℕ) (H : ℝ) [NumberField K] (G : J → exponential_map_posdef N K) : Prop :=
  ∃ (L R : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R)
    (t : Fin (n + 1) → R) (χ : exponential_map_posdef (n + 1) L), finrank ℚ L ≤ c ∧ specializes_from_closed_point (span_2 (algebraMap K L) G) x ∧
    adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t χ = 0 ∧ χ.totalDegree ≤ c ∧ ∀ α, size_bound_class H (χ.coeff α)

end Defs

def good_point_uniqueness_and_base_change : Prop := ∀ (N d : ℕ) (K R J : Type) [Field K] [CharZero K] [Field R] [Algebra K R] [Fintype J]
  (G : J → exponential_map_posdef N K) (x : Fin N → R), (∀ j, (G j).IsHomogeneous d) → specializes_from_closed_point G x → between_geodesic_inequality G x ∧ derivation_approximation_framework.field_extension_finitely_generated K R ∧
    (∀ (R₂ : Type) [Field R₂] [Algebra K R₂] (x₂ : Fin N → R₂), specializes_from_closed_point G x₂ → Nonempty (R ≃ₐ[K] R₂)) ∧
    ∀ (Ω : Type) [Field Ω] (φ : K →+* Ω), (∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (j : R →+* R'), ramification_index_def φ j) ∧
      ∀ (R' : Type) [Field R'] [Algebra Ω R'] (j : R →+* R'), derivation_approximation_framework.algebraic_elements_in_bottom K R → ramification_index_def φ j → specializes_from_closed_point (span_2 φ G) (j ∘ x) ∧
        derivation_approximation_framework.algebraic_elements_in_bottom Ω R' ∧ (GT.transcendence_basis_derivation_property Ω R' ↔ GT.transcendence_basis_derivation_property K R)

def existence_good_point_prime_generates : Prop := ∀ (N n d : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (G : J → exponential_map_posdef N K), homogeneous_effective_property n d 0 0 G →
  (saturation_2 (gen (span_2 (algebraMap K (AlgebraicClosure K)) G))).IsPrime → ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
    (x : Fin N → R), specializes_from_closed_point G x ∧ Algebra.trdeg K R = n ∧ derivation_approximation_framework.algebraic_elements_in_bottom K R

def generic_transfer_property : Prop := ∀ (N n d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → exponential_map_posdef N A), (∀ j, (G j).IsHomogeneous d) → local_holds_globally A fun L _ φ => CharZero L →
    existence_good_point_of_degree_n n d (span_2 φ G) → homogeneous_effective_property n d 0 0 (span_2 (algebraMap A E) G) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra E R)
      (x : Fin N → R), specializes_from_closed_point (span_2 (algebraMap A E) G) x ∧ Algebra.trdeg E R = n ∧ derivation_approximation_framework.algebraic_elements_in_bottom E R

def quantifier_wrapper (Q : ∀ (N _n _d : ℕ) (K J ι : Type) [Field K] [CharZero K] (_ : ι → K)
    (_ : J → exponential_map_posdef N (MvPolynomial ι ℚ)), Prop) : Prop := ∀ (N n d : ℕ) (K J ι : Type) [Field K] [CharZero K] [Fintype J]
  [Fintype ι] (y : ι → K) (G : J → exponential_map_posdef N (MvPolynomial ι ℚ)), adjoin ℚ (Set.range y) = ⊤ →
    (∀ j, (G j).IsHomogeneous d) → Q N n d K J ι y G

abbrev ef {N : ℕ} {K J ι : Type} [Field K] [CharZero K] (G : J → exponential_map_posdef N (MvPolynomial ι ℚ)) (y : ι → K) : J → exponential_map_posdef N K :=
  span_2 (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom G

def specialization_property_ambient_hypotheses_valuation_transfer_3 : Prop := quantifier_wrapper fun _ n d _ _ ι _ _ y G => ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧
  ∀ (F : Type) [Field F] [CharZero F] (y' : ι → F), (∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval y' P = 0) →
    aeval y' u ≠ 0 → existence_good_point_of_degree_n n d (ef G y') → existence_good_point_of_degree_n n d (ef G y)

def mordell_heights_and_laurent_derivatives : Prop := ∀ (n p : ℕ) (Ω R : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] (τ : Fin p → Ω),
  Algebra.trdeg Ω R = n → generates_over_adjoin_tower n R τ → ∃ (t : Fin (n + 1) → R) (χ : exponential_map_posdef (n + 1) (MvPolynomial (Fin p) ℚ)),
    adjoin Ω (Set.range t) = ⊤ ∧ map (aeval τ : _ →ₐ[ℚ] Ω).toRingHom χ ≠ 0 ∧
      aeval t (map (aeval τ : _ →ₐ[ℚ] Ω).toRingHom χ) = 0

def uniform_specialization_over_algebraically_closed : Prop := ∀ (N n d : ℕ) (Ω R J : Type) [Field Ω] [IsAlgClosed Ω] [Field R] [Algebra Ω R] [Fintype J]
  (G : J → exponential_map_posdef N Ω) (x : Fin N → R) (t : Fin (n + 1) → R) (χ : exponential_map_posdef (n + 1) Ω), (∀ j, (G j).IsHomogeneous d) → specializes_from_closed_point G x →
  adjoin Ω (Set.range t) = ⊤ → aeval t χ = 0 → ∃ T : Set Ω, T.Finite ∧ ∀ (A : Subring Ω) (G₀ : J → exponential_map_posdef N A)
    (χ₀ : exponential_map_posdef (n + 1) A) (L R' : Type) [Field L] [Field R'] [Algebra L R'] (ψ : A →+* L) (x' : Fin N → R'), T ⊆ A →
    span_2 A.subtype G₀ = G → map A.subtype χ₀ = χ → specializes_from_closed_point (span_2 ψ G₀) x' →
      ∃ t' : Fin (n + 1) → R', adjoin L (Set.range t') = ⊤ ∧ aeval t' (map ψ χ₀) = 0

def height_bound_property_ambient_hypotheses_valuation_transfer : Prop := quantifier_wrapper fun N n d K _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → K) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure K) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → specializes_from_closed_point (span_2 (algebraMap K (AlgebraicClosure K)) (ef G y)) x →
  Algebra.trdeg (AlgebraicClosure K) R' = n → generates_over_adjoin_tower n R' (algebraMap K (AlgebraicClosure K) ∘ τ) →
  ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y' : ι → F) (H : ℝ),
    finrank ℚ F = r → 1 ≤ H → (∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval y' P = 0) → aeval y' (u * u₀) ≠ 0 →
    (∀ a, size_bound_class H (aeval y' (w a) / aeval y' u₀)) → existence_good_point_of_degree_n n d (ef G y') → existence_with_bounded_degree_polynomial n c (c * H ^ c) (ef G y')

def height_bound_over_number_fields_ambient_hypotheses_valuation_transfer : Prop := ∀ N n d q r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (M : ℕ) (G : Fin q → exponential_map_posdef N K), 0 < M → existence_good_point_of_degree_n n d G → (E.exists_nonvanishing_homogeneous M fun O => exists_lift_with_bounded_coeff (N - (n + 1)) O G) →
    existence_with_bounded_degree_polynomial n c (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) G

def ideal_generation_bound : Prop := ∀ N d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ I : Ideal (exponential_map_posdef N K), ∃ (t : ℕ) (G : Fin c → exponential_map_posdef N K), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ E.exists_nonvanishing_homogeneous t fun O =>
    ∃ G₀ : Fin c → exponential_map_posdef N O, span_2 O.subtype G₀ = G ∧
      ∀ f, f ∈ Submodule.span O (Set.range G₀) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous d

def ideal_generation_with_spectrum : Prop := ∀ N n d r : ℕ, ∃ c D : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (exponential_map_posdef N K)), bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I →
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin c → exponential_map_posdef N K), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧
      saturation_2 (gen G) = move g I ∧ existence_good_point_of_degree_n n D G ∧
        E.exists_nonvanishing_homogeneous (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => exists_lift_with_bounded_coeff (N - (n + 1)) O G

end ideal_saturation_main_theorems.B
