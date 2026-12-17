module
public import Proofs.uniform_height_bound
public import Proofs.dual_height_implication

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open smooth_frame_approximation_height_bounds Dual valuation_independence_main_theorems NumberField IsDedekindDomain Module Polynomial
open scoped NNReal ENNReal

abbrev intermediate_field_Q_abelian_variety_classification : Type := IntermediateField ℚ dual_algebraic_closure_Q

def is_integral_multiple (c : dual_algebraic_closure_Q) (n : ℕ) : Prop := ∃ c', IsIntegral ℤ c' ∧ c * c' = n

variable {G g : ℕ}

def coeffs_in_field_and_integral (L : intermediate_field_Q_abelian_variety_classification) (P : MvPolynomial (Fin G) dual_algebraic_closure_Q) : Prop := ∀ d, P.coeff d ∈ L ∧ IsIntegral ℤ (P.coeff d)

abbrev ring_hom_from_pq (u₀ : Fin G → ℤ) : MvPolynomial (Fin G) dual_algebraic_closure_Q →+* dual_algebraic_closure_Q := MvPolynomial.eval fun i => u₀ i

structure good_polynomial_structure_valuation_extension_main_theorems (L : intermediate_field_Q_abelian_variety_classification) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : MvPolynomial (Fin G) dual_algebraic_closure_Q)
    (Φ : (MvPolynomial (Fin G) dual_algebraic_closure_Q)[X]) : Prop where
  monic : Φ.Monic
  degree : Φ.natDegree ≤ δ
  rational_linear_map_integrality : coeffs_in_field_and_integral L l ∧ ∀ i, coeffs_in_field_and_integral L (Φ.coeff i)
  leading : is_integral_multiple (ring_hom_from_pq u₀ l) n
  simple : ∃ a b r, (∀ i, coeffs_in_field_and_integral L (coeff a i) ∧ coeffs_in_field_and_integral L (coeff b i)) ∧ a * Φ + b * derivative Φ = C r ∧
    is_integral_multiple (ring_hom_from_pq u₀ r) n

variable [Algebra dual_algebraic_closure_Q ℂ]

abbrev lift_to_extended_index (K : intermediate_field_Q_abelian_variety_classification) : K →+* ℂ := (algebraMap dual_algebraic_closure_Q ℂ).comp (algebraMap K dual_algebraic_closure_Q)

def is_g_invariant_measurable (σ : ℂ ≃+* ℂ) (L : intermediate_field_Q_abelian_variety_classification) : Prop := ∀ c, σ (lift_to_extended_index L c) = lift_to_extended_index L c

def algebraic_over_adjoined {J : Type} (t : J → ℂ) (y : ℂ) : Prop :=
  IsAlgebraic (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range t)) y

def valuation_formula_valuation_extension_main_theorems (s : ultrametric_data) (w : Valuation ℂ ℝ≥0) {J : Type} (T : J → ℂ) : Prop :=
  ∀ P : MvPolynomial J dual_algebraic_closure_Q, w (MvPolynomial.aeval T P) = P.support.sup fun d => s.v (P.coeff d)

def pullback_section_to_ring {F : Type} [Field F] (φ : F) (x : Fin g → F) (χ : F →+* ℂ) (D : Fin g → Derivation dual_algebraic_closure_Q ℂ ℂ) : ℂ :=
  χ φ * (Matrix.of fun k j => D k (χ (x j))).det

structure integral_duality_condition (L : intermediate_field_Q_abelian_variety_classification) (m : ℕ) {J : Type} [Fintype J] (θ θ' : J → dual_algebraic_closure_Q) : Prop where
  rational_linear_map_integrality : ∀ j, θ j ∈ L ∧ IsIntegral ℤ (θ j) ∧ IsIntegral ℤ (m * θ' j)
  one : ∑ j, θ j * θ' j = 1
  zero : ∀ σ : ℂ ≃+* ℂ, ¬is_g_invariant_measurable σ L → ∑ j, σ (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * algebraMap dual_algebraic_closure_Q ℂ (θ' j) = 0

section
variable {W ι : Type} (p : W → ι → ℂ)

def equivariant_ratio_condition (σ : ℂ ≃+* ℂ) (b b' : W) : Prop := ∃ κ : ℂ, (fun i => σ (p b i)) = κ • p b'

def number_field_p_adic_transfer (B : Subfield ℂ) (b : W) : Prop := ∀ i j, p b i / p b j ∈ B

def multiplication_closure_property [Add W] [Fintype ι] (n : ℕ) : Prop := ∃ (S : ι × ι → (ι × ι) × ι × ι → dual_algebraic_closure_Q) (T : ι × ι → ι × ι → dual_algebraic_closure_Q),
  (∀ a t, IsIntegral ℤ (S a t)) ∧ (∀ t a, IsIntegral ℤ (T t a)) ∧ ∀ b c, ∃ y : ι → ℂ,
    (∀ a : ι × ι, p (b + c) a.1 * y a.2 = ∑ t, S a t • (p b t.1.1 * p b t.1.2 * (p c t.2.1 * p c t.2.2))) ∧
    ∀ t : ι × ι, n * (p b t.1 ^ 2 * p c t.2 ^ 2) = ∑ a, T t a • (p (b + c) a.1 * y a.2)

def coordinate_dependence (G : ℕ) : Prop := ∀ e : Option (Option (Fin G)) → ι, ∃ (P : MvPolynomial _ dual_algebraic_closure_Q) (d : ℕ), P ≠ 0 ∧
  P.IsHomogeneous d ∧ ∀ b, MvPolynomial.aeval (p b ∘ e) P = 0

variable (f : Option (Fin G) → ι)

def boltzmann_factor (b : W) (i : ι) : ℂ := p b i / p b (f none)

def image_of_e_as_finset (b : W) (i : Fin G) : ℂ := boltzmann_factor p f b (f (some i))

def spec_map_vanishing (L : intermediate_field_Q_abelian_variety_classification) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : ι → MvPolynomial (Fin G) dual_algebraic_closure_Q)
    (Φ : ι → (MvPolynomial (Fin G) dual_algebraic_closure_Q)[X]) : Prop := ∀ i, good_polynomial_structure_valuation_extension_main_theorems L δ n u₀ (l i) (Φ i) ∧ ∀ b, p b (f none) ≠ 0 →
  (Φ i).eval₂ (MvPolynomial.aeval (image_of_e_as_finset p f b)).toRingHom (MvPolynomial.aeval (image_of_e_as_finset p f b) (l i) * boltzmann_factor p f b i) = 0
end

variable {K : intermediate_field_Q_abelian_variety_classification} (A : proper_integral_group_scheme K)

variable {A} in
def equivalent_under_automorphism (σ : ℂ ≃+* ℂ) (P P' : A.morphism_group (lift_to_extended_index K)) : Prop := ∃ h, A.morphism_group_map (σ : ℂ →+* ℂ) h P = P'

structure abelian_variety_data (L : intermediate_field_Q_abelian_variety_classification) (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ) where
  p : W → ι → ℂ
  down : W →+ A.morphism_group (lift_to_extended_index K)
  up : A.morphism_group (lift_to_extended_index K) → W
  f : Option (Fin G) → ι
  le : K ≤ L
  ne : n ≠ 0
  p_ne_zero_padic_valuation_properties : ∀ b, p b ≠ 0
  down_up : ∀ a, down (up a) = a
  decomposition_mono : ∀ σ, is_g_invariant_measurable σ L → ∀ b, ∃ b', equivariant_ratio_condition p σ b b'
  decomp_closed_sub : ∀ σ, is_g_invariant_measurable σ L → ∀ b b' c c', equivariant_ratio_condition p σ b b' → equivariant_ratio_condition p σ c c' → equivariant_ratio_condition p σ (b - c) (b' - c')
  nonvanishing_at_points : ∀ σ, is_g_invariant_measurable σ L → ∀ b b', equivariant_ratio_condition p σ b b' → equivalent_under_automorphism σ (down b) (down b')
  decomposition_prop : ∀ σ, is_g_invariant_measurable σ L → ∀ a a', equivalent_under_automorphism σ a a' → equivariant_ratio_condition p σ (up a) (up a')
  period_matrix_algebraicity_bound_instance : multiplication_closure_property p n
  dependent : coordinate_dependence p G
  equations : ∃ u₀ l Φ, spec_map_vanishing p f L δ n u₀ l Φ
  build_monic_poly : ∃ b χ, p b (f none) ≠ 0 ∧ AlgebraicIndependent dual_algebraic_closure_Q (image_of_e_as_finset p f b) ∧ prime_avoids_spec_image (down b) χ

def derivation_sum_condition (φ : A.function_field_adjoin) (x : Fin g → A.function_field_adjoin) : Prop :=
  (∀ (P : A.morphism_group (lift_to_extended_index K)) χ, prime_avoids_spec_image P χ →
    ∃ χ', prime_avoids_spec_image (-P) χ' ∧ ∀ y, χ' y ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range χ)) ∧
  ∀ (P R : A.morphism_group (lift_to_extended_index K)) χ χ' (B : IntermediateField dual_algebraic_closure_Q ℂ), prime_avoids_spec_image P χ → prime_avoids_spec_image R χ' → (∀ y, χ' y ∈ B) →
    AlgebraicIndependent B (χ ∘ x) → ∃ ζ, prime_avoids_spec_image (P + R) ζ ∧
      (∀ y, ζ y ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range χ ∪ Set.range χ')) ∧ ∀ D : Fin g → Derivation dual_algebraic_closure_Q ℂ ℂ,
        (∀ k y, D k (χ' y) = 0) → pullback_section_to_ring φ x ζ D = pullback_section_to_ring φ x χ D ∨ pullback_section_to_ring φ x ζ D = -pullback_section_to_ring φ x χ D

omit [Algebra dual_algebraic_closure_Q ℂ]

def covering_space_lift_exists (c : ℕ → ℕ → ℕ) : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.galois_triviality_on_torsion w) → A.dim ≠ 0 →
    ∃ (_ : Algebra dual_algebraic_closure_Q ℂ) (L : intermediate_field_Q_abelian_variety_classification) (_ : NumberField L) (W ι : Type) (_ : AddCommGroup W) (_ : Fintype ι)
      (G δ n : ℕ), Nonempty (abelian_variety_data A L W ι G δ n) ∧ Fintype.card ι * δ ≤ c A.dim (finrank ℚ K) ∧
        max (Real.log n) (Real.log |(discr L : ℝ)|) ≤ c A.dim (finrank ℚ K) *
          (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
