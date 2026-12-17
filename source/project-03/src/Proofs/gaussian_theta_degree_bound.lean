module
public import Proofs.sparse_poly_ops
public import Proofs.height_discriminant_bounds_2
public import Proofs.cone_data_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Height Module height_bound_roth_theorem

section section_scope_11

variable {𝒞 : Cone} {d₀ d' : ℕ}

variable (𝒞 d') in
abbrev index_type_abbrev_gaussian_theta_transformations (coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  Fin d' ⊕ ({G // G ∈ coeff_invert_map} × Fin d') ⊕ Fin d'

variable (𝒞 d') in
abbrev case_analysis_sum_type (coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  (Bool × index_type_abbrev_gaussian_theta_transformations 𝒞 d' coeff_invert_map) ⊕ index_type_B 𝒞 d' ⊕ Fin 3

def build_polynomial_by_case (coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g : ℕ) (c : Bool) :
    index_type_abbrev_gaussian_theta_transformations 𝒞 d' coeff_invert_map → base_ring_multivariate_polynomial 𝒞 d₀ d'
  | Sum.inl k => extract_coefficients_gaussian_theta_transformations c ((monic_polynomial_degree_d0 c).comp (poly_from_X_values c)) k
  | Sum.inr (Sum.inl (G, k)) => extract_coefficients_gaussian_theta_transformations c (aeval (evaluation_pair c) G.1) k
  | Sum.inr (Sum.inr k) => extract_coefficients_gaussian_theta_transformations c
      (∑ f, poly_from_phi c f * aeval (evaluation_pair c) (𝒞.W f) ^ g - poly_from_X_values_c c ^ g) k

def lift_polynomial_by_case (coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g e a a' : ℕ) :
    case_analysis_sum_type 𝒞 d' coeff_invert_map → base_ring_multivariate_polynomial 𝒞 d₀ d'
  | Sum.inl (c, i) => lift_element_gaussian_theta_transformations (build_polynomial_by_case coeff_invert_map g c i)
  | Sum.inr (Sum.inl i) => lift_element_gaussian_theta_transformations (gen_family_B i)
  | Sum.inr (Sum.inr i) => relation_family g e a a' i

end section_scope_11

def equivalence_of_vanishing_prop : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    Ideal.span (coeff_invert_map : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I →
    (∀ ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ, ζ (den true) ≠ 0 → ζ (den false) ≠ 0 → ζ inject_unit ≠ 0 →
      ((∀ i, eval ζ (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, eval ζ (lift_polynomial_by_case (d₀ := d₀) (d' := d') coeff_invert_map g e a a' i) = 0)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
      (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S),
      IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      ((∀ i, aeval x (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, aeval x (lift_polynomial_by_case (d₀ := d₀) (d' := d') coeff_invert_map g e a a' i) = 0)

def bounded_degree_bound_gaussian_theta_transformations (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    coeff_invert_map.card ≤ N → (∀ G ∈ coeff_invert_map, G.totalDegree ≤ N ∧ ∀ m, |G.coeff m| ≤ N) →
    Fintype.card 𝒞.θ ≤ N → Fintype.card 𝒞.η ≤ N → Fintype.card 𝒞.Φ ≤ N → 𝒞.k₁ ≤ N →
    (∀ y, 𝒞.wt y ≤ N) → (∀ f, (𝒞.W f).totalDegree ≤ N ∧ ∀ m, |(𝒞.W f).coeff m| ≤ N) →
    (𝒞.Δ α).totalDegree ≤ N → (∀ m, |(𝒞.Δ α).coeff m| ≤ N) →
    d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N →
    bounded_integer_polynomial_family (lift_polynomial_by_case (d₀ := d₀) (d' := d') coeff_invert_map g e a a') (F N a a') ∧
      (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).totalDegree ≤ F N a a' ∧
      ∀ m, |(discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).coeff m| ≤ F N a a'

def exists_computable_degree_bound : Prop :=
  ∃ F : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => F x.1 x.2.1 x.2.2) ∧
    bounded_degree_bound_gaussian_theta_transformations F

def witt_vector_existence_prop (a' p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N → b ≤ N →
    ∀ (p : ℕ) [Fact p.Prime], p₀ N a < p → a * b ≤ p →
    ∀ P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth, 𝒞.weighted_homogeneity_condition p g e b P →
      ∀ c : Bool, ∃ R, factorization_property_gaussian_theta_transformations (d₀ := d₀) (d' := d') p g a b (a' N a) a₀ c P R

def exists_computable_witt_bound_gaussian_theta_transformations_2 : Prop :=
  ∃ a' p₀ : ℕ → ℕ → ℕ, Computable₂ a' ∧ Computable₂ p₀ ∧ witt_vector_existence_prop a' p₀

def witt_vector_evaluation_coincidence : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth), 𝒞.weighted_homogeneity_condition p g e b P →
    ∀ R R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d'),
      factorization_property_gaussian_theta_transformations p g a b a' a₀ true P R → factorization_property_gaussian_theta_transformations p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S),
        (∀ i, aeval x (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X (inject_fin_six 1)) * R) =
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X (inject_fin_six 0)) * R')

def witt_vector_nonvanishing_gaussian_theta_transformations_2 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth), 𝒞.weighted_homogeneity_condition p g e b P →
    ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d'), factorization_property_gaussian_theta_transformations p g a b a' a₀ true P R →
    ∀ (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ : Fin d' → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      (∀ i, aeval x (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (monic_polynomial_degree_dprime true).map (eval_ring_hom_to_witt x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (mapped_evaluation true x (ρ σ)) (P f) ≠ 0) →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x R ≠ 0

def height_bound_with_specialization (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d n : ℕ), 𝒞.bounded_size_condition N → 0 < g → g ≤ N → e ≤ N → d ≤ N →
    ∀ a : ℕ, a₁ n ≤ a → ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A),
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) → aeval (𝒞.cone_combined_map t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + 1 / (n + 1 : ℝ)) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) +
          C N n a a' < g * (logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / d') →
      ∃ ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (inject_fin_six 2) ∧
        (∀ l, bounded_height_framework.negation_vector (ζ l) ≤ C N n a a' * (logHeight t / d₀ + 1)) ∧
        (∀ l, matches_bool_top true l → bounded_height_framework.negation_vector (ζ l) ≤ bounded_height_framework.negation_vector (ζ (den true)) + C N n a a') ∧
        a' * bounded_height_framework.negation_vector (ζ (den true)) + a * (logHeight t / d₀) / (2 * (n + 1)) ≤
          Real.log ((ζ (inject_fin_six 2) : ℤ) : ℝ)

def exists_computable_height_bound_gaussian_theta_transformations : Prop :=
  ∃ (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable a₁ ∧
    Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ height_bound_with_specialization a₁ C

section bound_growth_estimate

open table_data

def exists_bounded_division_data (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.bounded_size_condition N → g ≤ N → d ≤ N → K ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.cone_satisfaction d K a₀ α t y →
      ∃ D : table_data 𝒞 L L', D.moment_condition g t y ∧ D.height_bound_condition_cone_data_arithmetic_conditions (F N) t y ∧
        logHeight ![(1 : L'), D.l_prime] / finrank ℚ L' ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        logHeight ![(1 : L), D.sc_nnreal] / finrank ℚ L ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.lift_to_away_den t y v] / finrank ℚ L' ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def logarithmic_specialization_bound (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.bounded_size_condition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : table_data 𝒞 L L'), 𝒞.cone_satisfaction d K a₀ α t y →
      D.moment_condition g t y → D.height_bound_condition_cone_data_arithmetic_conditions C₀ t y →
      logHeight ![(1 : L'), D.l_prime] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), D.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.lift_to_away_den t y v] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      ∃ ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.divisor_data_condition _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        ∀ l, matches_bool_top true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp (F N)

def prime_set_log_bound (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.bounded_size_condition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : table_data 𝒞 L L') (n : ℤ), 𝒞.cone_satisfaction d K a₀ α t y →
      D.moment_condition g t y → D.height_bound_condition_cone_data_arithmetic_conditions C₀ t y →
      logHeight ![(1 : L'), D.l_prime] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), D.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.lift_to_away_den t y v] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      0 < n → Real.log n ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.good_outside_finset S n t y ∧
        ∑ q ∈ S, Real.log q ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def refined_division_data_bound_gaussian_theta_transformations_2 (c₀ F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.bounded_size_condition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N → 0 < c₀ N ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : table_data 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.cone_satisfaction d K a₀ α t y → D.moment_condition g t y → D.height_bound_condition_cone_data_arithmetic_conditions C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.lift_to_away_den t y v] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.good_outside_finset S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      ∃ nonvanishing_product_condition_index_type : table_data 𝒞 L L', nonvanishing_product_condition_index_type.moment_condition g t y ∧ nonvanishing_product_condition_index_type.good_reduction_condition_cone_data_arithmetic_conditions S (c₀ N) t y ∧
        logHeight ![(1 : L'), nonvanishing_product_condition_index_type.l_prime] / finrank ℚ L' ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        logHeight ![(1 : L), nonvanishing_product_condition_index_type.sc_nnreal] / finrank ℚ L ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        logHeight ![(1 : L), nonvanishing_product_condition_index_type.s / D.s] / finrank ℚ L ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.lift_to_away_den t y v] / finrank ℚ L' ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) ∧
        logHeight ![(1 : L'), nonvanishing_product_condition_index_type.G] / finrank ℚ L' ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.A f] / finrank ℚ L' ≤ F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def auxiliary_bound_with_prime_set (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.bounded_size_condition N → g ≤ N → d ≤ N →
    K ≤ N → C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (nonvanishing_product_condition_index_type : table_data 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.cone_satisfaction d K a₀ α t y → nonvanishing_product_condition_index_type.moment_condition g t y → nonvanishing_product_condition_index_type.good_reduction_condition_cone_data_arithmetic_conditions S c₀ t y →
      logHeight ![(1 : L'), nonvanishing_product_condition_index_type.l_prime] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), nonvanishing_product_condition_index_type.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      (∀ v, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.lift_to_away_den t y v] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      logHeight ![(1 : L'), nonvanishing_product_condition_index_type.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      (∀ f, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.A f] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      ∃ ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, nonvanishing_product_condition_index_type.divisor_data_condition _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ F N c₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        ∀ l, matches_bool_top false l → bounded_height_framework.negation_vector (ζ l) ≤ F N c₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def auxiliary_bound_two_data_sets (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.bounded_size_condition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D nonvanishing_product_condition_index_type : table_data 𝒞 L L'), 𝒞.cone_satisfaction d K a₀ α t y →
      D.moment_condition g t y → nonvanishing_product_condition_index_type.moment_condition g t y →
      logHeight ![(1 : L'), D.l_prime] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L'), nonvanishing_product_condition_index_type.l_prime] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), D.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), nonvanishing_product_condition_index_type.s / D.s] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      ∃ ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, pair_height_conditions _ _ D nonvanishing_product_condition_index_type ζ ∧
        ∀ l : index_type_reduced (finrank ℚ L) (finrank ℚ L'), bounded_height_framework.negation_vector (ζ (Sum.inr (Sum.inl l))) ≤
          F N * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def auxiliary_nonzero_determinant_bound (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.bounded_size_condition N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D nonvanishing_product_condition_index_type : table_data 𝒞 L L') (n sc_J_pow_floor : ℤ),
      𝒞.cone_satisfaction d K a₀ α t y → D.moment_condition g t y → nonvanishing_product_condition_index_type.moment_condition g t y →
      logHeight ![(1 : L), D.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), nonvanishing_product_condition_index_type.sc_nnreal] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L'), nonvanishing_product_condition_index_type.G] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      logHeight ![(1 : L), nonvanishing_product_condition_index_type.s / D.s] / finrank ℚ L ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      0 < n → 0 < sc_J_pow_floor → Real.log n ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      Real.log sc_J_pow_floor ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      ratio_quantity D nonvanishing_product_condition_index_type n sc_J_pow_floor g e a a' ≠ 0 ∧
        logHeight₁ (ratio_quantity D nonvanishing_product_condition_index_type n sc_J_pow_floor g e a a') ≤ F N * (a + a' + 1) * (normalized_log_height_gaussian_theta_transformations_2 t + 1)

def auxiliary_log_inequality_with_prime_set (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.bounded_size_condition N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ, 0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D nonvanishing_product_condition_index_type : table_data 𝒞 L L') (n sc_J_pow_floor : ℤ) (S : Finset ℕ),
      𝒞.cone_satisfaction d K a₀ α t y → D.moment_condition g t y → D.height_bound_condition_cone_data_arithmetic_conditions C₀ t y →
      (∀ q ∈ S, q.Prime) → D.good_outside_finset S n t y → 0 < n →
      nonvanishing_product_condition_index_type.moment_condition g t y → nonvanishing_product_condition_index_type.good_reduction_condition_cone_data_arithmetic_conditions S c₀ t y → 0 < sc_J_pow_floor →
      (∀ q ∈ S, padicValInt q sc_J_pow_floor ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L') - e * normalized_log_height_gaussian_theta_transformations_2 t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * normalized_log_height_gaussian_theta_transformations_2 t -
          F N c₀ * (a + a' + 1) ≤
        Real.log (smooth_part_product S (ratio_quantity D nonvanishing_product_condition_index_type n sc_J_pow_floor g e a a').num)

def exists_computable_bound_single_arg : Prop := ∃ F : ℕ → ℕ, Computable F ∧ exists_bounded_division_data F

def exists_computable_bound_single_arg_v2 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ logarithmic_specialization_bound F

def exists_computable_bound_single_arg_v3 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ prime_set_log_bound F

def exists_computable_pair_bound : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ refined_division_data_bound_gaussian_theta_transformations_2 c₀ F

def exists_computable_bound_two_args : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ auxiliary_bound_with_prime_set F

def exists_computable_bound_single_arg_v4 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ auxiliary_bound_two_data_sets F

def exists_computable_bound_single_arg_v5 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ auxiliary_nonzero_determinant_bound F

def exists_computable_bound_two_args_v2_gaussian_theta_transformations_2 : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ auxiliary_log_inequality_with_prime_set F

def implies_exists_computable_bound_v1 : Prop :=
  exists_computable_growth_gaussian_theta_transformations_7 → exists_computable_growth_gaussian_theta_transformations_4 → exists_computable_growth_auxiliary_bound → exists_computable_growth_cone_extension_gaussian_theta_transformations_3 →
    exists_computable_growth_gaussian_theta_transformations_3 → exists_computable_bound_single_arg

def implies_exists_computable_bound_v2 : Prop :=
  exists_computable_growth_separated_element → exists_computable_growth_minpoly_height_gaussian_theta_transformations_2 → exists_computable_bound_single_arg_v2

def implies_exists_computable_bound_v3 : Prop := exists_computable_growth_minpoly_height_gaussian_theta_transformations_2 → exists_computable_bound_single_arg_v3

def implies_exists_computable_pair_bound : Prop :=
  exists_computable_pair_satisfying_condition → exists_computable_growth_gaussian_theta_transformations_5 → exists_computable_growth_gaussian_theta_transformations_6 → exists_computable_growth_cone_extension_gaussian_theta_transformations_3 →
    exists_computable_growth_gaussian_theta_transformations_3 → exists_computable_pair_bound

def conjecture_a_gaussian_theta_transformations : Prop := exists_computable_growth_separated_element → exists_computable_growth_minpoly_height_gaussian_theta_transformations_2 → exists_computable_bound_two_args

def conjecture_b_gaussian_theta_transformations : Prop := exists_computable_growth_minpoly_height_gaussian_theta_transformations_2 → exists_computable_bound_single_arg_v4

def conjecture_c_gaussian_theta_transformations : Prop := exists_computable_growth_minpoly_height_gaussian_theta_transformations_2 → exists_computable_bound_single_arg_v5

def conjecture_d_gaussian_theta_transformations : Prop :=
  exists_computable_growth_gaussian_theta_transformations_2 → exists_computable_bound_single_arg → exists_computable_bound_single_arg_v2 → exists_computable_bound_single_arg_v3 →
    exists_computable_pair_bound → exists_computable_bound_two_args → exists_computable_bound_single_arg_v4 → rational_bezout_existence → exists_computable_bound_single_arg_v5 →
    exists_computable_bound_two_args_v2_gaussian_theta_transformations_2 → polynomial_vanishing_nonvanishing → exists_computable_height_bound_gaussian_theta_transformations

end bound_growth_estimate

def computable_bound_property_gaussian_theta_transformations (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b N : ℕ) (p₀ : ℕ → ℕ), 𝒞.bounded_size_condition N → 0 < g → g ≤ N → e ≤ N → b ≤ N →
    𝒞.cone_witt_vector_condition g e b p₀ → ∀ d n : ℕ, p₀ d ≤ N →
      𝒞.algebraic_height_bounds_2 g e d (1 / (n + 1 : ℝ)) fun D _ => g * D + C N d n

def exists_computable_bound_gaussian_theta_transformations : Prop :=
  ∃ C : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) ∧
    computable_bound_property_gaussian_theta_transformations C

def conjecture_e_gaussian_theta_transformations : Prop :=
  p_adic_bound_existence → equivalence_of_vanishing_prop → exists_computable_degree_bound →
    root_factorization_over_alg_closed → exists_computable_witt_bound_gaussian_theta_transformations_2 → witt_vector_evaluation_coincidence → witt_vector_nonvanishing_gaussian_theta_transformations_2 →
    cone_admissibility_from_vanishing_gaussian_theta_transformations_3 → exists_computable_height_bound_gaussian_theta_transformations → cone_bound_transfer_gaussian_theta_transformations → exists_computable_growth_gaussian_theta_transformations_2 →
    exists_computable_bound_gaussian_theta_transformations

def conjecture_f : Prop :=
  computable_cone_existence → exists_computable_bound_gaussian_theta_transformations → exists_computable_growth_cone_frame_gaussian_theta_transformations_3 → spans_equal_under_embedding_gaussian_theta_transformations_2 →
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ uniform_height_bound_fixed_g M₀ C

end bounded_height_framework.gaussian_theta_transformations
