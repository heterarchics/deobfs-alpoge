import Proofs.measure_filter_approximation
import Proofs.ideal_rank_axioms

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

structure degree_bound_structure (A : mass_structure) {ι κ : Type} [Fintype κ] (p : Ideal (place_type_measure_minkowski_constructions ι)) (d : ℕ) (S : ℕ → κ → place_type_measure_minkowski_constructions ι) (η : (ι → ℂ) → ℝ) (g : place_type_measure_minkowski_constructions ι) (c : ℝ) : Prop where
  two : 2 ≤ d ∧ g ∉ p
  sub : ∀ l, Sub (card_product_bound_T p (S 0) ^ d ^ l) (card_product_bound_T p (S l)) ∧ card_product_bound_T p (S l) ≤ card_product_bound_T p (S 0) ^ d ^ l
  ht : ∀ x ∈ zero_set_of_ideal p, eval x g ≠ 0 → 0 ≤ η x ∧ ∀ l, ev (S l) x ≠ 0 ∧ |A.h (ev (S l) x) - d ^ l * η x| ≤ c
def main_height_theorem_statement : Prop := ∀ (A : mass_structure) (ι I : Type) [Fintype ι] [Fintype I] d (C : I → homogeneous_dynamical_system d) (s : ∀ i, (C i).κ → place_type_measure_minkowski_constructions ι),
  (∀ (τ : is_good_transform) l z k, ev (iterated_power_tower_bounded_height_finiteness τ (to_function C s l)) z k = ∏ i, (ev (iterated_power_tower_bounded_height_finiteness τ (C i).F))^[l] (ev (iterated_power_tower_bounded_height_finiteness τ (s i)) z) (k i)) ∧ ∀ p : Ideal (place_type_measure_minkowski_constructions ι), p.IsPrime → is_pull_family p C s →
    let η := fun x => ∑ i, place_product_bound A (C i) (ev (s i) x); ∃ g c, degree_bound_structure A p d (to_function C s) η g c ∧ ∀ p' : Ideal (place_type_measure_minkowski_constructions ι), p ≤ p' → g ∉ p' → sum_is_type_fn A p' C s = gen p' ⊓ comap η (𝓝 0)
def conj_prop_canonical_height_and_annihilator_conjectures_2 : Prop := axiom_prime_ideal_properties → height_axiom_system_complex_height_admissible_measure → theta_submodule → height_bound_via_algebraic_map_derivation_approximation_framework → omitted_set_continuity → main_height_theorem_statement → hypothesis_a → exists_torsion_bound
def dynamical_height_existence : Prop := ∀ (κ : Type) [Fintype κ] d (F : κ → place_type_measure_minkowski_constructions κ) (K : Set (κ → ℂ)), 2 ≤ d → (∀ k, (F k).IsHomogeneous d) → IsClosed K → (∀ x ∈ K, ev F x ∈ K ∧ (ev F x = 0 → x = 0) ∧ ∀ c : ℂ, c • x ∈ K) →
  ContinuousOn (subring_of_pairs F d) (K \ {0}) ∧ ∃ c : NNReal, ∀ l, LipschitzOnWith (c ^ l) (fun x => ‖(ev F)^[l] x‖⁻¹ • (ev F)^[l] x) (K ∩ Metric.sphere 0 1) ∧
    ∀ x ∈ K, x ≠ 0 → |Real.log ‖(ev F)^[l] x‖ - d ^ l * subring_of_pairs F d x| ≤ c ∧ subring_of_pairs F d (ev F x) = d * subring_of_pairs F d x ∧ ∀ a : ℂ, a ≠ 0 → subring_of_pairs F d (a • x) = subring_of_pairs F d x + Real.log ‖a‖
abbrev polarization_compatibility_structure (r : ℕ) (κ : Type) (l : ℕ) := Fin (r + 1) → κ → Fin (2 ^ l ^ 2) × Fin (2 ^ l ^ 2)
def induction_scheme_over_fields (P : ∀ (_ : mass_structure) {ι κ : Type} [Fintype ι] [Fintype κ], Ideal (place_type_measure_minkowski_constructions ι) → ℕ → ℕ → (ℕ → κ → place_type_measure_minkowski_constructions ι) → ((ι → ℂ) → ℝ) → Prop) : Prop :=
  ∀ (A : mass_structure) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (place_type_measure_minkowski_constructions ι)) r d (S : ℕ → κ → place_type_measure_minkowski_constructions ι) η g c, tree_node_tree_pullback_submodule p r → degree_bound_structure A p d S η g c → growth_param_conditions p (S 0) → P A p r d S η
def ideal_growth_condition : Prop := induction_scheme_over_fields fun _ _ _ _ _ p r d S _ => (∀ j, growth_param_conditions p (S j) ∧ ∀ δ, asymptotic_growth_condition (card_product_bound_T p (S 0)) r δ → asymptotic_growth_condition (card_product_bound_T p (S j)) r (d ^ (j * r) * δ)) ∧
  ∀ B : rational_submodule p, B.FG → ∃ u > 0, ∀ j, Sub (B ^ d ^ j) (card_product_bound_T p (S j) ^ u)
def measurable_encoding_and_tendsto : Prop := (∀ (ι : Type) [Fintype ι] u, ∃ (f : Fin 2 → place_type_measure_minkowski_constructions ι) (c : is_good_transform → Fin 2), Measurable c ∧ (∀ k, (f k).totalDegree ≤ 1) ∧
    ∀ (b : ℕ) (t : NNRat) τ, test_data.at ⟨1, ![f (c τ)], ![b + 1], t⟩ τ = B_lt_C u b t) ∧ (∀ S T, zero_density S → zero_density T → zero_density (S ∪ T)) ∧ (∀ S T, S ⊆ T → zero_density T → zero_density S) ∧
  ∀ (a : ℕ → ℝ) c, (∀ n, a n ∈ Set.Icc 0 c) → (∀ δ > 0, zero_density {n | δ < a n}) → Tendsto (step_mean · a) atTop (𝓝 0)
def ideal_power_divisor_bound_and_lipschitz_product : Prop := (∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (place_type_measure_minkowski_constructions ι)) (s : κ → place_type_measure_minkowski_constructions ι) (q : κ' → place_type_measure_minkowski_constructions ι) n (τ : is_good_transform), card_product_bound_T p s ^ (n + 1) ≤ card_product_bound_T p q * card_product_bound_T p s ^ n →
    ∃ c : ℝ, ∀ z ∈ zero_set_of_ideal (map_ideal_by_equiv τ p), ‖ev (iterated_power_tower_bounded_height_finiteness τ s) z‖ ≤ c * ‖ev (iterated_power_tower_bounded_height_finiteness τ q) z‖) ∧ ∀ (X I : Type) [MetricSpace X] [Fintype I] (μ : I → Type) [∀ i, Fintype (μ i)] (D : Set X)
  (γ : ∀ i, X → μ i → ℂ) (L : NNReal), let Γ := fun x (k : ∀ i, μ i) => ∏ i, γ i x (k i)
    (∀ x, ‖Γ x‖ = ∏ i, ‖γ i x‖) ∧ ((∀ i, LipschitzOnWith L (fun x => ‖γ i x‖⁻¹ • γ i x) D) → LipschitzOnWith (Fintype.card I * L) (fun x => ‖Γ x‖⁻¹ • Γ x) D)
def approximation_with_finite_order_perturbation : Prop := induction_scheme_over_fields fun A ι κ _ _ p r d S η => ∀ δ (ν : Measure (Fin r → ℂ)) c, (gen p ⊓ comap η (𝓝 0)).NeBot → asymptotic_growth_condition (card_product_bound_T p (S 0)) r δ → reduction_structure_residue_map_module_structure ν c → ∃ b : ℝ, ∀ l (a : polarization_compatibility_structure r κ l),
  ∃ (ζ : Fin (r + 1) → κ → ℂ) (m : character_to_measure_map ι), let q := fun i => ∑ k, (8 * Fintype.card κ * (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) + ζ i k) • S l k
    (∀ i k, IsOfFinOrder (ζ i k)) ∧ growth_param_conditions p q ∧ (∃ n, card_product_bound_T p (S l) ^ (n + 1) ≤ card_product_bound_T p q * card_product_bound_T p (S l) ^ n) ∧ (∀ τ, measure_factorization (map_ideal_by_equiv τ p) (iterated_power_tower_bounded_height_finiteness τ q) ν (d ^ (l * r) * δ) (m τ) ∧
      ∀ g ∉ map_ideal_by_equiv τ p, m τ {z | eval z g = 0} = 0) ∧
      ∀ j ≤ l, lower_bound_eventually A p (S j) (b + b * l ^ 2 * d ^ j / d ^ l) m
def gamma_linear_action_condition {ι : Type} (m : ℕ → Measure (ι → ℂ)) (μ : Measure (ι → ℂ)) : Prop := ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))
def weak_convergence_support_and_bounded_function : Prop := ∀ (ι : Type) [Fintype ι] (m : ℕ → Measure (ι → ℂ)) μ (φ : (ι → ℂ) → ℝ) (Z : Set (ι → ℂ)), (∀ l, IsProbabilityMeasure (m l)) → IsProbabilityMeasure μ → gamma_linear_action_condition m μ → IsClosed Z →
  ((∀ l, m l Zᶜ = 0) → μ Zᶜ = 0) ∧ (μ Z = 0 → Measurable φ → (∃ c, ∀ z, |φ z| ≤ c) → ContinuousOn φ Zᶜ → Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ)))
def uniform_integral_bounds_and_log_growth : Prop := induction_scheme_over_fields fun A ι _ _ _ p _ d S _ => (∀ ψ : test_data ι, ∃ c : ℝ, ∀ j η m m', lower_bound_eventually A p (S j) η m → lower_bound_eventually A p (S j) η m' →
    ∫ τ, |∫ z, ψ.at τ z ∂m τ - ∫ z, ψ.at τ z ∂m' τ| ∂A.P ≤ c * Real.sqrt (η / d ^ j)) ∧
  ∀ f : place_type_measure_minkowski_constructions ι, ∃ c : ℝ, ∀ η m (b : ℕ), lower_bound_eventually A p (S 0) η m → (∫ τ, ∫ z, test_data.at ⟨1, ![f], ![b + 1], 1⟩ τ z ∂m τ ∂A.P) * Real.log (b + 1) ≤ c * (η + 1)
def probabilistic_limit_selection : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ → Type) [∀ l, Fintype (B l)] (a₀ : ∀ l, B l)
  (m : ∀ l, B l → Ω → Measure (ι → ℂ)) (ε : ℕ → ℝ), Summable ε → (∀ l a ω, IsProbabilityMeasure (m l a ω)) → let I := fun l a u b t ω => ∫ z, B_lt_C u b t z ∂m l a ω
  (∀ u b t, ∃ c : ℝ, ∀ l a, AEMeasurable (I l a u b t) P ∧ ∀ a', ∫ ω, |I l a u b t ω - I (l + 1) a' u b t ω| ∂P ≤ c * ε l) →
  (∀ u, ∃ c : ℝ, ∀ l a b, (∫ ω, I l a u b 1 ω ∂P) * Real.log (b + 1) ≤ c) → ∀ᵐ ω ∂P, ∃ μ, IsProbabilityMeasure μ ∧ gamma_linear_action_condition (fun l => m l (a₀ l) ω) μ ∧
    ∀ G : ∀ l, Set (B l), (∀ᶠ l in atTop, Fintype.card (B l) ≤ 2 * (G l).ncard) → ∃ a : ∀ l, B l, (∀ᶠ l in atTop, a l ∈ G l) ∧ gamma_linear_action_condition (fun l => m l (a l) ω) μ
def measure_limit_preservation : Prop := inductive_property_on_zero_sets fun ι _ p _ => ∀ (A : mass_structure) (κ : Type) [Fintype κ] (s : κ → place_type_measure_minkowski_constructions ι) η (m : ℕ → character_to_measure_map ι) (μ : character_to_measure_map ι), growth_param_conditions p s → (∀ l, lower_bound_eventually A p s η (m l)) →
  (∀ᵐ τ ∂A.P, IsProbabilityMeasure (μ τ) ∧ gamma_linear_action_condition (m · τ) (μ τ) ∧ ∀ g ∉ map_ideal_by_equiv τ p, m 0 τ {z | eval z g = 0} = 0) →
    lower_bound_eventually A p s η μ ∧ ∀ᵐ τ ∂A.P, ∀ g ∉ map_ideal_by_equiv τ p, μ τ {z | eval z g = 0} = 0
def equidistribution_via_test_functions : Prop := induction_scheme_over_fields fun A ι _ _ _ p _ _ S η => ∀ c μ, (∀ j, lower_bound_eventually A p (S j) c μ) → ∀ (ψ : test_data ι), ∀ δ > 0, ∃ (ρ : ℕ) (β : Fin ρ → place_type_measure_minkowski_constructions ι) (g : place_type_measure_minkowski_constructions ι), g ∉ p ∧ period_lift_condition β (zero_set_of_ideal p) ∧
  ∃ ε > 0, ∀ χ, Measurable χ → (∀ τ, |χ τ| ≤ 1) → ∀ T, period_lift_condition β T → (∀ x ∈ T, x ∈ zero_set_of_ideal p ∧ eval x g ≠ 0 ∧ η x < ε) → ∃ x ∈ T, distance_p1X_2L A μ χ ψ x ≤ δ
def uniform_log_norm_convergence : Prop := lattice_point_counting_bound_complex_height_admissible_measure → ∀ r (κ : Type) [Fintype κ] d (D : Set (Fin r → ℂ)) (γ : ℕ → (Fin r → ℂ) → κ → ℂ) (u : (Fin r → ℂ) → ℝ) (c : NNReal) (i : ℂ), 2 ≤ d → IsCompact D → i ^ 2 = -1 →
  (∀ l, LipschitzOnWith (c ^ (l + 1)) (fun z => ‖γ l z‖⁻¹ • γ l z) D ∧ ∀ z ∈ D, γ l z ≠ 0 ∧ |Real.log ‖γ l z‖ - (d : ℕ) ^ l * u z| ≤ c) →
  ∃ G : ∀ l, Set (polarization_compatibility_structure r κ l), (∀ᶠ l in atTop, Fintype.card (polarization_compatibility_structure r κ l) ≤ 2 * (G l).ncard) ∧ ∀ (a : ∀ l, polarization_compatibility_structure r κ l) (ζ : ℕ → Fin (r + 1) → κ → ℂ), (∀ᶠ l in atTop, a l ∈ G l) → (∀ l j k, ‖ζ l j k‖ = 1) →
    TendstoUniformlyOn (fun l z => Real.log ‖fun j => ∑ k, (8 * Fintype.card κ * (((a l j k).1 : ℕ) + ((a l j k).2 : ℕ) * i) + ζ l j k) * γ l z k‖ / d ^ l) u atTop D
def main_theorem_implication_chain_complex_height_admissible_measure_3 : Prop := axiom_prime_ideal_properties → height_bound_via_algebraic_map_derivation_approximation_framework → ideal_growth_condition → measurable_encoding_and_tendsto → ideal_power_divisor_bound_and_lipschitz_product → ring_homomorphism_invariance_complex_height_admissible_measure → lattice_point_counting_bound_complex_height_admissible_measure → main_height_theorem_statement → dynamical_height_existence → approximation_with_finite_order_perturbation → uniform_integral_bounds_and_log_growth → probabilistic_limit_selection → measure_limit_preservation → equidistribution_via_test_functions → uniform_log_norm_convergence → is_good_uniformization
def secondary_implication_chain_complex_height_admissible_measure : Prop := axiom_prime_ideal_properties → measurable_encoding_and_tendsto → character_eigenvalue_prop → evaluation_limit_property
def tertiary_implication_chain : Prop := axiom_prime_ideal_properties → height_axiom_system_complex_height_admissible_measure → L_function_equivalence
def subsequence_convergence_with_bounded_error : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ → Ω → Measure (ι → ℂ)) (μ : Ω → Measure (ι → ℂ)) (S : Set ℕ)
  (D : ℕ → Ω → ℝ≥0∞) (B : ℝ), (∀ n ω, IsProbabilityMeasure (m n ω)) → (∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) → zero_density Sᶜ → (∀ n, AEMeasurable (D n) P ∧ ∫⁻ ω, D n ω ∂P ≤ .ofReal B) →
  (∀ u b t, let e := fun n ω => |∫ z, B_lt_C u b t z ∂m n ω - ∫ z, B_lt_C u b t z ∂μ ω|; (∀ n ∈ S, AEMeasurable (e n) P) ∧ ∀ δ > 0, zero_density {n ∈ S | δ < ∫ ω, e n ω ∂P}) →
  ∀ᵐ ω ∂P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, step_mean (N j) (fun n => (D n ω).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => step_mean (N j) fun n => |∫ z, φ z ∂m n ω - ∫ z, φ z ∂μ ω|) atTop (𝓝 0)
def main_implication_1_analytic_structural_axioms : Prop := axiom_prime_ideal_properties → measurable_encoding_and_tendsto → height_axiom_system_complex_height_admissible_measure → number_theoretic_transfer → height_bound_via_algebraic_map_derivation_approximation_framework → main_height_theorem_statement → evaluation_limit_property → equidistribution_via_test_functions → L_function_equivalence → subsequence_convergence_with_bounded_error → spectral_data_statement

def derivation_jacobi_bound_scheme (P : ∀ (_ : mass_structure) {I Ω : Type} [Fintype I] [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → homogeneous_dynamical_system d), (∀ i, (C i).κ → Ω) → Prop) : Prop :=
  ∀ (A : mass_structure) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → homogeneous_dynamical_system d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d → (∀ i, y i ≠ 0 ∧ (C i).J ≤ reduction_valuation_roth.witt_ideal ℂ (y i)) → P A C y
def automorphism_preserves_coefficients : Prop := derivation_jacobi_bound_scheme fun A _ Ω _ _ _ _ C y => ∀ (ι : Type) [Fintype ι] (x : ι → Ω) (s : ∀ i, (C i).κ → place_type_measure_minkowski_constructions ι) (c : _ → Ω), (∀ i, c i ≠ 0 ∧ (fun k => aeval x (s i k)) = c i • y i) →
  is_pull_family (reduction_valuation_roth.witt_ideal ℂ x) C s ∧ ((sum_is_type_fn A (reduction_valuation_roth.witt_ideal ℂ x) C s).NeBot ↔ choice_admissibility A C y)
def bounded_search_properties : Prop := inductive_property_on_zero_sets fun ι _ p _ => ∀ A : mass_structure, ∃ c, ∃ᶠ x in gen p, A.h (ev (regular_add_scalar ι) x) ≤ c
def equal_case_conclusion : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (y : κ → Ω),
  reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (Set.range x ∪ Set.range y) = reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (Set.range x) + reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (Set.range y) → ∀ (S : Set (ι → ℂ)) (T : Set (κ → ℂ)), (∃ᶠ a in gen (reduction_valuation_roth.witt_ideal ℂ x), a ∈ S) → (∃ᶠ b in gen (reduction_valuation_roth.witt_ideal ℂ y), b ∈ T) →
    ∃ᶠ z in gen (reduction_valuation_roth.witt_ideal ℂ (Sum.elim x y)), z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T
def main_theorem_hypotheses_chain_complex_height_admissible_measure : Prop := axiom_prime_ideal_properties → height_axiom_system_complex_height_admissible_measure → number_theoretic_transfer → theta_submodule → filter_map_eval_ratio → omitted_set_continuity → axiom_algebraic_independence_characterization_complex_height_admissible_measure → height_bound_via_algebraic_map_derivation_approximation_framework → exists_torsion_bound → automorphism_preserves_coefficients → bounded_search_properties → equal_case_conclusion → vieta_pointing_main_property
end analytic_box_measure_dynamics.A
