import Proofs.admissible_height_measure

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

def period_lift_condition {ι : Type} {ρ : ℕ} (β : Fin ρ → place_type_measure_minkowski_constructions ι) (S : Set (ι → ℂ)) : Prop := ∀ a : Fin ρ → ℂ, (∀ x ∈ S, eval x (∑ i, a i • β i) = 0) → a = 0
def axiom_prime_ideal_properties : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (place_type_measure_minkowski_constructions ι)), (p.IsPrime → (gen p).NeBot ∧ (∀ g, (∀ x ∈ zero_set_of_ideal p, eval x g = 0) → g ∈ p) ∧ ∀ S,
    (S ∈ gen p ↔ ∃ g ∉ p, ∀ x ∈ zero_set_of_ideal p, eval x g ≠ 0 → x ∈ S) ∧ ((∃ᶠ x in gen p, x ∈ S) ↔ ∀ g ∉ p, ∃ x ∈ S, x ∈ zero_set_of_ideal p ∧ eval x g ≠ 0)) ∧
  (∀ ρ (β : Fin ρ → place_type_measure_minkowski_constructions ι) S, period_lift_condition β S → ∃ x : Fin ρ → ι → ℂ, (∀ i, x i ∈ S) ∧ (Matrix.of fun i => ev β (x i)).det ≠ 0) ∧
  (∀ (κ : Type) (s : κ → place_type_measure_minkowski_constructions ι) (τ : is_good_transform) x, ev (iterated_power_tower_bounded_height_finiteness τ s) (τ ∘ x) = τ ∘ ev s x) ∧ (IsClosed (zero_set_of_ideal p) ∧ ∀ τ, zero_set_of_ideal (map_ideal_by_equiv τ p) = (τ ∘ ·) '' zero_set_of_ideal p) ∧
    ∀ (ψ : test_data ι), (∀ τ z, ψ.at τ z ∈ Set.Icc (0 : ℝ) ψ.t) ∧ (∀ τ, Measurable (ψ.at τ)) ∧
    (∀ x, Measurable fun τ : is_good_transform => ψ.at τ (τ ∘ x)) ∧ ∀ τ z, ev (iterated_power_tower_bounded_height_finiteness τ (Sum.elim ψ.a ψ.b)) z ≠ 0 → ContinuousAt (ψ.at τ) z
def height_bound_via_algebraic_map_derivation_approximation_framework : Prop := ∀ (ι : Type) (p : Ideal (place_type_measure_minkowski_constructions ι)), p.IsPrime → ∀ B L M : rational_submodule p, (B ≤ L → Sub B L) ∧ (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M)) ∧
  (Sub B L → ∀ n, Sub (B ^ n) (L ^ n)) ∧ (M ≠ ⊥ → M.FG → Sub B (B * M)) ∧ (∀ n, B.FG → B ^ (n + 1) ≤ L * B ^ n → Sub B L) ∧
  (Sub B L → ∃ N : rational_submodule p, N ≠ ⊥ ∧ N.FG ∧ ∀ (j : ℕ) (E : rational_submodule p), E.FG → L.FG → Module.finrank ℂ ↥(B ^ j * E) ≤ Module.finrank ℂ ↥(L ^ j * E * N)) ∧
  ∀ (κ κ' : Type) [Finite κ] [Finite κ'] (s : κ → place_type_measure_minkowski_constructions ι) (s' : κ' → place_type_measure_minkowski_constructions ι), (card_product_bound_T p s).FG ∧ (card_product_bound_T p s = ⊥ ↔ ∀ k, s k ∈ p) ∧ card_product_bound_T p (fun k : κ × κ' => s k.1 * s' k.2) = card_product_bound_T p s * card_product_bound_T p s' ∧
    ∀ (I : Type) [Fintype I] (μ : I → Type) (t : ∀ i, μ i → place_type_measure_minkowski_constructions ι), card_product_bound_T p (fun k : ∀ i, μ i => ∏ i, t i (k i)) = ∏ i, card_product_bound_T p (t i)
def axiom_algebraic_independence_characterization_complex_height_admissible_measure : Prop := ∀ (ι κ κ' Ω : Type) [Finite κ] [Finite κ'] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → place_type_measure_minkowski_constructions ι) (b : κ' → place_type_measure_minkowski_constructions ι), (∃ k, aeval y (s k) ≠ 0) →
  let K := IntermediateField.adjoin ℂ (reduction_valuation_roth.ratio_in_field fun k => aeval y (s k)); let P := ∃ m, Sub (card_product_bound_T (reduction_valuation_roth.witt_ideal ℂ y) b) (card_product_bound_T (reduction_valuation_roth.witt_ideal ℂ y) s ^ (m + 1))
  (P → ∀ x ∈ reduction_valuation_roth.ratio_in_field fun k => aeval y (b k), IsAlgebraic K x) ∧ ((∀ k, IsAlgebraic K (aeval y (b k))) → P)
def height_shrinking_from_base : Prop := height_bound_via_algebraic_map_derivation_approximation_framework → axiom_algebraic_independence_characterization_complex_height_admissible_measure → omitted_set_continuity
def matrix_entries_are_polynomials_of_bounded_degree {ι : Type} {r : ℕ} (p : Ideal (place_type_measure_minkowski_constructions ι)) (q : Fin (r + 1) → place_type_measure_minkowski_constructions ι) (δ : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), reduction_valuation_roth.witt_ideal ℂ y = p →
  AlgebraicIndependent ℂ (fun i : Fin r => aeval y (q i.succ) / aeval y (q 0)) ∧ aeval y (q 0) ≠ 0 ∧
    (IntermediateField.adjoin ℂ (reduction_valuation_roth.ratio_in_field fun k => aeval y (q k))).relfinrank (IntermediateField.adjoin ℂ (Set.range y)) = δ
def axiom_existence_of_rank_delta_complex_height_admissible_measure : Prop := inductive_property_on_zero_sets fun ι _ p r => ∀ q : Fin (r + 1) → place_type_measure_minkowski_constructions ι, growth_param_conditions p q → ∃ δ, asymptotic_growth_condition (card_product_bound_T p q) r δ ∧ matrix_entries_are_polynomials_of_bounded_degree p q δ
def theorem_main_implication_2_complex_height_admissible_measure : Prop := height_bound_via_algebraic_map_derivation_approximation_framework → dimension_type → axiom_existence_of_rank_delta_complex_height_admissible_measure → valuation_existence_and_minimality_complex_height_admissible_measure
def axiom_separable_polynomial_bijection : Prop := inductive_property_on_zero_sets fun ι _ p r => ∀ (q : Fin (r + 1) → place_type_measure_minkowski_constructions ι) δ, 0 < δ → matrix_entries_are_polynomials_of_bounded_degree p q δ → ∀ g ∉ p, ∃ (w : place_type_measure_minkowski_constructions (Fin r)) (χ : Polynomial (place_type_measure_minkowski_constructions (Fin r))) (a : ι → Polynomial (place_type_measure_minkowski_constructions (Fin r))),
  w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → (χ.map (eval t)).natDegree = δ ∧ (χ.map (eval t)).Separable ∧ (∀ z ∈ basis_matrix_construction p q t, eval z g ≠ 0) ∧
    Set.BijOn (fun θ i => (a i).eval₂ (eval t) θ / eval t w) {θ | χ.eval₂ (eval t) θ = 0} (basis_matrix_construction p q t)
def axiom_measure_disintegration : Prop := ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  (F : X → Set Y) (U : Set X) (δ : ℕ) (ν : Measure X) [IsProbabilityMeasure ν], IsOpen U → ν Uᶜ = 0 → 0 < δ → (∀ t ∈ U, ∃ σ : Fin δ → X → Y, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = F t') → ∃ m : Measure Y, IsProbabilityMeasure m ∧
      (∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ F t).encard ∂ν) ∧ ∀ φ : Y → ℝ, Measurable φ → (∃ c, ∀ y, |φ y| ≤ c) → δ * ∫ y, φ y ∂m = ∫ t, ∑ᶠ y ∈ F t, φ y ∂ν
def existence_filter_structure : Prop := ∀ r (w : place_type_measure_minkowski_constructions (Fin r)), w ≠ 0 → volume {t : Fin r → ℂ | eval t w = 0} = 0
def theorem_main_implication_3 : Prop := existence_filter_structure → axiom_existence_of_rank_delta_complex_height_admissible_measure → axiom_separable_polynomial_bijection → axiom_measure_disintegration → coefficient_nonvanishing
def bounded_complexity_predicate_closure : Prop := ∀ (A : mass_structure) ρ (M : Matrix (Fin ρ) (Fin ρ) ℂ), M.det ≠ 0 → let rel_iff_char_equiv := fun τ : is_good_transform => ∑ i, Real.log ‖τ ∘ fun j => M i j‖ - Real.log ‖τ M.det‖
  Integrable rel_iff_char_equiv A.P ∧ (∀ τ, - Real.log ρ.factorial ≤ rel_iff_char_equiv τ) ∧ ∫ τ, rel_iff_char_equiv τ ∂A.P ≤ ∑ i, A.h fun j => M i j
def axiom_height_growth_bound : Prop := inductive_property_on_zero_sets fun ι _ p r => ∀ (A : mass_structure) (κ : Type) [Fintype κ] (s : κ → place_type_measure_minkowski_constructions ι), growth_param_conditions p s → ∃ (c : ℕ) (g : place_type_measure_minkowski_constructions ι) (ρ : ℕ → ℕ) (β : ∀ e, Fin (ρ e) → place_type_measure_minkowski_constructions ι), g ∉ p ∧
  (∀ e, 0 < ρ e ∧ ρ e ≤ c * (e + 1) ^ r ∧ period_lift_condition (β e) (zero_set_of_ideal p) ∧ ∀ y ∈ zero_set_of_ideal p, eval y g ≠ 0 → ev s y ≠ 0 ∧ (ev (β e) y ≠ 0 → A.h (ev (β e) y) ≤ (e + c) * A.h (ev s y) + c)) ∧
  ∀ (B : rational_submodule p) (u : ℕ), Sub B (card_product_bound_T p s ^ u) → ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ e : ℕ in atTop, ∀ j : ℕ, (u * j : ℝ) ≤ ε * e →
    (Module.finrank ℂ ↥(B ^ j * card_product_bound_T p (β e)) : ℝ) ≤ (1 + 2 ^ r * ε) * ρ e
def half_rank {ρ n n' : ℕ} (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (a : Fin n → Fin 2 → ℂ) (β : Fin n → Fin ρ → ℂ) (β' : Fin n' → Fin ρ → ℂ) (c : Fin n' → Fin 2) : ℂ :=
  (Matrix.of fun i k : Fin ρ × Fin 2 => (e i).elim (fun i => β i k.1 * a i k.2) fun j => if k.2 = c j then β' j k.1 else 0).det
def axiom_height_bound_split_determinant : Prop := ∀ (A : mass_structure) ρ n n' (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') a β β' (b : Fin n' → Fin 2 → ℂ) (Δ : ℂ), Δ ≠ 0 → (∀ j, b j ≠ 0) →
  (∀ c, half_rank e a β β' c = Δ * ∏ j, b j (c j)) → ∑ j, A.h (b j) ≤ ∑ i, (A.h (a i) + A.h (β i)) + ∑ j, A.h (β' j) + Real.log (2 * ρ).factorial
def axiom_split_determinant_existence : Prop := ∀ (X : Type) ρ (β : X → Fin ρ → ℂ) (l : X → Fin 2 → ℂ) (S S' : Set X), (∀ x, l x 0 ≠ 0) → let V := Submodule.span ℂ (Set.range fun (k : Fin ρ × Fin 2) x => β x k.1 * l x k.2)
  (∀ f ∈ V, (∀ x ∈ S, f x = 0) → f = 0) → (∀ a : Fin ρ → ℂ, (∀ y ∈ S', ∑ k, a k * β y k = 0) → a = 0) →
  ∃ (n n' : ℕ) (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (x : Fin n → X) (y : Fin n' → X) (Δ : ℂ), n = Module.finrank ℂ V ∧ (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ S') ∧ Δ ≠ 0 ∧
    ∀ c, half_rank e (fun i => ![l (x i) 1, - l (x i) 0]) (β ∘ x) (β ∘ y) c = Δ * ∏ j, l (y j) (c j)
def assumption_chain_one : Prop := axiom_prime_ideal_properties → height_bound_via_algebraic_map_derivation_approximation_framework → height_axiom_system_complex_height_admissible_measure → axiom_height_growth_bound → axiom_height_bound_split_determinant → axiom_split_determinant_existence → hypothesis_a
def unit_cancellation_log_inequality : Prop := ∀ (κ : Type) [Fintype κ] ρ (a : Fin ρ → κ → ℂ), (∀ i, a i ≠ 0) → ∃ ζ : κ → ℂ, (∀ k, ‖ζ k‖ = 1) ∧ (∀ i, ∑ k, ζ k * a i k ≠ 0) ∧
  ∑ i, Real.log ‖a i‖ ≤ ∑ i, Real.log ‖∑ k, ζ k * a i k‖ + ρ * Fintype.card κ
def assumption_chain_two : Prop := constraint_transfer → unit_cancellation_log_inequality → hypothesis_b_height_bound_dynamical_systems
def assumption_chain_three : Prop := axiom_prime_ideal_properties → height_bound_via_algebraic_map_derivation_approximation_framework → height_axiom_system_complex_height_admissible_measure → bounded_complexity_predicate_closure → axiom_height_growth_bound → hypothesis_b_height_bound_dynamical_systems → multichannel_integral_bound
def assumption_chain_four : Prop := axiom_prime_ideal_properties → height_axiom_system_complex_height_admissible_measure → multichannel_integral_bound → bounded_height_difference
def measure_approximation_by_roots_of_unity : Prop := ∀ r (ν : Measure (Fin r → ℂ)) c, reduction_structure_residue_map_module_structure ν c → ∃ (T : ℕ → Finset (Fin r → ℂ)) (w : ℕ → (Fin r → ℂ) → NNReal),
  (∀ n, ∀ t ∈ T n, (∀ τ : is_good_transform, τ ∘ t ∈ T n ∧ w n (τ ∘ t) = w n t) ∧ ∀ i, ∃ a : ℤ, t i ^ (n + 1) = 2 ^ a) ∧
  (∀ δ > 0, ∀ᶠ n in atTop, ∑ t ∈ T n, w n t * ∑ i, |Real.log ‖t i‖| ≤ c + δ) ∧ ∀ φ : (Fin r → ℂ) → ℝ, (∃ b, ∀ t, |φ t| ≤ b) → (∀ᵐ t ∂ν, ContinuousAt φ t) →
    Tendsto (fun n => ∑ t ∈ T n, w n t * φ t) atTop (𝓝 (∫ t, φ t ∂ν))
def conditional_integral_convergence : Prop := inductive_property_on_zero_sets fun ι _ p r => ∀ (q : Fin (r + 1) → place_type_measure_minkowski_constructions ι) δ ν c (m : character_to_measure_map ι), growth_param_conditions p q → asymptotic_growth_condition (card_product_bound_T p q) r δ → reduction_structure_residue_map_module_structure ν c → (∀ τ, measure_factorization (map_ideal_by_equiv τ p) (iterated_power_tower_bounded_height_finiteness τ q) ν δ (m τ)) →
  ∀ g ∉ p, (∀ τ, m τ (zero_set_of_ideal (map_ideal_by_equiv τ p))ᶜ = 0 ∧ m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0) ∧ ∃ (Y : ℕ → Finset (ι → ℂ)) (w : ℕ → (ι → ℂ) → NNReal),
    (∀ n, ∀ y ∈ Y n, y ∈ zero_set_of_ideal p ∧ eval y g ≠ 0) ∧ Tendsto (fun n => ∑ y ∈ Y n, (w n y : ℝ)) atTop (𝓝 1) ∧
    (∀ A : mass_structure, ∀ δ > 0, ∀ᶠ n in atTop, ∑ y ∈ Y n, w n y * A.h (ev q y) ≤ c + δ) ∧
    ∀ (ψ : test_data ι) (τ : is_good_transform), Tendsto (fun n => ∑ y ∈ Y n, w n y * ψ.at τ (τ ∘ y)) atTop (𝓝 (∫ z, ψ.at τ z ∂m τ))
def assumption_chain_five : Prop := existence_filter_structure → axiom_prime_ideal_properties → height_axiom_system_complex_height_admissible_measure → ring_homomorphism_invariance_complex_height_admissible_measure → coefficient_nonvanishing → axiom_measure_disintegration → measure_approximation_by_roots_of_unity → conditional_integral_convergence
def assumption_chain_proposition : Prop := axiom_prime_ideal_properties → conditional_integral_convergence → inductive_height_bound_property
end analytic_box_measure_dynamics.A
