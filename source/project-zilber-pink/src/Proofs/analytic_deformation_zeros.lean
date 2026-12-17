import Proofs.height_growth_bounds_2
import Proofs.derivative_height_bounds

set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra Filter Topology
open MvPolynomial (aeval)
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition algebraic_structure_data_centralizer_adjoin_approximation poly_size_bound coercion_difference two_pow_d_le_D)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open good_triples_height.H (sqrt_trace_subharmonic unit_conjugate)

def is_good_embedding_p_adic_galois_framework {γ ν : Type} [Fintype ν] (Y : ℕ) (κ : γ → ℂ) (x v : ν → ℂ) : Prop := ∃ y : ℂ → ν → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧
  HasDerivAt y v 0 ∧ ∀ f, theta_function_properties_trace_identities_and_valuation_bounds Y f → aeval (Sum.elim κ x) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim κ (y s)) f = 0
def construct_H_from_e {ι σ F : Type} [Field F] (y : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) (s : σ) (j : ι) : F :=
  -aeval (y ∘ option_elim_extend I j) (MvPolynomial.pderiv (some s) (P j)) / aeval (y ∘ option_elim_extend I j) (MvPolynomial.pderiv none (P j))
def adjoin_closure_property : Prop := ∀ (ι σ F : Type) [Fintype ι] [Fintype σ] [Field F] [CharZero F] (Y Z : ℕ) (z : ι → F) (I : σ → ι) P,
  matrix_inverse_data Y Z z I P → growth_param_conditions Y → Fintype.card ι ≤ Y → iterated_power_tower_bounded_height_finiteness 20 Y ≤ Z → ∃ q : Set (MvPolynomial ι ℤ), (∀ f ∈ q, aeval z f = 0) ∧
    (∀ f, theta_function_properties_trace_identities_and_valuation_bounds Y f → aeval z f = 0 → f ∈ q) ∧ (∀ 𝒟, (∀ j, dvd_map MvPolynomial.X 𝒟 (MvPolynomial.rename (option_elim_extend I j) (P j)) ∈ q) →
      ∀ f ∈ q, dvd_map MvPolynomial.X 𝒟 f ∈ q) ∧ ∀ s, ∀ f ∈ q, ∃ f' ∈ q, ∀ (K : Type) [Field K] (y : ι → K),
      (∀ j, aeval (y ∘ option_elim_extend I j) (MvPolynomial.pderiv none (P j)) ≠ 0) →
        aeval y f' = (∏ j, aeval (y ∘ option_elim_extend I j) (MvPolynomial.pderiv none (P j))) * dvd_map y (construct_H_from_e y I P s) f
def analytic_deformation_from_algebraic : Prop := ∀ (γ ν : Type) [Fintype γ] [Fintype ν] (k : vector_field_and_frame_conditions) (X Y : ℕ) (κ : γ → k) (x : ν → k),
  good_tuple_structure_polynomial_representation_and_determinant_solvers X Y (Sum.elim κ x) → ∀ v ∈ param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ x, is_good_embedding_p_adic_galois_framework Y (unit_conjugate κ) (unit_conjugate x) (unit_conjugate v)
def deformation_preserves_zeros_under_ode : Prop := ∀ (ι : Type) [Fintype ι] (k : vector_field_and_frame_conditions) (X Y : ℕ) (z : ι → k) (𝒟 : ι → MvPolynomial ι ℤ) (c : ℂ), good_tuple_structure_polynomial_representation_and_determinant_solvers X Y z →
  (∀ j, theta_function_properties_trace_identities_and_valuation_bounds Y (𝒟 j)) → (fun j => aeval z (𝒟 j)) ∈ derivative_vanishing_submodule (iterated_power_tower_bounded_height_finiteness 4 X) z → ∀ y : ℂ → ι → ℂ, y 0 = unit_conjugate z →
  (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt y (fun j => c * aeval (y s) (𝒟 j)) s) →
    ∀ f, theta_function_properties_trace_identities_and_valuation_bounds Y f → aeval z f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (y s) f = 0
variable {g r M : ℕ}
def symmetric_factorization_property (N : ℕ) (T : triplet_structure (g + r)) (c₀ : optional_ordered_pair r → separating_model_data g M) : Prop := ∀ v : coefficient_sum_type g r M → ℂ,
  is_good_embedding_p_adic_galois_framework N (fun o : Option (separating_model_data g M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) (growth_factor_growth_sequence_moments M (c₀ none) (delta_i T)))
    (fun p => theta_series_lie_algebra.co M T p / theta_series_lie_algebra.co M T (p.1, c₀ p.1)) v →
  ∃ Δ : triplet_structure (g + r), Δ.IsSymm ∧ delta_i Δ = 0 ∧ ∀ p, v p = coercion_difference M (delta_i T) (c₀ p.1) (cross_block_apply T p.1) (cross_block_apply Δ p.1) p.2
def symmetric_determinant_vanishing : Prop := ∀ g M, OpSubgroupStructure 7 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∀ T ∈ extended_siegel_domain g r, ∀ c₀ : optional_ordered_pair r → separating_model_data g M,
  (∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0) → symmetric_factorization_property (E 10 R) T c₀
def valuation_bound_condition_height_growth_bounds_2 {ν : Type} {k : vector_field_and_frame_conditions} [NumberField k] (W : Submodule k (ν → k)) (x : ν → k) (option_condition : ValuationSubring ℂ → Prop)
    (Y : ℝ) : Prop := ∀ (τ : Type) [Fintype τ] (ρ a n : ℕ) (d : Fin ρ → ν → k) (theta_log_map : ν → Bool) (t : τ → k) (y y' : k),
  0 < a → ρ = Module.finrank k W → (∀ i, d i ∈ W) → y' ≠ 0 →
  (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, theta_log_map j = true → x j ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
      (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ option_condition O → v (x j) = 1) ∧ ∀ E R, ultrametric_bounded_ultrametric_germ_davenport v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
      decision_tree_structure v (scaled_matrix_entry theta_log_map x d) (conditional_weight_sq v theta_log_map x) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) → recursive_sequence_def (y / y') ≤ a * Y + n * (ht t + 1)

abbrev congruent_mod_n (M : ℕ) (T : triplet_structure (g + r)) := {c : optional_ordered_pair r → separating_model_data g M // ∀ o, theta_series_lie_algebra.co M T (o, c o) ≠ 0}
instance (T : triplet_structure (g + r)) : Fintype (congruent_mod_n M T) := Fintype.ofFinite _
structure bound_predicate (g r M : ℕ) (k : vector_field_and_frame_conditions) (X α : Type) where
  T : triplet_structure (g + r)
  c₀ : congruent_mod_n M T
  e : X → optional_ordered_pair r → ℤ
  𝒟 : separating_model_data g M → separating_model_data g M → separating_model_data g M → bounded_by_power_of_scheme g M
  W : separating_model_data g M → bounded_by_power_of_scheme g M
  a : α → k
  ζ : k
  u : separating_model_data g M → k
  x : congruent_mod_n M T × (coefficient_sum_type g r M ⊕ X) → k
  A : optional_ordered_pair r → separating_model_data g M → separating_model_data g M → k
  option_condition : ValuationSubring ℂ → Prop
namespace bound_predicate
variable {k : vector_field_and_frame_conditions} {X α : Type} [Fintype X] [Fintype α] (D : bound_predicate g r M k X α)
abbrev combined_index_type_admissible_pair_data_bundle := congruent_mod_n M D.T × (coefficient_sum_type g r M ⊕ X)
abbrev Φ := congruent_mod_n M D.T × X
def int_matrix_to_ring_hom : α ⊕ Option (Fin 4 × separating_model_data g M) → k := Sum.elim D.a (option_eval_selector D.ζ D.u 0 0)
def saturation_set (v : D.combined_index_type_admissible_pair_data_bundle → k) (p : coefficient_sum_type g r M) : k := ∑ c, D.A p.1 p.2 c * v (D.c₀, .inl (p.1, c))
def d_dx2 (v : D.combined_index_type_admissible_pair_data_bundle → k) (j : D.Φ) : k := (D.x (j.1, .inr j.2))⁻¹ * v (j.1, .inr j.2)
def commutation_with (δ : D.combined_index_type_admissible_pair_data_bundle → k) (φ : D.Φ → k) (c : congruent_mod_n M D.T) (χ : X) : k := φ (c, χ) - ∑ o, D.e χ o *
  aeval (option_eval_selector D.ζ D.u (fun b => D.saturation_set δ (o, b)) fun b => D.x (c, .inl (o, b))) (D.W (c.1 o))
def topologically_nilpotent_approx (v : D.combined_index_type_admissible_pair_data_bundle → k) (Δ : triplet_structure (g + r)) : Prop := Δ.IsSymm ∧ delta_i Δ = 0 ∧ ∀ c : congruent_mod_n M D.T,
  (∀ p, (v (c, .inl p) : ℂ) = coercion_difference M (delta_i D.T) (c.1 p.1) (cross_block_apply D.T p.1) (cross_block_apply Δ p.1) p.2) ∧
  ∀ χ, (D.d_dx2 v (c, χ) : ℂ) = ∑ o, D.e χ o * bracket_scaled M D.T Δ (c.1 o) o 0 0
def co_valuation_minimality (v : AbsoluteValue k ℝ) (c : congruent_mod_n M D.T) : Prop := ∀ p, v (D.x (c, .inl p)) ≤ 1
structure base_change_data (N : ℕ) : Prop where
  tower_one_lower_bound : growth_param_conditions N
  card : 2 * Fintype.card D.combined_index_type_admissible_pair_data_bundle + Fintype.card (α ⊕ has_base_supp g r M X) ≤ N
  mem : D.T ∈ extended_siegel_domain g r
  ζ : (D.ζ : ℂ) = height_bounds_and_theta_series_approximation.epsilon_M M
  u : ∀ c, (D.u c : ℂ) = growth_factor_growth_sequence_moments M (D.c₀.1 none) (delta_i D.T) c
  x : ∀ c j, (D.x (c, j) : ℂ) = combined_gauge_map c.1 D.e D.T j
  cons_vector_def : valuation_order_structure (delta_i D.T) (D.c₀.1 none) D.𝒟 D.W
  sq : ∀ c, sqrt_trace_subharmonic N (D.W c) ∧ ∀ a b, sqrt_trace_subharmonic N (D.𝒟 c a b)
  e : ∀ χ, ∑ o, D.e χ o = 0 ∧ ∀ o, (D.e χ o).natAbs ≤ N
  cons : ∃ (n : ℤ) (s : Finset (algebraic_structure_data_centralizer_adjoin_approximation r)) (b : algebraic_structure_data_centralizer_adjoin_approximation r → X), n ≠ 0 ∧ n.natAbs ≤ N ∧
    ∀ χ o, n * D.e χ o = ∑ μ ∈ s, D.e χ (some μ) * D.e (b μ) o
  A : ∀ o w b, coercion_difference M (delta_i D.T) (D.c₀.1 none) 0 w b = ∑ c, D.A o b c * coercion_difference M (delta_i D.T) (D.c₀.1 o) (cross_block_apply D.T o) w c
  tan : symmetric_factorization_property N D.T D.c₀.1
  om : ∀ (v : AbsoluteValue k ℝ) E c o, ultrametric_bounded_ultrametric_germ_davenport v E → v 2⁻¹ ≤ E → (∀ b, v (D.u b) ≤ E ∧ v (D.u b)⁻¹ ≤ E) → D.co_valuation_minimality v c →
    ∃ A : separating_model_data g M → separating_model_data g M → k, (∀ a b, v (A a b) ≤ E ^ N) ∧
      ∀ w b, coercion_difference M (delta_i D.T) (D.c₀.1 none) 0 w b = ∑ a, A b a * coercion_difference M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) w a
  tor : ∀ (v : AbsoluteValue k ℝ) c χ (O : ValuationSubring ℂ), D.co_valuation_minimality v c → (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ D.option_condition O →
    v (D.x (c, .inr χ)) = 1
  par : ∀ (Δ : triplet_structure (g + r)) (S : triplet_structure r), Δ.IsSymm → delta_i Δ = 0 → S.IsSymm →
    (∀ f, theta_function_properties_trace_identities_and_valuation_bounds N f → aeval (Sum.elim (unit_conjugate D.a) (combined_gauge_map D.c₀.1 D.e D.T)) f = 0 →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (unit_conjugate D.a) (combined_gauge_map D.c₀.1 D.e (perturbed_matrix D.T Δ S s))) f = 0) →
    ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), combined_gauge_map D.c₀.1 D.e (perturbed_matrix D.T Δ S s) j = combined_gauge_map D.c₀.1 D.e D.T j
end bound_predicate
def is_pull_family (P : ∀ {g r M : ℕ} {k : vector_field_and_frame_conditions} [NumberField k] {X α γ : Type} [Fintype X] [Fintype α] [Fintype γ],
    bound_predicate g r M k X α → ℕ → (γ → k) → Prop) : Prop := ∀ g r M (k : vector_field_and_frame_conditions) [NumberField k] (X α γ : Type) [Fintype X] [Fintype α]
  [Fintype γ] (D : bound_predicate g r M k X α) N (κ : γ → k), D.base_change_data N → Set.range D.int_matrix_to_ring_hom ⊆ Set.range κ → P D N κ
def torus_eigenvalue_factorization_condition : Prop := is_pull_family fun D N κ => ∀ X Y, N ≤ X → good_tuple_structure_polynomial_representation_and_determinant_solvers X Y (Sum.elim κ D.x) → ∀ v ∈ param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ D.x, ∃ Δ, D.topologically_nilpotent_approx v Δ
def closure_under_extension : Prop := is_pull_family fun {_ _ _ k} _ {_ _ γ} _ _ _ D N κ => ∀ (γ' : Type) [Fintype γ'] (κ' : γ' → k) Y δ Δ φ, N ≤ Y →
  Fintype.card γ ≤ Y → δ ∈ param_growth Y κ D.x → D.topologically_nilpotent_approx δ Δ → Set.range κ ∪ Set.range (D.saturation_set δ) ⊆ Set.range κ' →
  Sum.elim (0 : D.combined_index_type_admissible_pair_data_bundle → k) φ ∈ param_growth (iterated_power_tower_bounded_height_finiteness 9 Y) κ' (Sum.elim D.x (D.d_dx2 δ)) →
    (fun j : D.combined_index_type_admissible_pair_data_bundle => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2) ∈ param_growth Y κ D.x
def logarithmic_derivative_formula : Prop := is_pull_family fun {_ r M _} _ {_ _ _} _ _ _ D N κ => ∀ δ Δ φ, D.topologically_nilpotent_approx δ Δ → Set.range (D.saturation_set δ) ⊆ Set.range κ →
  Sum.elim δ φ ∈ param_growth (iterated_power_tower_bounded_height_finiteness 9 N) κ (Sum.elim D.x (D.d_dx2 δ)) → ∃ S : triplet_structure r, S.IsSymm ∧ ∀ c χ, (D.commutation_with δ φ c χ : ℂ) =
    ∑ o, D.e χ o * (two_pow_d_le_D M (delta_i D.T) (D.c₀.1 none) 0 (cross_block_apply Δ o) + 2 * Real.pi * I * (2 * imag_det_def S o))
def uniqueness_claim : Prop := is_pull_family fun D N κ => ∀ X Y δ Δ φ, iterated_power_tower_bounded_height_finiteness 9 N ≤ X → good_tuple_structure_polynomial_representation_and_determinant_solvers X Y (Sum.elim κ (Sum.elim D.x (D.d_dx2 δ))) → D.topologically_nilpotent_approx δ Δ →
  Set.range (D.saturation_set δ) ∪ Set.range (D.commutation_with δ φ D.c₀) ⊆ Set.range κ →
  Sum.elim δ φ ∈ param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ (Sum.elim D.x (D.d_dx2 δ)) → δ = 0
def bound_predicate.analytic_set_structure {k : vector_field_and_frame_conditions} {X α : Type} (D : bound_predicate g r M k X α) {ρ : ℕ} (d : Fin ρ → D.combined_index_type_admissible_pair_data_bundle → k) : Prop :=
  ∃ I : Fin ρ → coefficient_sum_type g r M, (Matrix.of fun j i => D.saturation_set (d i) (I j)) = 1
def spectral_character_approximation : Prop := is_pull_family fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.combined_index_type_admissible_pair_data_bundle → k)) (Y : ℝ), W ≠ ⊥ →
  (∀ v ∈ W, ∃ Δ, D.topologically_nilpotent_approx v Δ) → valuation_bound_condition_height_growth_bounds_2 W D.x D.option_condition Y → ht κ + 1 ≤ Y →
  (∃ δ ∈ W, δ ≠ 0 ∧ D.saturation_set δ = 0 ∧ D.commutation_with δ 0 D.c₀ = 0 ∧ ht (D.d_dx2 δ) ≤ iterated_power_tower_bounded_height_finiteness 9 N * Y) ∨ ∃ (ρ : ℕ) (d : Fin (ρ + 1) → D.combined_index_type_admissible_pair_data_bundle → k),
    ρ + 1 = Module.finrank k W ∧ (∀ i, d i ∈ W) ∧ D.analytic_set_structure d ∧ ht (D.saturation_set (d 0)) ≤ iterated_power_tower_bounded_height_finiteness 9 N * Y
def galois_orbit_coverage : Prop := is_pull_family fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.combined_index_type_admissible_pair_data_bundle ⊕ D.Φ → k)) (Y : ℝ) ρ
  (d : Fin (ρ + 1) → D.combined_index_type_admissible_pair_data_bundle → k) (φ : Fin (ρ + 1) → D.Φ → k), ρ + 1 = Module.finrank k W →
  (∀ i, Sum.elim (d i) (φ i) ∈ W ∧ ∃ Δ, D.topologically_nilpotent_approx (d i) Δ) → D.analytic_set_structure d → Set.range (D.saturation_set (d 0)) ⊆ Set.range κ →
  (∀ c, D.commutation_with (d 0) (φ 0) c = D.commutation_with (d 0) (φ 0) D.c₀) → valuation_bound_condition_height_growth_bounds_2 W (Sum.elim D.x (D.d_dx2 (d 0))) D.option_condition Y → ht κ + 1 ≤ Y →
    ht (D.commutation_with (d 0) (φ 0) D.c₀) ≤ iterated_power_tower_bounded_height_finiteness 9 N * Y
def reduction_and_galois_descent : Prop := is_pull_family fun {_ _ _ k} _ {_ _ _} _ _ _ D N _ => ∀ t, p_adic_condition k D.option_condition t →
  ht D.x ≤ E 3 N * (ht D.int_matrix_to_ring_hom + (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k))
def goal_g : Prop := reduction_and_galois_descent → bounded_approximation_lie_algebra

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
