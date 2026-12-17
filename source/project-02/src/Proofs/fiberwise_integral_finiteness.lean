import Proofs.weierstrass_dimension_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

def commuting_family_homogeneous_polynomial_existence_noetherian_fiberwise_analysis_3 : Prop := ∀ (M ι : Type) [AddCommGroup M] [Module ℂ M] [Fintype ι] (T : ι → Module.End ℂ M)
  (A : Submodule ℂ M), (∀ i j, Commute (T i) (T j)) → (∀ q, (∀ i, T i q = 0) → q = 0) → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ q ∈ A, (∑ i, w i • T i) q = 0 → q = 0

def multivariate_noetherian_approximation : Prop := ∀ (R ι : Type) [CommRing R] [Algebra ℂ R] [Fintype ι] (W : ι → R) (H A : Submodule ℂ R)
  (E : ℕ → Submodule ℂ R), (∀ i, ∀ g ∈ H, W i * g ∈ H) → (∀ m i, ∀ g ∈ E m, W i * g ∈ E (m + 1)) →
  (∀ m, ∀ g ∈ H, (∀ i, W i * g ∈ E (m + 1)) → g ∈ E m) → A ≤ H → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ g ∈ A, (∑ i, w i • W i) * g ∈ E 1 → g ∈ E 0

def fiberwise_integral_finiteness : Prop := ∀ (n : ℕ) (G : lifting_data_valuation_ring_axioms (n + 1) → ℝ≥0∞), Measurable G → ∫⁻ z, G z < ⊤ → ∀ᵐ a : lifting_data_valuation_ring_axioms (n + 1),
  ∫⁻ z : lifting_data_valuation_ring_axioms n, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation z) < ⊤

def slice_integral_finiteness : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (g : X → ℝ≥0∞), U.valid_branch_chart →
  ContinuousOn g U.Ω → U.top_val g < ⊤ → ∀ᵐ a : lifting_data_valuation_ring_axioms (n + 1),
    (U.slice a).top_val (fun x => g x * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x))) < ⊤

def valuation_height_estimates : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ), U.valid_branch_chart →
  U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ → ∃ χ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation χ ∧ ∀ a g, U.monodromy_around_circle g → (∀ x ∉ U.Ω, g x = 0) → U.submodule_2 a * g ∈ U.submatrix_adjugate_row φ → g ∈ U.bounded_function_subalgebra χ

def slice_dimension_additivity : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (B : X → ℝ) (m : ℕ),
  U.valid_branch_chart → U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → 1 ≤ m → ∀ᵐ a : lifting_data_valuation_ring_axioms (n + 1), dim (U.submatrix_adjugate_row (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
    dim (U.submatrix_adjugate_row (B + (m : ℝ) • U.α)) + dim ((U.slice a).submatrix_adjugate_row (B + (m : ℝ) • (U.slice a).α))

def base_case_dimension : Prop := ∀ (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X 0) (φ : X → ℝ), U.valid_branch_chart →
  dim (U.submatrix_adjugate_row φ) = U.degree_2

def bounded_order_at_origin (F : ℂ → ℂ) (ν : ℤ) : Prop := ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ c * ‖s‖ ^ ν

def growth_bounded_function_space {X ι : Type} [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (ν : ι → ℤ) (m : ℤ) : Set (X → ℂ) :=
  {f | C.monodromy_around_circle f ∧ (∀ x ∉ C.Ω, f x = 0) ∧ ∀ i, bounded_order_at_origin (f ∘ σ i) (ν i - (β i).elim (m * e i) fun _ => 0)}

def adjusted_growth_exponent (β : Option ℂ) (e : ℕ) : ℤ := β.elim (-(e + 1)) fun _ => e - 1

def filtration_characterization : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (φ : X → ℝ), C.valid_branch_chart → C.chart_parametrization_condition β e σ r → ContinuousOn φ C.Ω →
  (∀ a : Fin k → ℝ, (∀ i, log_growth_condition_height_bound_conjectures_3 (σ i) φ (a i)) →
    (C.top_val (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ ↔ ∀ i, -1 < a i + adjusted_growth_exponent (β i) (e i))) ∧
  ∀ (a : Fin k → ℤ) (m : ℕ), (∀ i, log_growth_condition_height_bound_conjectures_3 (σ i) φ (a i)) →
    C.submatrix_adjugate_row (φ + (m : ℝ) • C.α) = growth_bounded_function_space C β e σ (fun i => a i - adjusted_growth_exponent (β i) (e i)) m

def torsion_module_structure : Prop := ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (t : Module.End ℂ M) (F : ℤ → Submodule ℂ M)
  (ρ : ℕ), Monotone F → (∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) → (∃ m, F m = ⊥) → (∀ f, ∃ m, f ∈ F m) →
  (∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + ρ) →
    ∃ (k : ℕ) (b : Fin k → M) (w : Fin k → ℤ), k ≤ ρ ∧ (∀ i, b i ∈ F (w i)) ∧
      LinearIndependent ℂ (fun z : Fin k × ℕ => (t ^ z.2) (b z.1)) ∧
      ∀ m, F m = Submodule.span ℂ {f | ∃ (i : Fin k) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)}

def determinant_limit_existence_noetherian_fiberwise_analysis_2 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι → ℕ) (ν : ι → ℤ)
  (F : κ → ι → ℂ → ℂ), (∀ i, 0 < e i) → Fintype.card κ = ∑ i, e i →
  (∀ a i, bounded_order_at_origin (F a i) (ν i) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (F a i) s) →
  (∀ c : κ → ℂ, (∀ i, bounded_order_at_origin (∑ a, c a • F a i) (ν i + e i)) → c = 0) → ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun u : ℂ => (Matrix.of fun a b => ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = u}, F a i s * F b i s).det /
      u ^ (∑ i, (2 * ν i + e i - 1))) (𝓝[≠] 0) (𝓝 c)

def basis_existence_and_independence : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.valid_branch_chart → C.chart_parametrization_condition β e σ r →
  ∃ (b : Fin C.degree_2 → X → ℂ) (w : Fin C.degree_2 → ℤ), (∀ a, b a ∈ growth_bounded_function_space C β e σ ν (w a)) ∧
    (∀ᶠ m : ℕ in atTop, (dim (growth_bounded_function_space C β e σ ν m) : ℤ) = ∑ a, (m - w a + 1)) ∧ ∀ c : Fin C.degree_2 → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.fiber_of_p ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → bounded_order_at_origin (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → bounded_order_at_origin (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) (ν i + e i)) → c = 0)

def asymptotic_dimension_formula : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.valid_branch_chart → C.chart_parametrization_condition β e σ r → ∀ᶠ m : ℕ in atTop,
    2 * (dim (growth_bounded_function_space C β e σ ν m) : ℤ) = 2 * (m + 1) * C.degree_2 - ∑ i, (2 * ν i + e i - 1)

def shifted_filtration_dimension_formula_noetherian_fiberwise_analysis : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (B : X → ℝ) (m : ℕ), C.valid_branch_chart → C.chart_parametrization_condition β e σ r → C.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → 1 ≤ m →
    2 * (dim (C.submatrix_adjugate_row (B + (m : ℝ) • C.α)) : ℝ) = 2 * m * C.degree_2 + 2 * C.frame_degree B + ∑ i, (adjusted_growth_exponent (β i) (e i) : ℝ)

def implies_derivation_adjustment : Prop := commuting_family_homogeneous_polynomial_existence_noetherian_fiberwise_analysis_3 → multivariate_noetherian_approximation

def cond_implication_a_prop : Prop := entropy_admissibility → multivariate_noetherian_approximation → dimension_inequality_property

def cond_implication_b_prop : Prop := entropy_admissibility → weierstrass_division_property

def cond_implication_c : Prop := entropy_admissibility → fiberwise_integral_finiteness → slice_integral_finiteness

def cond_implication_d_prop : Prop := entropy_admissibility → valuation_height_estimates

def cond_implication_e_prop : Prop := entropy_admissibility → structure_embedding → multivariate_noetherian_approximation → weierstrass_division_property → slice_integral_finiteness → valuation_height_estimates → slice_dimension_additivity

def point_count_condition : Prop := entropy_admissibility → base_case_dimension

def cond_implication_f : Prop := entropy_admissibility → slice_dimension_additivity → torsion_point_condition

def cond_implication_g : Prop := entropy_admissibility → slice_integral_finiteness → exponential_integrability_preservation

def separation_condition_noetherian_fiberwise_analysis : Prop := entropy_admissibility → bump_function_estimate → telescoping_theta_bound

def cond_implication_h : Prop := entropy_admissibility → filtration_characterization

def cond_implication_i : Prop := entropy_admissibility → telescoping_theta_bound → torsion_module_structure → basis_existence_and_independence

def cond_implication_j : Prop := entropy_admissibility → determinant_limit_existence_noetherian_fiberwise_analysis_2 → basis_existence_and_independence → asymptotic_dimension_formula

def cond_implication_k : Prop := entropy_admissibility → slice_dimension_additivity → base_case_dimension → filtration_characterization → asymptotic_dimension_formula → shifted_filtration_dimension_formula_noetherian_fiberwise_analysis

def cond_implication_l_noetherian_fiberwise_analysis_2 : Prop := entropy_admissibility → shifted_filtration_dimension_formula_noetherian_fiberwise_analysis → linear_dimension_growth

def adjunction_condition : Prop := entropy_admissibility → filtration_characterization → shifted_filtration_dimension_formula_noetherian_fiberwise_analysis → recursive_height_bound_chain

structure valuation_subring_axioms : Prop where
  h_polynomial_existence : commuting_family_homogeneous_polynomial_existence_noetherian_fiberwise_analysis_3
  fiberwise_integral_finiteness_2 : fiberwise_integral_finiteness
  torsion_module_main_result : torsion_module_structure
  det_limit_noetherian : determinant_limit_existence_noetherian_fiberwise_analysis_2
  saturation : implies_derivation_adjustment
  cond_implication_prop : cond_implication_a_prop
  cond_implication_b : cond_implication_b_prop
  fiber_sum_integral : cond_implication_c
  intermediate_field_of_rat_func : cond_implication_d_prop
  cond_impl_e : cond_implication_e_prop
  pointCount : point_count_condition
  cond_implication_2 : cond_implication_f
  cond_implication_g_2 : cond_implication_g
  separation : separation_condition_noetherian_fiberwise_analysis
  cond_implication : cond_implication_h
  basis_existence : cond_implication_i
  cond_implication_j_2 : cond_implication_j
  shifted_filtration_dimension_formula_height_bound_conjectures_3 : cond_implication_k
  linear_dim_growth : cond_implication_l_noetherian_fiberwise_analysis_2
  adjunction : adjunction_condition

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) (l : entropy_admissibility) (x : structure_embedding) (p : bump_function_estimate) :
    full_structural_bundle_height_bound_conjectures_3 := by
  have saturation := s.saturation s.h_polynomial_existence
  have cond_implication_prop := s.cond_implication_prop l saturation
  have cond_implication_b := s.cond_implication_b l
  have fiber_sum_integral := s.fiber_sum_integral l s.fiberwise_integral_finiteness_2
  have intermediate_field_of_rat_func := s.intermediate_field_of_rat_func l
  have cond_impl_e := s.cond_impl_e l x saturation cond_implication_b fiber_sum_integral intermediate_field_of_rat_func
  have pointCount := s.pointCount l
  have cond_implication_2 := s.cond_implication_2 l cond_impl_e
  have cond_implication_g_2 := s.cond_implication_g_2 l fiber_sum_integral
  have separation := s.separation l p
  have cond_implication := s.cond_implication l
  have basis_existence := s.basis_existence l separation s.torsion_module_main_result
  have cond_implication_j_2 := s.cond_implication_j_2 l s.det_limit_noetherian basis_existence
  have shifted_filtration_dimension_formula_height_bound_conjectures_3 := s.shifted_filtration_dimension_formula_height_bound_conjectures_3 l cond_impl_e pointCount cond_implication cond_implication_j_2
  have linear_dim_growth := s.linear_dim_growth l shifted_filtration_dimension_formula_height_bound_conjectures_3
  have adjunction := s.adjunction l cond_implication shifted_filtration_dimension_formula_height_bound_conjectures_3
  exact ⟨cond_implication_prop, cond_implication_b, cond_implication_2, cond_implication_g_2, linear_dim_growth, adjunction, separation⟩

end bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition
