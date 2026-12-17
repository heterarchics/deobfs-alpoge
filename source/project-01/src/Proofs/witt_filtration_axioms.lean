import Proofs.witt_vector_filtration_6
import Proofs.frobenius_twist_valuation
import Proofs.filtered_submodule_product
import Proofs.witt_vector_filtration_properties

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

structure matrix_step_function_data_structure (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (witt_vector_over_Zp p)
  num : β → MvPolynomial α (witt_vector_over_Zp p)
  ρ : κ → MvPolynomial α (witt_vector_over_Zp p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  n_positive : 0 < n
  derivation_recursive_formula : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  c_cube_le_k : c ^ 3 ≤ k'
  den_total_degree_le_n : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  h_degree_bound_37 : ∀ i, (ρ i).totalDegree ≤ N
  tau_bounds_2 : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  den_pow_ne_zero : witt_denominator_power p (alg_closure p) n (β := β) den ≠ 0
  T : local_chart_data_theta_series_lie_algebra (alg_closure p) n (α ⊕ β) →ₗ[alg_closure p] local_chart_data_theta_series_lie_algebra (alg_closure p) n (α ⊕ β)
  torus_le_image_under_local_hom : ∀ F A, T (pull p (alg_closure p) n .inl F * A) = pull p (alg_closure p) n .inl F * T A
  T_one : T 1 = witt_denominator_power p (alg_closure p) n (β := β) den ^ n
  T_degree_bound : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) ω δ →
    T A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  witt_vanishing_implies : ∀ (b : ℕ) A, 1 ≤ b → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 b → witt_vanishing_criterion p (alg_closure p) n den num A →
    witt_denominator_power p (alg_closure p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      evaluation_submodule_bounded_height_framework p (alg_closure p) n b (rel p (alg_closure p) n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (b + n * N * b : ℕ)
  main_existence_result : pullback_properties p (alg_closure p) n
  witt_vector_ideal_instance : bounded_height_framework_2.V.abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2
  build_monic_poly : poly_eval_specialization

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : matrix_step_function_data_structure p α β κ)

def coeff_zero_power : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α := (witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (teichm_ller_lift p _ (alg_closure p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α)

def numerator_witt_in_away : valuation_ring_structure p α D.Field := fun a =>
  WittVector.map (algebraMap (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) D.Field) (teichm_ller_lift p (fun _ : α => D.n) (alg_closure p) a)

def inverse_denominator_witt : WittVector p D.Field := Ring.inverse (witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) D.numerator_witt_in_away D.den)

def evaluation_2 : valuation_ring_structure p (α ⊕ β) D.Field := Sum.elim D.numerator_witt_in_away fun l => D.inverse_denominator_witt * witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) D.numerator_witt_in_away (D.num l)

def evaluation_hom_ext : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β) →ₐ[alg_closure p] D.Field := ev (alg_closure p) _ D.evaluation_2

def matrix_image (b : ℝ) : Submodule (alg_closure p) D.Field := witt_filter_submodule p (alg_closure p) D.n (fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) b

def kernel_eval_hom : Submodule (alg_closure p) D.Field := eigenform_submodule_witt_vector_valuation_filtration_3 p (alg_closure p) D.n D.k fun i => witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) D.numerator_witt_in_away (D.ρ i)

def chain_condition_prop (𝒞 : ℕ → Submodule (alg_closure p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.matrix_image D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β), P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 D.k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 D.k ∧
      q ∈ Submodule.span (alg_closure p) {D.evaluation_hom_ext P} * D.matrix_image D.k ⊔ (𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k ∧
      D.evaluation_hom_ext (P - localized_power p (alg_closure p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.kernel_eval_hom) * D.matrix_image D.k

def eval_map_composite : valuation_ring_structure p (Option (β ⊕ κ)) (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (teichm_ller_lift p _ (alg_closure p)) (extended_polynomial_system D.den D.num D.ρ i)

def var_selector (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def finsupp_of_fin_function (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) + (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def iterate_next (j : ℕ) : Submodule (alg_closure p) (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n ((α ⊕ β) ⊕ Bool)) :=
  Witt_null_submodule_construction p D.n D.k' (extended_polynomial_system D.den D.num D.ρ) D.var_selector D.finsupp_of_fin_function D.τ D.bound j

def target_submodule_def : Submodule (alg_closure p) (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n ((α ⊕ β) ⊕ Bool)) := evaluation_submodule_bounded_height_framework p (alg_closure p) D.n D.k' D.eval_map_composite

def pullback_hom_alpha : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α →ₐ[alg_closure p] local_chart_data_theta_series_lie_algebra (alg_closure p) D.n ((α ⊕ β) ⊕ Bool) := pull p (alg_closure p) D.n fun a => .inl (.inl a)

def pullback_hom_alpha_beta : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β) →ₐ[alg_closure p] local_chart_data_theta_series_lie_algebra (alg_closure p) D.n ((α ⊕ β) ⊕ Bool) := pull p (alg_closure p) D.n .inl

def lipschitz_evaluation_step_threshold_formula : ℕ := (D.N + 2) * (D.k + 1)

def coefficient_def (a : ℕ) : ℕ := D.lipschitz_evaluation_step_threshold_formula * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ D.len

def exponent_bound_witt_vector_filtration_main : ℕ := 2 * D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len)

def degree_bound_gaussian_theta_transformations_2 : ℕ := D.n * D.exponent_bound_witt_vector_filtration_main

def submodule_weight_bounds (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.kernel_eval_hom) ^ ((D.H + 2) ^ a) * D.matrix_image (D.coefficient_def a), ∀ Q : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.coeff_zero_power ^ D.degree_bound_gaussian_theta_transformations_2 * y →
    D.pullback_hom_alpha Q ∈ (D.iterate_next (3 * a) ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (D.c ^ 2 : ℕ)

end matrix_step_function_data_structure
end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
