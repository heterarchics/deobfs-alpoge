import Proofs.computable_height_bound
import Proofs.transcendence_valuation_bounds
import Proofs.scaled_integral_points

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial Module entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def problem_complexity_measure {F : Type} [Field F] [NumberField F] (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) : ℝ :=
  polynomial_in_X_height G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam

def root_height_bound_property (a N B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), atlas_data_structure a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 → diophantine_approximation_height_bounds.ht t ≤ B * problem_complexity_measure G α β lam + height_error_bound B F

def uniform_height_bound_exists_algebraic_number_theory_minkowski (B : ℕ → ℕ → ℕ) : Prop := ∀ a N, root_height_bound_property a N (B a N)

def bivariate_root_height_bound (B : ℕ → ℕ) : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → height_bound_transcendence.good_polynomial_height_bound_transcendence (MvPolynomial.map i G) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, diophantine_approximation_height_bounds.ht (P j) ≤ B δ * H + height_error_bound (B δ) K

section Integral
variable {F : Type} [Field F] [NumberField F] (a N : ℕ) (Λ : ℝ) (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
structure good_polynomial_data : Prop where
  nonneg : 0 ≤ Λ
  form : monic_homogeneous_degree_structure a N G
  size : ∀ i m, log_house ((G.coeff i).coeff m) ≤ Λ
  lead : MvPolynomial.eval ![0, 1] (project_x (lift_to_field G) (derivative (lift_to_field G))) ≠ 0
structure lifted_good_data (α β : 𝓞 F) (lam : MvPolynomial (Fin 2) (𝓞 F)) : Prop extends good_polynomial_data a N Λ G where
  data : atlas_data_structure a N (lift_to_field G) (α : F) (β : F) (lam.map (algebraMap (𝓞 F) F))
  small : log_house α ≤ Λ ∧ log_house β ≤ Λ ∧ ∀ m, log_house (lam.coeff m) ≤ Λ
structure auxiliary_solution_data (h : ℝ) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) : Prop where
  rel : ∀ i, (density_x G m₀ i).totalDegree ≤ coarse_degree_bound a N ∧ (∀ m, log_house ((density_x G m₀ i).coeff m) ≤ Λ) ∧
    MvPolynomial.eval z (density_x G m₀ i) = 0
  from_good : log_house m₀ ≤ Λ
  size : ∀ l, log_house (z l) ≤ wt a l * (h + Λ)
  norm : h - Λ ≤ local_height_weight (z 0)
  ne : m₀ ≠ 0 ∧ z 0 ≠ 0
  off : MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (project_x (lift_to_field G) (derivative (lift_to_field G))) ≠ 0
end Integral

def descent_step_property_algebraic_number_theory_minkowski (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) (Λ : ℝ), atlas_data_structure a N G α β lam →
    Λ = c a N * (problem_complexity_measure G α β lam + height_bound_constant_def F) → ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    diophantine_approximation_height_bounds.ht t ≤ Λ ∨ ∃ (G' : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α' β' : 𝓞 F) (h_poly_witness : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      lifted_good_data a N Λ G' α' β' h_poly_witness ∧
      MvPolynomial.eval ![1, t'] (project_x (lift_to_field G') (derivative (lift_to_field G'))) ≠ 0 ∧
      (lift_to_field G').eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧ diophantine_approximation_height_bounds.ht t ≤ diophantine_approximation_height_bounds.ht t' + Λ ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def Weierstrass_cyclotomic_data (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s t : F) (Λ : ℝ), 1 ≤ a → 2 ≤ N →
    good_polynomial_data a N Λ G → MvPolynomial.eval ![1, t] (project_x (lift_to_field G) (derivative (lift_to_field G))) ≠ 0 →
    (lift_to_field G).eval₂ (MvPolynomial.eval ![1, t]) s = 0 → (∀ w : InfinitePlace F, w t ≤ 2) →
    ∃ m₀ z, auxiliary_solution_data a N (c a N * (Λ + height_bound_constant_def F)) G (diophantine_approximation_height_bounds.ht t) m₀ z

def matrix_rank_preservation_algebraic_number_theory_minkowski : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l → (∀ i j, log_house (A i j) ≤ l) →
    ∃ E : 𝓞 F, E ≠ 0 ∧ log_house E ≤ (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 → (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def main_reduction_property_algebraic_number_theory_minkowski (c : ℕ → ℕ → ℕ)
    (Q : ℕ → ℕ → ∀ (p : ℕ) [Fact p.Prime], (analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))[X] → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p → analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → Prop) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α β : 𝓞 F)
    (lam : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), lifted_good_data a N Λ G α β lam →
    ∃ E : 𝓞 F, E ≠ 0 ∧ log_house E ≤ c a N * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_over_Zp p), IsUnit (σ E) → coarse_degree_bound a N < p →
      Q a N p (reduce_mod_p_witt σ G) (witt_vector_constant_coeff (σ α)) (witt_vector_constant_coeff (σ β)) (lam.map (witt_vector_constant_coeff.comp σ))

def irreducible_polynomial_condition (c : ℕ → ℕ → ℕ) : Prop := main_reduction_property_algebraic_number_theory_minkowski c fun _ _ _ _ G _ _ _ => Irreducible G
def gcd_degree_bound_condition (c : ℕ → ℕ → ℕ) : Prop := main_reduction_property_algebraic_number_theory_minkowski c fun a N _ _ G α β lam =>
  ∀ h, h ∣ project_x G (derivative G) → h ∣ project_x G (weighted_derivative_combination G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)
def auxiliary_polynomial_condition_def (c : ℕ → ℕ → ℕ) : Prop := main_reduction_property_algebraic_number_theory_minkowski c fun a N _ _ G α β lam => hensel_type_irreducibility_structure a N G α β lam

def main_reduction_existence (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ h : ℝ) (m₀ : 𝓞 F)
    (z : Fin 5 → 𝓞 F), good_polynomial_data a N Λ G → auxiliary_solution_data a N Λ G h m₀ z →
    ∃ E : 𝓞 F, E ≠ 0 ∧ log_house E ≤ c a N * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_over_Zp p), IsUnit (σ E) → monic_homogeneous_degree_structure a N (G.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (project_x (reduce_mod_p_witt σ G) (derivative (reduce_mod_p_witt σ G))) ≠ 0 ∧
        MvPolynomial.eval ![witt_vector_constant_coeff (σ (z 0)), witt_vector_constant_coeff (σ (z 2))] (project_x (reduce_mod_p_witt σ G) (derivative (reduce_mod_p_witt σ G))) ≠ 0 ∧
        witt_vector_constant_coeff (σ (z 0)) ≠ 0 ∧ witt_vector_constant_coeff (σ m₀) ≠ 0

def schanuel_height_bound_statement : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → height_bound_transcendence.good_polynomial_height_bound_transcendence (MvPolynomial.map i G) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ∃ (M : height_bound_transcendence.auxiliary_polynomial_system_height_bound_transcendence K δ ((δ + 2) ^ 16 * (H + height_bound_constant_def K))) (Ω : Type) (_ : Field Ω) (_ : Algebra height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic Ω)
      (C : height_bound_transcendence.step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (g : ℕ), M.good_hypothesis i C y ∧ C.valuation_t_bound ∧ 2 ≤ g ∧ height_bound_transcendence.integral_covering_and_lifting Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, height_bound_transcendence.extend_eval_to_K (RingHom.id K) t₀ y₀ M.g = 0 ∧ diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + diophantine_approximation_height_bounds.ht t₀)

def auxiliary_height_bound_statement_algebraic_number_theory_minkowski : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → height_bound_transcendence.good_polynomial_height_bound_transcendence (MvPolynomial.map i G) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (analytic_growth_bounds K)[X]) (α β : K) (lam : analytic_growth_bounds K), atlas_data_structure (28 * δ ^ 9) N G' α β lam ∧
      problem_complexity_measure G' α β lam ≤ (δ + 2) ^ 210 * (H + height_bound_constant_def K) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 210 * (H + height_bound_constant_def K) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + diophantine_approximation_height_bounds.ht t)
end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.D
def combined_degree_parameter (cm int_to_rat_coe cd cp : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  8 * coarse_degree_bound a N * (cm a N + 1) * (int_to_rat_coe a N + 1) * (cd a N + cp a N + 1) * (B (coarse_degree_bound a N) + 1)
def global_degree_parameter (B : ℕ → ℕ → ℕ) (δ : ℕ) : ℕ := 4 * (δ + 2) ^ 216 * (∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N + 1)

def irreducible_gcd_combine : Prop := ∀ ci cg, irreducible_polynomial_condition ci → gcd_degree_bound_condition cg → auxiliary_polynomial_condition_def fun a N => ci a N + cg a N
def main_theorem_hypotheses_algebraic_number_theory_minkowski_2 : Prop := ∀ cm int_to_rat_coe cd cp B, properties_algebraic_number_theory_minkowski → descent_step_property_algebraic_number_theory_minkowski cm → Weierstrass_cyclotomic_data int_to_rat_coe → auxiliary_polynomial_condition_def cd →
  main_reduction_existence cp → witt_vector_main_hypothesis → nonzero_reduction_uniform_bound B → uniform_height_bound_exists_algebraic_number_theory_minkowski (combined_degree_parameter cm int_to_rat_coe cd cp B)
def factorial_bound_condition : Prop := ∀ B, bound_by_factorial_log_discriminant_algebraic_number_theory_minkowski_2 → uniform_height_bound_exists_algebraic_number_theory_minkowski B →
  explicit_root_height_bound fun a N _ => 9 * B a N * (B a N).factorial
def derive_auxiliary_height_from_schanuel : Prop := schanuel_height_bound_statement → height_bound_transcendence.pi_transcendence_via_valuation → height_bound_transcendence.integrality_step →
  height_bound_transcendence.auxiliary_polynomial_construction_height_bound_transcendence → height_bound_transcendence.norm_degree_bound → height_bound_transcendence.shift_degree_preservation_statement → auxiliary_height_bound_statement_algebraic_number_theory_minkowski
def derive_global_bound_from_auxiliary : Prop := ∀ B, properties_algebraic_number_theory_minkowski → auxiliary_height_bound_statement_algebraic_number_theory_minkowski → uniform_height_bound_exists_algebraic_number_theory_minkowski B → bivariate_root_height_bound (global_degree_parameter B)
end bounded_height_framework.algebraic_number_theory_minkowski
