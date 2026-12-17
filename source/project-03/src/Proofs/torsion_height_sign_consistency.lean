module
public import Proofs.root_of_unity_height_approx

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def torsion_order_bound_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ L : ℕ, 0 < L ∧
    L ≤ power_2d_d_plus_1 (Module.finrank ℚ K) ∧ ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1

def skolem_mahler_lempel_solution : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_recurrence_conditions k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (β γ : Fin k → K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective β ∧ (∀ j, β j ≠ 0) ∧ IntermediateField.adjoin ℚ (Set.range β) = ⊤ ∧
      (∀ j, log_height_single_element (β j) ≤ H) ∧ height_with_unity_prepended β ≤ k * H ∧
      (∀ j, log_height_single_element (γ j) ≤ bound_k_H k H) ∧ ∀ m, (u m : K) = ∑ j, γ j * β j ^ m

def subsequence_decomposition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k L hβ hγ : ℕ) (β γ : Fin k → K),
    Function.Injective β → (∀ j, β j ≠ 0) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) →
    (∀ j, log_height_single_element (β j) ≤ hβ) → (∀ j, log_height_single_element (γ j) ≤ hγ) → ∀ r : ℕ, r < L →
    ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ multiplicative_independence_height_and_lattice_definitions α ∧ (∀ s, e s ≠ 0) ∧
      (∀ s, log_height_single_element (α s) ≤ L * hβ) ∧ (∀ s, log_height_single_element (e s) ≤ k * (hγ + L * hβ + 1)) ∧
      ∀ m : ℕ, ∑ j, γ j * β j ^ (L * m + r) = ∑ s, e s * α s ^ m

def height_sum_inequality_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K),
    height_with_unity_prepended x ≤ ∑ j, log_height_single_element (x j) ∧ degree_weight_finsupp x ≤ height_with_unity_prepended x

def negative_real_persistence : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ) (R : ℝ), 0 < R → (∀ m, (restricted_weighted_power_sum e z R m).im = 0) →
    ∀ m₁, (restricted_weighted_power_sum e z R m₁).re < 0 → ∀ M : ℕ, ∃ m, M ≤ m ∧ (restricted_weighted_power_sum e z R m).re < 0

def negative_persistence_implication : Prop := roots_of_unity_approximation_height_and_lattice_definitions_3 → negative_real_persistence

def sign_consistency_of_real_parts (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h D : ℕ) (α e : Fin n → K),
    multiplicative_independence_height_and_lattice_definitions α → (∀ s, e s ≠ 0) → (∀ s, log_height_single_element (α s) ≤ h) →
    (∀ s, log_height_single_element (e s) ≤ h) → Real.log |(discr K : ℝ)| ≤ D →
    (∀ m, (weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0) →
    ∀ R : ℝ, (∃ s, ‖σ (α s)‖ = R) → (∀ s, ‖σ (α s)‖ ≤ R) →
    ∀ m, bound_A_n_d_h_D A n (Module.finrank ℚ K) h D ≤ m →
      (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 ∧
      ((0 < (weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m).re ∧
          0 < (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).re) ∨
        ((weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m).re < 0 ∧
          (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0))

def main_sign_consistency_theorem : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ, height_ratio_bound_height_and_lattice_definitions_2 → real_valued_linear_combination → height_axioms_height_and_lattice_definitions_3 → height_sum_inequality_height_and_lattice_definitions →
    infinite_place_bound_uniform A → sign_consistency_of_real_parts A

def multiplicative_relation_lattice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Fin n → K) (h : ℕ), (∀ j, μ j ≠ 0) →
    (∀ j, log_height_single_element (μ j) ≤ h) →
    ∃ (r : ℕ) (b : Fin r → Fin n → ℤ),
      (∀ i j, |b i j| ≤ degree_bound_n_d_h n (Module.finrank ℚ K) h) ∧
      (∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b i j) ^ m = 1) ∧
      ∀ c : Fin n → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1) →
        ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)

def multiplicative_relation_implication : Prop := small_height_implies_root_of_unity → height_product_formula_height_and_lattice_definitions → height_axioms_height_and_lattice_definitions_3 → multiplicative_relation_lattice

def matrix_diagonalization_identity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, log_height_single_element (c i) ≤ h) →
    ∃ A : Matrix (Fin s → Fin (2 * linear_bound_s_D0 s D₀)) (Fin s → Fin (2 * linear_bound_s_D0 s D₀)) (Polynomial K),
      (∀ a b, (A a b).natDegree ≤ bound_s_D0 s D₀) ∧
      (∀ a b l, log_height_single_element ((A a b).coeff l) ≤ bound_s_m_D0_h s m D₀ h) ∧
      ∀ (u : ℂ) (x : Fin s → ℂ), (∀ j, x j ≠ 0) →
        (∀ j, x j ^ (linear_bound_s_D0 s D₀ : ℤ) - x j ^ (-(linear_bound_s_D0 s D₀ : ℤ)) =
          -u * ∑ i, (e i j : ℂ) * σ (c i) * monomial_product_height_and_lattice_definitions x (e i)) →
        ∀ a, ∑ b, ((A a b).map σ).eval u * monomial_product_height_and_lattice_definitions x (centered_index_map (linear_bound_s_D0 s D₀) b) =
          linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x * monomial_product_height_and_lattice_definitions x (centered_index_map (linear_bound_s_D0 s D₀) a)

def determinant_leading_coefficient_limit_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Polynomial ℂ)) (y₀ : ℂ),
    (∀ ε : ℝ, 0 < ε → ∀ U : ℝ, ∃ u y : ℂ, U ≤ ‖u‖ ∧ ‖y - y₀‖ < ε ∧
      ((char_poly_of_matrix A).map (Polynomial.evalRingHom y)).eval u = 0) →
    (char_poly_of_matrix A).leadingCoeff.eval y₀ = 0

def determinant_height_degree_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] (T hA : ℕ)
    (A : Matrix ι ι (Polynomial K)), (∀ a b, (A a b).natDegree ≤ T) →
    (∀ a b l, log_height_single_element ((A a b).coeff l) ≤ hA) →
    (∀ i l, log_height_single_element (((char_poly_of_matrix A).coeff i).coeff l) ≤ bound_N_T_hA (Fintype.card ι) T hA) ∧
      ∀ i, ((char_poly_of_matrix A).coeff i).natDegree ≤ Fintype.card ι

def real_part_sign_dichotomy : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, log_height_single_element (c i) ≤ h) →
    (∀ x, all_unit_modulus x → (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x).im = 0) →
    (∀ x, all_unit_modulus x → 0 ≤ (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x).re) ∨
      ∃ x, all_unit_modulus x ∧ (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x).re ≤
        -1 / (bound_d_s_m_D0_h (Module.finrank ℚ K) s m D₀ h : ℝ)

def sign_dichotomy_implication : Prop :=
  optimization_root_of_unity_condition → matrix_diagonalization_identity → determinant_leading_coefficient_limit_2 → determinant_height_degree_bound → root_separation_bound_height_and_lattice_definitions →
    height_axioms_height_and_lattice_definitions_3 → real_part_sign_dichotomy

def bounded_negativity_window : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h : ℕ) (α e : Fin n → K) (R : ℝ),
    (∀ s, α s ≠ 0) → (∀ s, log_height_single_element (α s) ≤ h) → (∀ s, log_height_single_element (e s) ≤ h) →
    (∀ m, (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0) →
    (∃ m₁, (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) →
    ∀ N₀ : ℕ, ∃ m, N₀ ≤ m ∧ m < N₀ + bound_n_d_h n (Module.finrank ℚ K) h ∧
      (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0

def height_axioms_implies_torsion_bound : Prop :=
  torsion_order_bound_height_and_lattice_definitions → multiplicative_relation_lattice → multiplicative_group_structure → simultaneous_power_approximation → real_part_sign_dichotomy →
    height_axioms_height_and_lattice_definitions_3 → bounded_negativity_window

def computability_of_two_binary_functions : Prop :=
  ∀ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (C : ℕ × ℕ → ℕ), Computable A → Computable C →
    Computable₂ (sup_bound_A_C_k_H (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))) ∧
      Computable₂ (sup_bound_A_C_k_H_with_extra (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d)))

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
