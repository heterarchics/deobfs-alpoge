import Proofs.height_bound_transcendence
import Proofs.diophantine_height_bounds_4

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero D

structure step_function_structure_matrix_step_filtration_foundations (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] where
  t : Ω
  transcendental : Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic t
  finite : FiniteDimensional algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ Ω
  d : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic Ω Ω
  d_t_eq_one : d t = 1

namespace step_function_structure_matrix_step_filtration_foundations
variable {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω)

def adjoin_finite_rank : ℕ := finrank algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ Ω
def Over (v : theory_with_continuous_lub Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) (e : ℕ) : Prop := 0 < e ∧ v.1 (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) = exp (-e : ℤ)
def valuation_t_bound : Prop := ∀ v : theory_with_continuous_lub Ω, 1 < v.1 C.t → v.1 C.t = exp (1 : ℤ)
def good_element_condition_derivation_valuation_bounds_5 (s : Ω) : Prop := IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) s ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t, s⟯ = ⊤ ∧
  ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = exp (e - 1 : ℤ)
def map_complement_finset (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w
end step_function_structure_matrix_step_filtration_foundations

section Model
variable {K : Type} [Field K] [NumberField K]

def field_extension_data (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop := P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

def extend_eval_to_K {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
  P.eval₂ (eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) t) y

variable (K) in
structure auxiliary_polynomial_system_height_bound_transcendence (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  bezout_identity_for_norm_derivative : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : field_extension_data g (2 * δ ^ 3) Λ ∧ field_extension_data B (2 * δ ^ 3) Λ ∧ field_extension_data (C Δ) (2 * δ ^ 3) Λ ∧ field_extension_data (C R) (2 * δ ^ 3) Λ

def auxiliary_polynomial_system_height_bound_transcendence.good_hypothesis {δ : ℕ} {Λ : ℝ} (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω)
    (y : Ω) : Prop :=
  extend_eval_to_K ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y M.g = 0 ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t, y⟯ = ⊤ ∧ C.adjoin_finite_rank = M.g.natDegree
end Model

def valuation_finiteness_statement_height_bound_transcendence : Prop := ∀ (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω),
  (∀ v : theory_with_continuous_lub Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧ (∀ v b e, C.Over v b e → e ≤ C.adjoin_finite_rank) ∧
  (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.adjoin_finite_rank) ∧
  ∀ w : Ω, (∀ v : theory_with_continuous_lub Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) w

def derivation_valuation_inequality_height_bound_transcendence : Prop := ∀ (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (v : theory_with_continuous_lub Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) (e : ℕ) (j : ℤ)
  (w : Ω), C.Over v b e → v.1 w = exp (-j) → v.1 (e * (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * C.d w - j * w) < v.1 w

def iterated_operator_valuation_bound : Prop := ∀ (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (v : theory_with_continuous_lub Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) (e N M : ℕ)
  (R : algebraic_closure_Q_galois_stabilizer_arithmetic[X]) (w : Ω), C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ exp (M : ℤ) → v.1 (C.map_complement_finset (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.map_complement_finset (aeval C.t R) N M w) = v.1 w)
def inequality_implies_bound : Prop := derivation_valuation_inequality_height_bound_transcendence → iterated_operator_valuation_bound

def pi_transcendence_via_valuation : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
  (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (v : theory_with_continuous_lub Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) (e : ℕ), M.good_hypothesis i C y →
    C.Over v b e → 2 ≤ e → extend_eval_to_K i b 0 (.C M.Δ) = 0 ∧ ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → algebraic_closure_Q_galois_stabilizer_arithmetic,
      v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / extend_eval_to_K ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y (.C M.Δ)) = exp (-1 : ℤ)

def norm_degree_bound : Prop := ∀ (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (g : ℕ) (s : Ω) (S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic), 2 ≤ g →
  integral_covering_and_lifting Ω g → C.valuation_t_bound → C.good_element_condition_derivation_valuation_bounds_5 s → (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.adjoin_finite_rank ∧ ∃ l ≤ S.card * C.adjoin_finite_rank, ∀ A B : algebraic_closure_Q_galois_stabilizer_arithmetic[X], B ≠ 0 →
      (Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A → 2 * C.adjoin_finite_rank < B.natDegree

def shift_degree_preservation_statement : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]
  (C : step_function_structure_matrix_step_filtration_foundations Ω) (s : Ω) (a l : ℕ) (G : (analytic_growth_bounds K)[X]), 1 ≤ a → 2 ≤ C.adjoin_finite_rank → monic_homogeneous_degree_condition a C.adjoin_finite_rank G → algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : algebraic_closure_Q_galois_stabilizer_arithmetic[X], B ≠ 0 → (Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      2 * C.adjoin_finite_rank < B.natDegree) →
    atlas_data_structure a C.adjoin_finite_rank G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

def model_existence_property : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → good_polynomial_height_bound_transcendence (MvPolynomial.map i G) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ∃ (M : auxiliary_polynomial_system_height_bound_transcendence K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (C : step_function_structure_matrix_step_filtration_foundations Ω)
      (y : Ω) (g : ℕ), M.good_hypothesis i C y ∧ C.valuation_t_bound ∧ 2 ≤ g ∧ integral_covering_and_lifting Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, extend_eval_to_K (RingHom.id K) t₀ y₀ M.g = 0 ∧ diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + diophantine_approximation_height_bounds.ht t₀)

def rational_approximation_step_height_bound_transcendence : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
  (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.good_hypothesis i C y →
    field_extension_data A (2 * δ ^ 3) L → ∃ A' : (𝓞 K)[X][X], field_extension_data A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := extend_eval_to_K ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y
      C.map_complement_finset (ev (.C M.R)) δ (2 * δ ^ 4) (ev A / ev (.C M.Δ)) = ev A' / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1)

def integrality_step : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
  (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω), M.good_hypothesis i C y →
    ∃ A : (𝓞 K)[X][X], field_extension_data A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := extend_eval_to_K ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y
      C.good_element_condition_derivation_valuation_bounds_5 (ev A / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1))
def main_theorem_implication_height_bound_transcendence : Prop := valuation_finiteness_statement_height_bound_transcendence → derivation_valuation_inequality_height_bound_transcendence → iterated_operator_valuation_bound → pi_transcendence_via_valuation → rational_approximation_step_height_bound_transcendence → integrality_step

def auxiliary_polynomial_construction_height_bound_transcendence : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ)
  (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.good_hypothesis i C y →
    field_extension_data A m L → n ≤ m →
    let ev := extend_eval_to_K ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) (ev A / ev (.C M.Δ) ^ n) →
    ∃ G : (analytic_growth_bounds K)[X], monic_homogeneous_degree_condition (2 * δ * m) C.adjoin_finite_rank G ∧ polynomial_in_X_height G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t]) (ev A / ev (.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, extend_eval_to_K (RingHom.id K) t₀ y₀ M.g = 0 →
        diophantine_approximation_height_bounds.ht t₀ ≤ Λ + 1 ∨ ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

def factorization_bound_statement : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → good_polynomial_height_bound_transcendence (MvPolynomial.map i G) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (analytic_growth_bounds K)[X]) (α β : K) (lam : analytic_growth_bounds K), atlas_data_structure (28 * δ ^ 9) N G' α β lam ∧
      polynomial_in_X_height G' + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, diophantine_approximation_height_bounds.ht (P j) ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + diophantine_approximation_height_bounds.ht t)
def final_implication_chain_height_bound_transcendence : Prop :=
  model_existence_property → pi_transcendence_via_valuation → integrality_step → auxiliary_polynomial_construction_height_bound_transcendence → norm_degree_bound → shift_degree_preservation_statement → factorization_bound_statement
def conclusion_implication : Prop := factorization_bound_statement → diophantine_height_bounds.height_bound_with_explicit_constants_diophantine_height_bounds_3 → growth_bound_monotonicity

end bounded_height_framework.height_bound_transcendence
