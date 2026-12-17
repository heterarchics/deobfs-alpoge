import Proofs.height_bound_transcendence
import Proofs.diophantine_height_bounds_7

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

def frame_degree : ℕ := finrank algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ Ω
def Over (v : valuation_subring_data_reduced_basis_valuation Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) (e : ℕ) : Prop := 0 < e ∧ v.1 (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) = exp (-e : ℤ)
def valuation_t_bound : Prop := ∀ v : valuation_subring_data_reduced_basis_valuation Ω, 1 < v.1 C.t → v.1 C.t = exp (1 : ℤ)
def injectivity_condition (s : Ω) : Prop := IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) s ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t, s⟯ = ⊤ ∧
  ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = exp (e - 1 : ℤ)
def map_complement_finset (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w
end step_function_structure_matrix_step_filtration_foundations

section Model
variable {K : Type} [Field K] [NumberField K]

def field_extension_data (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop := P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

def gen_element_of_index_schanuel_main_existence {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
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
  bezout_identity_polynomial : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : field_extension_data g (2 * δ ^ 3) Λ ∧ field_extension_data B (2 * δ ^ 3) Λ ∧ field_extension_data (C Δ) (2 * δ ^ 3) Λ ∧ field_extension_data (C R) (2 * δ ^ 3) Λ

def auxiliary_polynomial_system_height_bound_transcendence.good_hypothesis {δ : ℕ} {Λ : ℝ} (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω)
    (y : Ω) : Prop :=
  gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y M.g = 0 ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t, y⟯ = ⊤ ∧ C.frame_degree = M.g.natDegree
end Model

def valuation_finiteness_statement_height_bound_transcendence : Prop := ∀ (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω),
  (∀ v : valuation_subring_data_reduced_basis_valuation Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧ (∀ v b e, C.Over v b e → e ≤ C.frame_degree) ∧
  (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.frame_degree) ∧
  ∀ w : Ω, (∀ v : valuation_subring_data_reduced_basis_valuation Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) w

def derivation_ratio_height_bound_derivation_height_main : Prop := ∀ (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (v : valuation_subring_data_reduced_basis_valuation Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) (e : ℕ) (j : ℤ)
  (w : Ω), C.Over v b e → v.1 w = exp (-j) → v.1 (e * (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * C.d w - j * w) < v.1 w

def iterated_operator_valuation_bound : Prop := ∀ (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (v : valuation_subring_data_reduced_basis_valuation Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) (e N M : ℕ)
  (R : algebraic_closure_Q_galois_stabilizer_arithmetic[X]) (w : Ω), C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ exp (M : ℤ) → v.1 (C.map_complement_finset (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.map_complement_finset (aeval C.t R) N M w) = v.1 w)
def inequality_implies_bound : Prop := derivation_ratio_height_bound_derivation_height_main → iterated_operator_valuation_bound

def finite_place_uniformizer : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
  (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (v : valuation_subring_data_reduced_basis_valuation Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic) (e : ℕ), M.good_hypothesis i C y →
    C.Over v b e → 2 ≤ e → gen_element_of_index_schanuel_main_existence i b 0 (.C M.Δ) = 0 ∧ ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → algebraic_closure_Q_galois_stabilizer_arithmetic,
      v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y (.C M.Δ)) = exp (-1 : ℤ)

def norm_degree_bound : Prop := ∀ (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (g : ℕ) (s : Ω) (S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic), 2 ≤ g →
  integral_covering_and_lifting Ω g → C.valuation_t_bound → C.injectivity_condition s → (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.frame_degree ∧ ∃ l ≤ S.card * C.frame_degree, ∀ A B : algebraic_closure_Q_galois_stabilizer_arithmetic[X], B ≠ 0 →
      (Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A → 2 * C.frame_degree < B.natDegree

def derivation_irreducibility_criterion : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]
  (C : step_function_structure_matrix_step_filtration_foundations Ω) (s : Ω) (a l : ℕ) (G : (analytic_growth_bounds K)[X]), 1 ≤ a → 2 ≤ C.frame_degree → quotient_etale_pderiv_vanishing a C.frame_degree G → algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : algebraic_closure_Q_galois_stabilizer_arithmetic[X], B ≠ 0 → (Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      2 * C.frame_degree < B.natDegree) →
    matrix_step_function_data_structure a C.frame_degree G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

def cone_ratio_lift : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → good_polynomial_height_bound_transcendence (MvPolynomial.map i G) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ∃ (M : auxiliary_polynomial_system_height_bound_transcendence K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (C : step_function_structure_matrix_step_filtration_foundations Ω)
      (y : Ω) (g : ℕ), M.good_hypothesis i C y ∧ C.valuation_t_bound ∧ 2 ≤ g ∧ integral_covering_and_lifting Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, gen_element_of_index_schanuel_main_existence (RingHom.id K) t₀ y₀ M.g = 0 ∧ diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + diophantine_approximation_height_bounds.ht t₀)

def rational_approximation_step_height_bound_transcendence : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
  (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.good_hypothesis i C y →
    field_extension_data A (2 * δ ^ 3) L → ∃ A' : (𝓞 K)[X][X], field_extension_data A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y
      C.map_complement_finset (ev (.C M.R)) δ (2 * δ ^ 4) (ev A / ev (.C M.Δ)) = ev A' / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1)

def integrality_step : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
  (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω), M.good_hypothesis i C y →
    ∃ A : (𝓞 K)[X][X], field_extension_data A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y
      C.injectivity_condition (ev A / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1))
def main_theorem_implication_height_bound_transcendence : Prop := valuation_finiteness_statement_height_bound_transcendence → derivation_ratio_height_bound_derivation_height_main → iterated_operator_valuation_bound → finite_place_uniformizer → rational_approximation_step_height_bound_transcendence → integrality_step

def auxiliary_polynomial_construction_height_bound_transcendence : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ)
  (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.good_hypothesis i C y →
    field_extension_data A m L → n ≤ m →
    let ev := gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) (ev A / ev (.C M.Δ) ^ n) →
    ∃ G : (analytic_growth_bounds K)[X], quotient_etale_pderiv_vanishing (2 * δ * m) C.frame_degree G ∧ polynomial_in_X_height G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t]) (ev A / ev (.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, gen_element_of_index_schanuel_main_existence (RingHom.id K) t₀ y₀ M.g = 0 →
        diophantine_approximation_height_bounds.ht t₀ ≤ Λ + 1 ∨ ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

def factorization_bound_statement : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → good_polynomial_height_bound_transcendence (MvPolynomial.map i G) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (analytic_growth_bounds K)[X]) (α β : K) (lam : analytic_growth_bounds K), matrix_step_function_data_structure (28 * δ ^ 9) N G' α β lam ∧
      polynomial_in_X_height G' + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, diophantine_approximation_height_bounds.ht (P j) ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + diophantine_approximation_height_bounds.ht t)
def final_implication_chain_height_bound_transcendence : Prop :=
  cone_ratio_lift → finite_place_uniformizer → integrality_step → auxiliary_polynomial_construction_height_bound_transcendence → norm_degree_bound → derivation_irreducibility_criterion → factorization_bound_statement
def conclusion_implication : Prop := factorization_bound_statement → diophantine_height_bounds.height_bound_with_explicit_constants_diophantine_height_bounds_3 → solution_encoding_type

end bounded_height_framework.height_bound_transcendence
