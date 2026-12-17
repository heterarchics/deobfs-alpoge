import Proofs.transcendence_valuation_bounds
import Proofs.bivariate_irreducibility_height
import Proofs.irreducibility_height_bounds_2
import Proofs.weighted_poly_irreducibility

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial IntermediateField Module height_bound_transcendence D

def energy_sum_def {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : Prop := ∀ j, A.coeff j ≠ 0 → (A.coeff j).natDegree + j ≤ e

def ranked_field_data (G : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (x y : Ω) : Prop :=
  Irreducible G ∧ Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤ ∧ MvPolynomial.aeval ![x, y] G = 0

def main_bivariate_statement : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ranked_field_data (MvPolynomial.map i G) x y →
    ∃ (M : auxiliary_polynomial_system_height_bound_transcendence K δ ((δ * finrank ℚ K + 2) ^ 20 * (H + 1))) (C : step_function_structure_matrix_step_filtration_foundations Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ (δ * finrank ℚ K + 2) ^ 20 * (H + 1) ∧ C.t = x - κ * y ∧
      M.good_hypothesis i C (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (i a₀) * y) ∧ energy_sum_def M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → extend_eval_to_K (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def norm_degree_bound : Prop := ∀ (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (g n : ℕ) (s : Ω) (S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic),
  integral_covering_and_lifting Ω g → {v : theory_with_continuous_lub Ω | 1 < v.1 C.t}.encard = n → 2 < 2 * g + n → C.good_element_condition_derivation_valuation_bounds_5 s →
  (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.adjoin_finite_rank ∧ ∃ l ≤ S.card * C.adjoin_finite_rank, ∀ A B : algebraic_closure_Q_galois_stabilizer_arithmetic[X], B ≠ 0 →
      (Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A → C.adjoin_finite_rank < B.natDegree

def shift_degree_preservation_statement : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]
  (C : step_function_structure_matrix_step_filtration_foundations Ω) (s : Ω) (a l : ℕ) (G : (analytic_growth_bounds K)[X]), 1 ≤ a → 2 ≤ C.adjoin_finite_rank → monic_homogeneous_degree_condition a C.adjoin_finite_rank G → algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : algebraic_closure_Q_galois_stabilizer_arithmetic[X], B ≠ 0 → (Algebra.norm algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.adjoin_finite_rank < B.natDegree) →
    atlas_data_structure a C.adjoin_finite_rank l (map_aeval_to_polynomial G) ∧ Irreducible ((map_aeval_to_polynomial G).map (mapRingHom (algebraMap K (AlgebraicClosure K)))) ∧
      sum_of_coefficient_valuations (map_aeval_to_polynomial G) ≤ polynomial_in_X_height G ∧ ∀ t₀ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = eval_polynomial_at_pair (map_aeval_to_polynomial G) t₀ s₀

def height_bounds_4 : Prop :=
  pi_transcendence_via_valuation → integrality_step → auxiliary_polynomial_construction_height_bound_transcendence → main_bivariate_statement → norm_degree_bound → shift_degree_preservation_statement → galois_prime_series_summability → height_bound_siegel_lemma

def bivariate_height_bound : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), field_extension_data f δ H →
  irreducible_poly_transcendental_condition (MvPolynomial.map (Int.castRingHom algebraic_closure_Q_galois_stabilizer_arithmetic) f) g n → 2 < 2 * g + n → ∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 →
    ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))
def height_power_inequalities : Prop := height_bound_siegel_lemma → bivariate_height_bound

def irreducible_factorization_or_special_form : Prop := ∀ G : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic,
  (Irreducible G → (∃ a b : algebraic_closure_Q_galois_stabilizer_arithmetic, a ≠ 0 ∧ G = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨ ∃ g n, irreducible_poly_transcendental_condition G g n) ∧
  ∀ g n, irreducible_poly_transcendental_condition G g n → 1 ≤ n

def top {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (e + 1), monomial j ((A.coeff j).coeff (e - j))
def val {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (t y : Ω) (A : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X]) : Ω :=
  A.eval₂ (eval₂RingHom (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω) t) y
def Flat {δ : ℕ} {Λ : ℝ} (M : auxiliary_polynomial_system_height_bound_transcendence ℚ δ Λ) : Prop := energy_sum_def M.g M.g.natDegree ∧
  ((top M.g M.g.natDegree).map ((algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).comp (algebraMap (𝓞 ℚ) ℚ))).Separable
def maximal_valuation_at {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (o : theory_with_continuous_lub Ω) (u : Ω) : Prop :=
  o.1 u = WithZero.exp (1 : ℤ) ∧ ∀ v : theory_with_continuous_lub Ω, v ≠ o → v.1 u ≤ 1

def flat_reduction_step : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω),
  M.good_hypothesis (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) C y → energy_sum_def M.g M.g.natDegree →
    ∃ (M' : auxiliary_polynomial_system_height_bound_transcendence ℚ δ ((δ + 2) ^ 20 * (Λ + 1))) (C' : step_function_structure_matrix_step_filtration_foundations Ω) (b : ℕ), b ≤ 2 * δ ^ 3 ∧ C'.t = (C.t - b)⁻¹ ∧
      M'.good_hypothesis (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) C' (y * C'.t) ∧ Flat M'

def bounded_basis_structure : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω),
  M.good_hypothesis (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) C y → ∃ (r n : ℕ) (A : Fin r → (𝓞 ℚ)[X][X]), r ≤ (δ + 2) ^ 6 ∧ n ≤ (δ + 2) ^ 12 ∧
    let ev := extend_eval_to_K ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)) C.t y
    (∀ ν, height_bound_transcendence.field_extension_data (A ν) ((δ + 2) ^ 20) ((δ + 2) ^ 30 * (Λ + 1)) ∧
      IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) (ev (A ν) / ev (.C M.Δ) ^ n)) ∧
    ∀ w : Ω, IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) w →
      ∃ (α : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X]) (c : Fin r → algebraic_closure_Q_galois_stabilizer_arithmetic), w = val C.t y α + ∑ ν, c ν • (ev (A ν) / ev (.C M.Δ) ^ n)
def hypotheses_to_integral_span : Prop := valuation_finiteness_statement_height_bound_transcendence → derivation_valuation_inequality_height_bound_transcendence → iterated_operator_valuation_bound → pi_transcendence_via_valuation → rational_approximation_step_height_bound_transcendence → bounded_basis_structure

def flat_valuation_bijection : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω),
  M.good_hypothesis (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) C y → Flat M → C.valuation_t_bound ∧ (∀ v : theory_with_continuous_lub Ω, v.1 y ≤ max 1 (v.1 C.t)) ∧
    ∃ θ : theory_with_continuous_lub Ω → algebraic_closure_Q_galois_stabilizer_arithmetic, Set.BijOn θ {v | 1 < v.1 C.t}
        {η | ((top M.g M.g.natDegree).map ((algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).comp (algebraMap (𝓞 ℚ) ℚ))).eval η = 0} ∧
      ∀ (A : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X]) (e : ℕ), A.natDegree < M.g.natDegree →
        (energy_sum_def A e ↔ ∀ v : theory_with_continuous_lub Ω, 1 < v.1 C.t → v.1 (val C.t y A) ≤ WithZero.exp (e : ℤ)) ∧
        (energy_sum_def A e → ∀ v : theory_with_continuous_lub Ω, 1 < v.1 C.t →
          (v.1 (val C.t y A) < WithZero.exp (e : ℤ) ↔ (top A e).eval (θ v) = 0))

def valuation_ring_generation : Prop := ∀ (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (o : theory_with_continuous_lub Ω),
  (integral_covering_and_lifting Ω 0 → ∃ u, maximal_valuation_at o u) ∧ ∀ u, maximal_valuation_at o u → algebraic_closure_Q_galois_stabilizer_arithmetic⟮u⟯ = ⊤ ∧
    ∃ Q : algebraic_closure_Q_galois_stabilizer_arithmetic[X], Q ≠ 0 ∧ Q.natDegree ≤ C.adjoin_finite_rank ∧ ∀ φ : Ω, (∀ v : theory_with_continuous_lub Ω, v.1 φ ≤ max 1 (v.1 C.t)) →
      ∃ A : algebraic_closure_Q_galois_stabilizer_arithmetic[X], A.natDegree ≤ C.adjoin_finite_rank ∧ φ * aeval u Q = aeval u A

def number_field_embedding_existence_irreducibility_height_bounds : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω)
  (y : Ω), M.good_hypothesis (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) C y → Flat M → integral_covering_and_lifting Ω 0 →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (A : (𝓞 E)[X][X]) (n : ℕ) (o : theory_with_continuous_lub Ω),
      n ≤ (δ + 2) ^ 12 ∧ height_bound_transcendence.field_extension_data A ((δ + 2) ^ 40) ((δ + 2) ^ 100 * (Λ + 1)) ∧
      maximal_valuation_at o (extend_eval_to_K ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y A /
        extend_eval_to_K ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)) C.t y (.C M.Δ) ^ n)
def hypotheses_to_number_field_embedding : Prop := valuation_finiteness_statement_height_bound_transcendence → bounded_basis_structure → flat_valuation_bijection → valuation_ring_generation → cramer_rule_determinant → number_field_embedding_existence_irreducibility_height_bounds

def bivariate_poly_equivalence {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (x y : Ω) (δ : ℕ) (L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (A B Q : E[X]) (u : Ω), algebraic_closure_Q_galois_stabilizer_arithmetic⟮u⟯ = ⊤ ∧ Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, diophantine_approximation_height_bounds.ht (P.coeff k) ≤ L) ∧
    x * aeval u (Q.map i) = aeval u (A.map i) ∧ y * aeval u (Q.map i) = aeval u (B.map i)

def flat_module_height_bound : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : auxiliary_polynomial_system_height_bound_transcendence ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω)
  (y : Ω), M.good_hypothesis (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) C y → Flat M → integral_covering_and_lifting Ω 0 → bivariate_poly_equivalence C.t y δ ((δ + 2) ^ 150 * (Λ + 1))
def main_theorem_module_case : Prop := number_field_embedding_existence_irreducibility_height_bounds → flat_valuation_bijection → valuation_ring_generation → cramer_rule_determinant → flat_module_height_bound

def bivariate_polynomial_height_bound_irreducibility_height_bounds : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (x y : Ω),
  field_extension_data f δ H → ranked_field_data (MvPolynomial.map (Int.castRingHom algebraic_closure_Q_galois_stabilizer_arithmetic) f) x y → integral_covering_and_lifting Ω 0 →
    bivariate_poly_equivalence x y δ ((δ + 2) ^ 200 * (H + 1))
def height_subadditivity_bounds : Prop := main_bivariate_statement → flat_reduction_step → flat_module_height_bound → bivariate_polynomial_height_bound_irreducibility_height_bounds

end bounded_height_framework.irreducibility_height_bounds
