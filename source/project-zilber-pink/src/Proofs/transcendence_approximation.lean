import Mathlib
import Proofs.sparse_generator_transcendence
import Proofs.schining_analytic_continuation
import Proofs.germ_transcendence_foundation
import Proofs.annihilator_submodule_monomials
import Proofs.complex_test_function

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

open abc_analytic_foundation ideal_geometry_conjectures bounded_height_finiteness MvPolynomial Filter Topology
open ideal_geometry_conjectures.Z (tuple_relation_property_singleton CoefficientData extend_polynomials_to_complex)
open roth_type_height_bounds (height_of_evaluation)

noncomputable section

section
variable (K : Type) {F F' ι I : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
def respects_quadratic_scaling (δ : ℕ) (y : ι → F) (S : Finset ι) : Prop :=
  ∃ G : MvPolynomial ι K, G ≠ 0 ∧ G.totalDegree ≤ δ ∧ (∀ i ∈ G.vars, i ∈ S) ∧ aeval y G = 0
def good_tuple_structure_polynomial_representation_and_determinant_solvers (δ z : ℕ) (y : ι → F) : Prop := ∀ S : Finset ι, S.card = z + 1 → respects_quadratic_scaling K δ y S
def transcendence_approximation_condition (δ e : ℕ) (η : ι → F) (y : ι → F') : Prop :=
  (∀ G : MvPolynomial ι K, aeval η G = 0 → aeval y G = 0) ∧
  (∀ G : MvPolynomial ι K, G.totalDegree ≤ e → aeval y G = 0 → aeval η G = 0) ∧
  ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ respects_quadratic_scaling K δ η S
variable {K}
def eval_univariate_at_point (t : I → F) (u : F) (m : Polynomial (MvPolynomial I K)) : F :=
  Polynomial.eval₂ (aeval t : MvPolynomial I K →ₐ[K] F).toRingHom u m
end

def definable_lattice_transfer : Prop :=
  ∀ (K F I ι : Type) [Field K] [Field F] [Algebra K F] [Fintype I] [Fintype ι] (M δ : ℕ) (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I K)) (G : MvPolynomial ι K), Fintype.card I ≤ M → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → (∀ j, (m j).natDegree ≤ δ ∧ (∀ k, ((m j).coeff k).totalDegree ≤ δ) ∧ aeval t (m j).leadingCoeff ≠ 0 ∧
      eval_univariate_at_point t (η j) (m j) = 0) → G.totalDegree ≤ δ → aeval η G ≠ 0 → ∃ R : Polynomial (MvPolynomial I K),
        R.coeff 0 ≠ 0 ∧ (R.coeff 0).totalDegree ≤ δ ^ (2 * M + 4) ∧ eval_univariate_at_point t (aeval η G) R = 0

def jet_patch_extension : Prop :=
  ∀ (K Ω F I ι : Type) [Field K] [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra K Ω] [Algebra K F] [Fintype ι]
    (t : I → Ω) (z : I → F) (y : ι → F) (m : ι → Polynomial (MvPolynomial I K)), AlgebraicIndependent K t →
    (∀ j, aeval z (m j).leadingCoeff ≠ 0 ∧ eval_univariate_at_point z (y j) (m j) = 0) → ∃ η : ι → Ω, (∀ j, eval_univariate_at_point t (η j) (m j) = 0) ∧
      ∀ G : MvPolynomial (I ⊕ ι) K, aeval (Sum.elim t η) G = 0 → aeval (Sum.elim z y) G = 0

def uniform_property : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ), Countable K → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → ∃ (intermediate_field_witness : ℕ) (η : ι → ℂ), δ ≤ intermediate_field_witness ∧ intermediate_field_witness ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ transcendence_approximation_condition K intermediate_field_witness (intermediate_field_witness ^ 2) η y

def frame_orthogonality_property : Prop :=
  ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [Algebra K F] [Fintype ι] (δ : ℕ) (η l : ι → F),
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ respects_quadratic_scaling K δ η S) → (∀ G : MvPolynomial ι K, G.totalDegree ≤ δ →
      aeval η G = 0 → ∑ j, aeval η (pderiv j G) * l j = 0) → ∃ D : Derivation K F F, ∀ j, D (η j) = l j

def extension_rank_statement : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (F ι κ : Type) [Field F] [Algebra K F] [Fintype ι] [Fintype κ] (y l : ι → F) (w : κ → F),
    Countable K → (∀ G : MvPolynomial ι K, aeval y G = 0 → ∑ j, aeval y (pderiv j G) * l j = 0) →
    ∃ (E : IntermediateField K F) (φ : E →ₐ[K] ℂ) (D : Derivation K ℂ ℂ) (y' l' : ι → E) (w' : κ → E),
      (∀ j, y' j = y j ∧ l' j = l j ∧ D (φ (y' j)) = φ (l' j)) ∧ ∀ k, w' k = w k

def derivation_approximation_existence_transcendence_approximation_main : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ) (D : Derivation K ℂ ℂ), Countable K →
    2 * Fintype.card ι ≤ M → M ≤ δ → 2 ≤ δ → ∃ (intermediate_field_witness : ℕ) (η : ι → ℂ) (D' : Derivation K ℂ ℂ), δ ≤ intermediate_field_witness ∧
      intermediate_field_witness ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ transcendence_approximation_condition K intermediate_field_witness intermediate_field_witness (Sum.elim η fun i => D' (η i)) (Sum.elim y fun i => D (y i))

def elliptic_curve_derivation_condition (D : ℂ → ℂ) (t P Q R : ℂ) : Prop :=
  Q ^ 3 ≠ R ^ 2 ∧ D P = D t * (P ^ 2 - Q) ∧ D Q = D t * (4 * (P * Q - R)) ∧ D R = D t * (6 * (P * R - Q ^ 2))

def analytic_function_polynomial_vanishing : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (ι : Type) (f : ι → ℂ → ℂ) (A B : ι → MvPolynomial ι C),
    (∀ i, AnalyticAt ℂ (f i) 0 ∧ aeval (fun k => f k 0) (B i) ≠ 0 ∧ D (f i 0) = deriv (f i) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), deriv (f i) s * aeval (fun k => f k s) (B i) = aeval (fun k => f k s) (A i)) →
    ∀ H : MvPolynomial ι C, aeval (fun k => f k 0) H = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (fun k => f k s) H = 0

def cross_domain_galois_bound : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C),
    (∀ i, D (t i) ≠ 0 ∧ elliptic_curve_derivation_condition D (t i) (P i) (Q i) (R i)) → H ≠ 0 → G ≠ 0 → aeval t H = 0 → aeval (append_five Q R) G = 0 →
      ∃ N ≤ G.totalDegree, j_related_by_hecke N (append_five Q R 0) (append_five Q R 1)

structure transcendence_setup_transcendence_approximation_main {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)) : Prop where
  finsupp_of_tuple : Countable k
  countable_alg_closed : algebraicClosure ℚ ℂ ≤ k
  mem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i)
  sub : I ⊆ T1
  ne : I.Nonempty
  ind : AlgebraicIndependent k fun i : I => x i
  alg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (x '' (I : Set (Fin n)))) (x i)
  existence_of_nonzero_scalar_j : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, j_related_by_hecke N (x i) (x a)

def p_adic_log_spectrum_bound : Prop :=
  ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), transcendence_setup_transcendence_approximation_main k x J T1 I →
    ∃ (D : Derivation k ℂ ℂ) (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n))
      (g : Fin n → Fin 4 → ℂ), (∀ G : MvPolynomial (Fin n) k, aeval (append_five Q R) G = 0 ↔ aeval x G = 0) ∧
      ∀ i, elliptic_curve_derivation_condition D (t i) (P i) (Q i) (R i) ∧ (D (t i) = 0 ↔ i ∈ J) ∧ (∀ e, D (g i e) = 0) ∧ (i ∉ J →
        (∀ b, a i = some b → b ∈ T1 \ I) ∧ g i 2 * w (a i) + g i 3 ≠ 0 ∧
          t i * (g i 2 * w (a i) + g i 3) = g i 0 * w (a i) + g i 1)

def pairwise_relation_polynomial : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : MvPolynomial (Fin 2) ℚ, Φ.totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] Φ = 0 ↔ j_related_by_hecke N x y

def separation_implies_finiteness : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k → transcendence_setup_transcendence_approximation_main k x J T1 I → 2 ≤ δ →
    ∃ ξ : Fin n → ℂ, transcendence_approximation_condition K (δ ^ ex n) δ ξ x ∧ (∀ i a N, i ∉ J → j_related_by_hecke N (ξ i) (ξ a) → N ≤ δ ^ ex n) ∧
      ∀ S : Finset (Fin n), Disjoint S J → (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ j_related_by_hecke N (ξ i) (ξ a)) →
        S.card + height_of_evaluation K (fun i : J => ξ i) + I.card ≤ T1.card + height_of_evaluation K ξ

def graded_finite_generation (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (abc_analytic_foundation.C.equivariance_data t) ℂ), AlgebraicIndependent ℚ t ∧
    FiniteDimensional (abc_analytic_foundation.C.equivariance_data t) K₀ ∧ Module.finrank (abc_analytic_foundation.C.equivariance_data t) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def local_parametrization_condition {n : ℕ} (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (main_structure_valuation_subgroup_factorization : Finset (Fin n)) (p : Fin n → ℂ) : Prop :=
  ∃ H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ), ∃ᶠ z in 𝓝[≠] p, ideal_geometry_conjectures.componentwise_lift z ∈ ideal_geometry_conjectures.variety_of_polynomial_system quadratic_form_bound_span ∧
    ∃ (g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ), ∀ i, (g i).det ≠ 0 ∧
      g i 0 0 * z (a i) + g i 0 1 = z i * (g i 1 0 * z (a i) + g i 1 1) ∧ (i ∈ main_structure_valuation_subgroup_factorization → g i 1 0 ≠ 0) ∧
      ∀ r s, (H i r s).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H i r s).evalEval t (g i r s) = 0

def bounded_height_density_property (ν : ℕ → ℕ) (h n₀ : ℕ) : Prop :=
  ∀ n ≤ n₀, ∀ (δ : ℕ) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (main_structure_valuation_subgroup_factorization : Finset (Fin n)) (T : ℝ)
    (pure_shimura_bounds_composite_structure : Finset (Fin n → ℂ)), (∀ G ∈ quadratic_form_bound_span, G.totalDegree ≤ δ) → 1 ≤ T →
    (∀ z ∈ pure_shimura_bounds_composite_structure, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ morse_condition quadratic_form_bound_span a main_structure_valuation_subgroup_factorization g z) →
    (ν δ : ℝ) * T ^ ((1 : ℝ) / h) < (pure_shimura_bounds_composite_structure.card : ℝ) → ∃ p ∈ pure_shimura_bounds_composite_structure, local_parametrization_condition quadratic_form_bound_span a main_structure_valuation_subgroup_factorization p

def x_var_high (z : ℂ) : Fin 4 → ℂ := ![2 * Real.pi * Complex.I * z / 12, EisensteinSeries.E2 (UpperHalfPlane.ofComplex z),
  ModularForm.E₄ (UpperHalfPlane.ofComplex z), ModularForm.E₆ (UpperHalfPlane.ofComplex z)]
def int_to_real_add_hom {F : Type} [CommRing F] (y : Fin 4 → F) : Fin 4 → F :=
  ![1, y 1 ^ 2 - y 2, 4 * (y 1 * y 2 - y 3), 6 * (y 1 * y 3 - y 2 ^ 2)]

def exists_torsion_bound : Prop :=
  ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n × Fin 4) ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) → ∀ᶠ z in 𝓝[≠] p,
    (∀ j, eval (fun k => x_var_high (z k.1) k.2) (F j) = 0) → (Matrix.of fun j i => ∑ e,
      eval (fun k => x_var_high (z k.1) k.2) (pderiv (i, e) (F j)) * int_to_real_add_hom (x_var_high (z i)) e).det = 0

def local_independence_on_subset {ι : Type} [Fintype ι] (g : zero_count_main.bracket_structure ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → Polynomial (Polynomial ℝ), ∀ᶠ x in 𝓝 p, g x = 0 → (∃ t, ∀ l ∈ Λ,
    (H l).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H l).evalEval t (x l) = 0) → ∀ i, i ∉ Λ → x i = p i

def quaternion_structure {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} (K : zero_count_main.local_data_structure_local_embedding_approximation_2 c) (S : ℕ) (L : List (zero_count_main.bracket_structure ι)) (g : zero_count_main.bracket_structure ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)) : Prop :=
  K.ok S L ∧ g ∈ zero_count_main.W L ^ S ∧ 1 ≤ T ∧
    (∀ p, ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ S ∧ ∀ x, eval x F = g (Λ.piecewise x p)) ∧
    ∀ p ∈ P, g p = 0 ∧ (∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) ∧ ∀ p' ∈ P,
      (g (Λ.piecewise p' p) = 0 → local_independence_on_subset g Λ (Λ.piecewise p' p)) ∧ ((∀ i, i ∉ Λ → p i = p' i) → p = p')

def cardinality_bound_property_transcendence_approximation_main : Prop :=
  ∀ (c : ℕ) (K : zero_count_main.local_data_structure_local_embedding_approximation_2 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (zero_count_main.bracket_structure ι)) (g : zero_count_main.bracket_structure ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), quaternion_structure K S L g Λ T P → ∀ p' ∈ P, (∀ p ∈ P, g (Λ.piecewise p' p) = 0) →
      P.card ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness (c + 1) S

def lub_bound_property : Prop :=
  ∀ (c : ℕ) (K : zero_count_main.local_data_structure_local_embedding_approximation_2 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (zero_count_main.bracket_structure ι)) (g : zero_count_main.bracket_structure ι)
    (Λ J : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), quaternion_structure K S L g Λ T P → S ≤ e → e ≤ 2 ^ (2 * S) → J ⊆ Λ →
    (∀ j ∈ Λ, j ∉ J → zero_count_main.vanishing_sum_condition ((2 * e) ^ S) (insert j J) P) → P.Nonempty →
      ∃ P', zero_count_main.dense_subset (zero_count_main.iterated_power_tower_bounded_height_finiteness (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P P' ∧
        (zero_count_main.vanishing_sum_condition ((2 * e) ^ S) J P' ∨ ∃ p' ∈ P', ∀ p ∈ P', g (Λ.piecewise p' p) = 0)

def existence_of_bound_fast_growing_bounds_algebraic_2 : Prop :=
  ∀ (c : ℕ) (K : zero_count_main.local_data_structure_local_embedding_approximation_2 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (zero_count_main.bracket_structure ι)) (g : zero_count_main.bracket_structure ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), quaternion_structure K S L g Λ T P →
      (P.card : ℝ) ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness (Λ.card + c + 11) S * T ^ (1 / (S : ℝ))

def nonunit_iff_valuation_lt_one (n h δ : ℕ) : ℕ := iterated_power_tower_bounded_height_finiteness (4 * n + 19) (8 * δ + h + 6 * n + 16)
def matrix_transform_vanishing : Prop := ∀ n h : ℕ, 1 ≤ h → bounded_height_density_property (nonunit_iff_valuation_lt_one n h) h n

def field_specialization_property : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ ℂ) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K)) (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n)
    (p : Fin n → ℂ), Countable K → (∀ i, 0 < (p i).im) → (∀ i ∈ main_structure_valuation_subgroup_factorization, a i = i) → (∀ i, i ∉ main_structure_valuation_subgroup_factorization → a i ∈ T) →
    local_parametrization_condition (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization p → ∃ (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k ∧
      transcendence_setup_transcendence_approximation_main k x J T1 I ∧ T1.card + ((J \ main_structure_valuation_subgroup_factorization).image a).card ≤ I.card + T.card ∧ (∀ G ∈ quadratic_form_bound_span, aeval x G = 0) ∧
      ∀ G : MvPolynomial (Fin n) K, aeval x G = 0 → aeval (ideal_geometry_conjectures.componentwise_lift p) G = 0

structure lie_submodule_congruence_data (A B : ℕ) (ν : ℕ → ℕ) (n : ℕ) : Prop where
  one : 1 ≤ A
  abc : elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B
  mono : Monotone ν
  le : ∀ x, x ≤ ν x
  nat_poly_bound_growth_bound_predicates : bounded_height_density_property ν (4 * entropy_bound_function B) n

def full_theorem_hypotheses_bundle (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (2 * entropy_bound_function B)
def gamma_delta_compatibility {n : ℕ} (X : ℕ) (x : Fin n → ℂ) : Prop := ∃ i k, ∃ N ≤ X, abc_analytic_foundation.projection_pair_data N x i k

def subharmonic_constancy : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K)),
    lie_submodule_congruence_data A B ν n → graded_finite_generation D K → 2 ≤ δ → (∀ i, IsAlgebraic K (x i)) → tuple_relation_property_singleton x r → r < n →
    (∀ G ∈ quadratic_form_bound_span, G.totalDegree ≤ δ ∧ aeval x G = 0) → gamma_delta_compatibility ((4 * A * D * ν δ) ^ (2 * entropy_bound_function B)) x ∨
      ∃ (σ : ℂ →ₐ[K] ℂ) (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n) (p : Fin n → ℂ), T.card ≤ r ∧ CoefficientData T main_structure_valuation_subgroup_factorization a x ∧
        (∀ i, 0 < (p i).im) ∧ local_parametrization_condition (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization p ∧ ideal_geometry_conjectures.componentwise_lift p = fun i => σ (x i)

def Core (al : Prop) : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r v : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ), lie_submodule_congruence_data A B ν n → graded_finite_generation D K → 2 ≤ δ →
    (al → ∀ i, IsAlgebraic K (x i)) → good_tuple_structure_polynomial_representation_and_determinant_solvers K δ v x → tuple_relation_property_singleton x r → r + v < n + height_of_evaluation K x → gamma_delta_compatibility (full_theorem_hypotheses_bundle ν A B D n δ) x

def is_special_vector_id : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), lie_submodule_congruence_data A B ν n →
    graded_finite_generation D K → 2 ≤ δ → p.IsPrime → q.IsPrime → p ≤ q → sparse_generator_exists K δ p → codimension_irreducible_component_dimension_3 q < codimension_irreducible_component_dimension_3 p →
      ∃ i k, ∃ N ≤ full_theorem_hypotheses_bundle ν A B D n δ, (∀ y ∈ complex_affine_variety q, j_related_by_hecke N (y i) (y k)) ∧ ¬ ∀ y ∈ complex_affine_variety p, j_related_by_hecke N (y i) (y k)

def is_pull_family {k ι : Type} [Field k] (K : Set k) (δ : ℕ) (S : Finset ι) (G : MvPolynomial ι k) : Prop :=
  G ≠ 0 ∧ G.totalDegree ≤ δ ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def ideal_decomposition_property : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] (n δ : ℕ) (K : Subfield k) (I : Finset ι) (G : ι → MvPolynomial ι k),
    Fintype.card ι ≤ n → n ≤ δ → 2 ≤ δ → (∀ j, j ∉ I → is_pull_family K δ (insert j I) (G j)) →
    ∃ (R : ι → MvPolynomial ι k) (Qs : Finset (Ideal (MvPolynomial ι k))), Qs.card ≤ δ ^ n ∧
      (∀ j, is_pull_family K δ I (R j) ∧ (j ∉ I → ∀ x, eval x (R j) ≠ 0 → {u | eval (Function.update x j u) (G j) = 0}.Finite)) ∧
      (∀ q' ∈ Qs, q'.IsPrime ∧ (∀ j, j ∉ I → G j ∈ q') ∧ (∀ F ∈ q', F.vars ⊆ I → F = 0) ∧ ∀ e F, δ ≤ e →
        is_pull_family K e Finset.univ F → F ∉ q' → ∃ R' ∈ q' ⊔ Ideal.span {F}, is_pull_family K (e ^ (2 * n + 4)) I R') ∧
      ∀ q : Ideal (MvPolynomial ι k), q.IsPrime → (∀ j, j ∉ I → G j ∈ q) → (∃ j, R j ∈ q) ∨ ∃ q' ∈ Qs, q' ≤ q

def finite_prime_chain_bound : Prop :=
  ∀ (n δ : ℕ) (K : IntermediateField ℚ ℂ) (f : ℕ → ℕ) (𝒬 : Set (Ideal (MvPolynomial (Fin n) ℂ))), n ≤ δ → 2 ≤ δ →
    Monotone f → (∀ x, x ≤ f x) → (∀ q ∈ 𝒬, q.IsPrime) →
    (∀ e q', δ ≤ e → q'.IsPrime → sparse_generator_exists K e q' → ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f e ∧
      (∀ F ∈ Fs, is_pull_family (K : Set ℂ) (f e) Finset.univ F ∧ F ∉ q') ∧ ∀ q ∈ 𝒬, q' < q → ∃ F ∈ Fs, F ∈ q) →
    𝒬.Finite ∧ 𝒬.ncard ≤ ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 ∧
      ∀ q ∈ 𝒬, sparse_generator_exists K ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) q

def coordinate_bound_for_prime_ideal : Prop :=
  ∀ (A B n e D : ℕ) (K : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B → graded_finite_generation D K →
    1 ≤ e → q.IsPrime → sparse_generator_exists K e q → (∀ i c, j_invariant_of_algebraic_tau c → (∀ x ∈ complex_affine_variety q, x i = c) → bounded_quadratic_algebraic_number ((2 * A * D * e) ^ entropy_bound_function B : ℕ) c) ∧
      ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ complex_affine_variety q, ¬ j_invariant_of_algebraic_tau (x i)) → (∀ x ∈ complex_affine_variety q, j_related_by_hecke N (x i) (x k)) →
        N ≤ (2 * A * D * e) ^ entropy_bound_function B

def compose_choice (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (entropy_bound_function B * 2 ^ (n + 10))

def iterated_bound_implies_property : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)), lie_submodule_congruence_data A B ν n →
    graded_finite_generation D K → n ≤ δ → 2 ≤ δ → bounded_degree_cut K δ p → bounded_separated_set_def K ((compose_choice ν A B D n)^[n + 2] δ) p

structure cumulative_implication_chain_structure : Prop where
  rel : definable_lattice_transfer
  lift : jet_patch_extension
  implies_coeff_descent : definable_lattice_transfer → jet_patch_extension → uniform_property
  cons_vector : frame_orthogonality_property
  emb : frame_orthogonality_property → extension_rank_statement
  derivation_approximation : frame_orthogonality_property → uniform_property → derivation_approximation_existence_transcendence_approximation_main
  epsilon_difference_divisibility : analytic_function_polynomial_vanishing
  rat : analytic_function_polynomial_vanishing → cross_domain_galois_bound
  log : extension_rank_statement → pairwise_relation_polynomial → p_adic_log_spectrum_bound
  phi : pairwise_relation_polynomial
  wz : derivation_approximation_existence_transcendence_approximation_main → cross_domain_galois_bound → p_adic_log_spectrum_bound → pairwise_relation_polynomial → separation_implies_finiteness
  to_transfer_data : separation_implies_finiteness → pairwise_relation_polynomial → main_statement_univ
  fork : definable_lattice_transfer → jet_patch_extension → ideal_decomposition_property
  ring_hom_agreement_on_vanishing_elements : zero_count_main.master_axioms → zero_count_main.ring_closure_property → cardinality_bound_property_transcendence_approximation_main
  low : zero_count_main.master_axioms → zero_count_main.polynomial_construction_step → ideal_decomposition_property → lub_bound_property
  finsupp_of_tuple : zero_count_main.master_axioms → cardinality_bound_property_transcendence_approximation_main → lub_bound_property → existence_of_bound_fast_growing_bounds_algebraic_2
  nat_poly_bound_growth_bound_predicates : zero_count_main.master_axioms → bounded_height_finiteness.K.j_extended_combined_conditions → existence_of_bound_fast_growing_bounds_algebraic_2 → matrix_transform_vanishing
  fin : exists_torsion_bound
  acc : extension_rank_statement → cross_domain_galois_bound → pairwise_relation_polynomial → exists_torsion_bound → field_specialization_property
  matrix_left_inverse : matrix_entry_bound_bounded_height_finiteness → iterated_exponential_bounds → subharmonic_constancy
  pair_four_eq_neg_2 : subharmonic_constancy → field_specialization_property → separation_implies_finiteness → pairwise_relation_polynomial → Core True
  matrix_right_inverse : Core True → Core False
  one_le_I_one : Core False → is_special_vector_id
  tree : ideal_decomposition_property → finite_prime_chain_bound
  complex_linear_map_factorization : iterated_exponential_bounds → coordinate_bound_for_prime_ideal
  top : finite_prime_chain_bound → is_special_vector_id → pairwise_relation_polynomial → coordinate_bound_for_prime_ideal → iterated_bound_implies_property
  num : matrix_transform_vanishing → iterated_bound_implies_property → main_statement_field

theorem main_theorem_from_bundle_zero_count_main (l : cumulative_implication_chain_structure) : main_statement_univ ∧ (zero_count_main.master_axioms → zero_count_main.ring_closure_property → zero_count_main.polynomial_construction_step → bounded_height_finiteness.K.j_extended_combined_conditions → matrix_entry_bound_bounded_height_finiteness → iterated_exponential_bounds → matrix_transform_vanishing ∧ main_statement_field) :=
  have e := l.emb l.cons_vector
  have r := l.rat l.epsilon_difference_divisibility
  have w := l.wz (l.derivation_approximation l.cons_vector (l.implies_coeff_descent l.rel l.lift)) r (l.log e l.phi) l.phi
  have f := l.fork l.rel l.lift
  ⟨l.to_transfer_data w l.phi, fun al t_is_divisible_by_p hy b_jacobi_identity h7 lo =>
    have p := l.nat_poly_bound_growth_bound_predicates al b_jacobi_identity (l.finsupp_of_tuple al (l.ring_hom_agreement_on_vanishing_elements al t_is_divisible_by_p) (l.low al hy f))
    ⟨p, l.num p (l.top (l.tree f) (l.one_le_I_one (l.matrix_right_inverse (l.pair_four_eq_neg_2 (l.matrix_left_inverse h7 lo) (l.acc e r l.phi l.fin) w l.phi))) l.phi (l.complex_linear_map_factorization lo))⟩⟩

end

end transcendence_approximation_main
