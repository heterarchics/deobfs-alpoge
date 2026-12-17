import Mathlib
import Proofs.normalized_log_height_2
import Proofs.j_invariant_hecke_relation
import Proofs.analytic_foundation_beta
import Proofs.hecke_zero_set_factorization
import Proofs.ideal_transcendence_geometry
import Proofs.ideal_zero_locus_geometry

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds

open ideal_geometry_conjectures

noncomputable section

def height_difference {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) : Set (Fin n ⊕ Fin k) :=
  {w | ∀ a : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, (MvPolynomial.X w - MvPolynomial.C a : mv_polynomial_sum_type_ring n k) ∉ p}

def ideal_comap_inl {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) : Ideal (MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) :=
  p.comap (MvPolynomial.rename (R := abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (Sum.inl : Fin n → Fin n ⊕ Fin k))

def max_nat_abs_height_diophantine_ideal_bounds {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  Finset.univ.sup fun j => (a j).natAbs

def cross_product_component {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) : ℤ :=
  a j * a' j' - a j' * a' j

def rank_preserving_extension : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p → ∀ v ∈ height_difference p, ∀ F : mv_polynomial_sum_type_ring n k, F ∉ p →
    ∃ (w : Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (G : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)), w ≠ 0 ∧
      Polynomial.aeval (MvPolynomial.X v : mv_polynomial_sum_type_ring n k) w -
          F * Polynomial.evalEval (MvPolynomial.X v) F
            (G.map (Polynomial.mapRingHom (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (mv_polynomial_sum_type_ring n k)))) ∈ p

def algebraic_zeros_property : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p → ∀ F : mv_polynomial_sum_type_ring n k, F ∉ p →
    {P | P ∈ ideal_zero_set_ideal_geometry_conjectures p ∧ MvPolynomial.aeval P F = 0}.Finite ∧
      ∀ P ∈ ideal_zero_set_ideal_geometry_conjectures p, MvPolynomial.aeval P F = 0 → ∀ v, IsAlgebraic ℚ (P v)

def dirichlet_approximation_height_diophantine_ideal_bounds : Prop :=
  ∀ (k : ℕ) (θ : Fin k → ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
      ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ)

def height_multiplicative_bound : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v → elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u * v) ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation v

def height_additive_bound : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u + v) - Real.log 2 ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation v

def weil_height_power_rule : Prop :=
  ∀ (u : ℂ) (m : ℤ), IsAlgebraic ℚ u → elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u ^ m) = |(m : ℝ)| * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u

def height_conjugate_bound : Prop :=
  ∀ u : ℂ, IsAlgebraic ℚ u → ∀ u' : ℂ, Polynomial.aeval u' (minpoly ℚ u) = 0 →
    Real.log ‖u'‖ ≤ ((minpoly ℚ u).natDegree : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u

def height_root_bound_height_diophantine_ideal_bounds : Prop :=
  ∀ f : Polynomial ℂ, f ≠ 0 → (∀ i : ℕ, IsAlgebraic ℚ (f.coeff i)) →
    ∀ α : ℂ, f.eval α = 0 →
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation α ≤ (∑ i ∈ Finset.range (f.natDegree + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (f.coeff i)) +
        Real.log (f.natDegree : ℝ)

def coefficient_height_interpolation_bound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (R : Polynomial ℂ) (B : ℝ), R.natDegree ≤ e →
    (∀ a : ℕ, a ≤ e → IsAlgebraic ℚ (R.eval (a : ℂ)) ∧ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (R.eval (a : ℂ)) ≤ B) →
      ∀ i : ℕ, IsAlgebraic ℚ (R.coeff i) ∧
        elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (R.coeff i) ≤ C * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2))

def bottom_hereditary_and : Prop := height_multiplicative_bound ∧ height_additive_bound ∧ weil_height_power_rule ∧ height_conjugate_bound ∧ height_root_bound_height_diophantine_ideal_bounds ∧ coefficient_height_interpolation_bound

def exists_bounded_monic_defining_polynomial : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (m : ℕ) (Φ : Polynomial (Polynomial ℂ)), m ≤ N ^ 4 ∧ Φ.Monic ∧
    Φ.natDegree ≤ m ∧ (∀ i : ℕ, (Φ.coeff i).natDegree ≤ m) ∧
      ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ abc_analytic_foundation.j_related_by_hecke N x y

def finrank_bound_by : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x y : ℂ), abc_analytic_foundation.j_related_by_hecke N x y → IsAlgebraic ℚ x →
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation y ≤ C * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation x + Real.log (N : ℝ) + 1)

def ideal_generation_bounds : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p → is_separating_ideal p →
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ ideal_zero_set_complex_points p, ∀ (i i' : Fin n) (N : ℕ), abc_analytic_foundation.root_coefficient_relations N (restrict_to_inl P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ height_difference p ∧
        elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40

def bounded_degree_and_evaluation_matrix : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p → ∀ v ∈ height_difference p,
    ∃ (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), 0 < C ∧ E.Finite ∧
      ∀ P ∈ ideal_zero_set_complex_points p, P ∉ E → ∀ w : Fin n ⊕ Fin k, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P w) ≤ C * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P v) + 1)

def minimal_prime_bounds : Prop :=
  ∀ (G : Polynomial (Polynomial ℂ)) (δ : ℕ),
    (∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) → (∀ i : ℕ, (G.coeff i).natDegree ≤ δ) →
      ∃ C : ℝ, ∀ φ y : ℂ, IsAlgebraic ℚ φ → Polynomial.evalEval φ y G = 0 →
        G.map (Polynomial.evalRingHom φ) ≠ 0 → elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation y ≤ (δ : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation φ + C

def main_implication_height_diophantine_ideal_bounds : Prop := bottom_hereditary_and → exists_bounded_monic_defining_polynomial → finrank_bound_by → ideal_generation_bounds ∧ bounded_degree_and_evaluation_matrix ∧ minimal_prime_bounds

def inverse_sq_list : Prop :=
  ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → (∀ m : ℕ, 0 < m → α ^ m ≠ 1) →
    1 / (50 * ((minpoly ℚ α).natDegree : ℝ) ^ 3) ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation α

def inductive_hypothesis : Prop :=
  ∀ (ζ : ℂ) (m d : ℕ), 0 < m → ζ ^ m = 1 → (minpoly ℚ ζ).natDegree ≤ d →
    orderOf ζ ≤ 2 * d ^ 2

def zero_dimensional_contradiction : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q : ℕ),
    (∀ j : Fin k, P (Sum.inr j) ≠ 0) → (∀ j : Fin k, IsAlgebraic ℚ (P (Sum.inr j))) →
      (∀ j : Fin k, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inr j)) ≤ H) → a ≠ 0 → monomial_product_ideal_geometry_conjectures a P = 1 → 1 ≤ Q →
        ∃ b : Fin k → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → b j = 0) ∧
          (∀ j, (a j).natAbs = max_nat_abs_height_diophantine_ideal_bounds a → b j ≠ 0) ∧
            elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (monomial_product_ideal_geometry_conjectures b P) ≤ (k : ℝ) * H / (Q : ℝ)

def exponential_concentration : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inr j)) ≤ H) → a ≠ 0 → monomial_product_ideal_geometry_conjectures a P = 1 → 1 ≤ Q →
          50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ c : Fin k → ℤ, c ≠ 0 ∧ monomial_product_ideal_geometry_conjectures c P = 1 ∧
              (∀ j, |c j| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → c j = 0) ∧
                (∀ j, (a j).natAbs = max_nat_abs_height_diophantine_ideal_bounds a → c j ≠ 0)

def linear_dependence_cofactor_decomposition_height_diophantine_ideal_bounds : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ), (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
    LinearIndependent ℤ ![a, a'] → monomial_product_ideal_geometry_conjectures a P = 1 → monomial_product_ideal_geometry_conjectures a' P = 1 →
      ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ cross_product_component a a' j j' ≠ 0 ∧
        (∀ l l' : Fin k, |cross_product_component a a' l l'| ≤ |cross_product_component a a' j j'|) ∧
          c j = cross_product_component a a' j j' ∧ c j' = 0 ∧ c' j = 0 ∧ c' j' = cross_product_component a a' j j' ∧
            (∀ l, |c l| ≤ |cross_product_component a a' j j'|) ∧ (∀ l, |c' l| ≤ |cross_product_component a a' j j'|) ∧
              monomial_product_ideal_geometry_conjectures c P = 1 ∧ monomial_product_ideal_geometry_conjectures c' P = 1

def bounded_coefficient_existence_height_diophantine_ideal_bounds : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inr j)) ≤ H) → LinearIndependent ℤ ![a, a'] →
          monomial_product_ideal_geometry_conjectures a P = 1 → monomial_product_ideal_geometry_conjectures a' P = 1 → 1 ≤ Q → 50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ c j ≠ 0 ∧ c j' = 0 ∧ c' j = 0 ∧
              c' j' ≠ 0 ∧ (∀ l, |c l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧
                (∀ l, |c' l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ monomial_product_ideal_geometry_conjectures c P = 1 ∧ monomial_product_ideal_geometry_conjectures c' P = 1

def main_conjunction_case1 : Prop := inverse_sq_list → inductive_hypothesis → zero_dimensional_contradiction → linear_dependence_cofactor_decomposition_height_diophantine_ideal_bounds → exponential_concentration ∧ bounded_coefficient_existence_height_diophantine_ideal_bounds

def prime_ideal_dim_one : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p → (∃ i : Fin n, Sum.inl i ∈ height_difference p) →
    (ideal_comap_inl p).IsPrime ∧ ringKrullDim (MvPolynomial (Fin n) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ⧸ ideal_comap_inl p) = 1

def ideal_radical_property : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_separating_ideal p → abc_analytic_foundation.generic_j_and_hecke_condition (ideal_comap_inl p)

def polynomial_membership : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), ∀ P ∈ ideal_zero_set_ideal_geometry_conjectures p, restrict_to_inl P ∈ abc_analytic_foundation.complex_affine_variety (ideal_comap_inl p)

def fiber_finiteness_height_diophantine_ideal_bounds : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p → (∃ i : Fin n, Sum.inl i ∈ height_difference p) →
    ∀ x : Fin n → ℂ, {P | P ∈ ideal_zero_set_ideal_geometry_conjectures p ∧ restrict_to_inl P = x}.Finite

def empty_set_no_variable_height_diophantine_ideal_bounds : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_separating_ideal p → (∀ i : Fin n, Sum.inl i ∉ height_difference p) → bad_pair_set p = ∅

def main_implication_case1 : Prop :=
  abc_analytic_foundation.small_leading_coefficient → prime_ideal_dim_one → ideal_radical_property → polynomial_membership → fiber_finiteness_height_diophantine_ideal_bounds → empty_set_no_variable_height_diophantine_ideal_bounds → ideal_geometry_conjectures.universal_condition

def rank_extension_implies_prime_dim_one : Prop := rank_preserving_extension → prime_ideal_dim_one

def dirichlet_implies_small_exponent_vector : Prop := dirichlet_approximation_height_diophantine_ideal_bounds → zero_dimensional_contradiction

def main_conjunction_case2 : Prop := inverse_sq_list → inductive_hypothesis → dirichlet_approximation_height_diophantine_ideal_bounds → linear_dependence_cofactor_decomposition_height_diophantine_ideal_bounds → zero_dimensional_contradiction ∧ exponential_concentration ∧ bounded_coefficient_existence_height_diophantine_ideal_bounds

def main_implication_case2 : Prop := abc_analytic_foundation.small_leading_coefficient → rank_preserving_extension → ideal_radical_property → fiber_finiteness_height_diophantine_ideal_bounds → empty_set_no_variable_height_diophantine_ideal_bounds → ideal_geometry_conjectures.universal_condition

theorem polynomial_membership_holds : polynomial_membership := by
  intro n k p P hP
  have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
  show ∀ F ∈ ideal_comap_inl p, MvPolynomial.aeval (restrict_to_inl P) F = 0
  intro F hF
  have h := hP' _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.aeval_rename] at h
  exact h

example : IsAlgClosed abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic := inferInstance

theorem antisymmetry_height_diophantine_ideal_bounds {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) :
    cross_product_component a a' j' j = - cross_product_component a a' j j' := by
  unfold cross_product_component; ring

theorem natAbs_bounded_by_max {k : ℕ} (a : Fin k → ℤ) (j : Fin k) : (a j).natAbs ≤ max_nat_abs_height_diophantine_ideal_bounds a :=
  Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)

theorem quotient_ideal_is_prime {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (hp : is_admissible_prime p) : (ideal_comap_inl p).IsPrime := by
  have : p.IsPrime := hp.1
  unfold ideal_comap_inl
  exact Ideal.comap_isPrime _ _

theorem dirichlet_trivial_empty (θ : Fin 0 → ℝ) (Q : ℕ) :
    ∃ (u : ℕ) (b : Fin 0 → ℤ), 1 ≤ u ∧ u ≤ Q ^ 0 ∧
      ∀ j : Fin 0, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) :=
  ⟨1, fun j => j.elim0, le_rfl, by rw [pow_zero], fun j => j.elim0⟩

theorem case1_to_case2_via_prime_dim (h : main_implication_case1) (hc : rank_extension_implies_prime_dim_one) : main_implication_case2 :=
  fun h_bound_43 twisted_period_cond h_contradiction_2 hF hC => h h_bound_43 (hc twisted_period_cond) h_contradiction_2 polynomial_membership_holds hF hC

theorem main_conjunction_case2_from_case1 (h : main_conjunction_case1) (h3 : dirichlet_implies_small_exponent_vector) : main_conjunction_case2 :=
  fun h1 h2 hD h4 => ⟨h3 hD, (h h1 h2 (h3 hD) h4).1, (h h1 h2 (h3 hD) h4).2⟩

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds
