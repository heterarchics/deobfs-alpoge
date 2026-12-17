import Proofs.witt_vector_weight_bounds_3
import Proofs.root_height_complexity_bound
import Proofs.poly_system_height_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions IsDedekindDomain
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open D (uniform_degree_two witt_vector_constant_coeff bound_scaled_by_degree)

section
variable {R : Type} [CommRing R]
structure weighted_shape_condition (a N : ℕ) (G : R[X][X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  wt : ∀ i, (G.coeff i).natDegree ≤ a * (N - i)
def poly_resultant (G H : R[X][X]) : R[X] := Algebra.norm R[X] (AdjoinRoot.mk G H)
def weighted_homogenization_irreducibility_height_bounds (a N : ℕ) (G : R[X][X]) : MvPolynomial (Fin 3) R :=
  G.sum fun i c => c.sum fun j k => MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
    MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j))
def density_x (a N : ℕ) (G : R[X][X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![MvPolynomial.rename ![(0 : Fin 5), 1, 2] (weighted_homogenization_irreducibility_height_bounds a N G),
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure atlas_data_structure {K : Type} [Field K] (a N l : ℕ) (G : K[X][X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  shape : weighted_shape_condition a N G
  ne : poly_resultant G (derivative G) ≠ 0
  R : ∀ h : K[X], h ∣ poly_resultant G (derivative G) → h ∣ poly_resultant G ((l : K[X][X]) * derivative G - D.coeff_derivative_sum G) →
    h.natDegree + N < (poly_resultant G (derivative G)).natDegree

def spectral_decomposition_core (a N : ℕ) : ℕ := 16 * a * N ^ 2
def bound_intermediate (a N : ℕ) : ℕ := spectral_decomposition_core a N * (a * N * (N - 1) + a + 2) + 2 * a * (N - 1)
def upper_degree_bound (a N : ℕ) : ℕ := spectral_decomposition_core a N * (a * N * (N - 1)) + bound_intermediate a N
def coarse_degree_bound (a N : ℕ) : ℕ := 300 * a ^ 2 * N ^ 5
def wt (a N : ℕ) : Fin 5 → ℝ := ![1, a, 1 / (2 * N), 1, 1]

def witt_vector_nonvanishing_condition (a N p : ℕ) [Fact p.Prime] (G : (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))[X][X]) (m0 : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (ζ : Fin 5 → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : Prop :=
  ∃ P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (coarse_degree_bound a N) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (wt a N) (upper_degree_bound a N) ∧
    P ∈ (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.X 0) ^ (upper_degree_bound a N + 1)} ⊔
        evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (coarse_degree_bound a N)
          (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (density_x a N G m0 q))) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (coarse_degree_bound a N) ∧
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two ζ P ≠ 0

structure good_function_structure_probabilistic_independence_bounds (a N l p : ℕ) [Fact p.Prime] (G : (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))[X][X]) (m0 : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (ζ : Fin 5 → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : Prop where
  shape : weighted_shape_condition a N G
  data : atlas_data_structure a N l (G.map (mapRingHom witt_vector_constant_coeff))
  irreducible_of_monic_mod_maximal : Irreducible (G.map (mapRingHom (witt_vector_constant_coeff (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))))
  abbrev_polynomial_in_X : (poly_resultant (G.map (mapRingHom witt_vector_constant_coeff)) (derivative (G.map (mapRingHom witt_vector_constant_coeff)))).eval
    (witt_vector_constant_coeff (ζ 0) / witt_vector_constant_coeff (ζ 2) ^ (2 * N)) ≠ 0
  x0 : witt_vector_constant_coeff (ζ 0) ≠ 0
  kronecker_delta_index : witt_vector_constant_coeff (ζ 2) ≠ 0
  m0' : witt_vector_constant_coeff m0 ≠ 0
  rel : ∀ q, MvPolynomial.eval ζ (density_x a N G m0 q) = 0

def witt_vector_main_hypothesis : Prop := ∀ (a N l p : ℕ) [Fact p.Prime], coarse_degree_bound a N < p →
  ∀ (G : (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))[X][X]) (m0 : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ζ : Fin 5 → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
    good_function_structure_probabilistic_independence_bounds a N l p G m0 ζ → witt_vector_nonvanishing_condition a N p G m0 ζ

def sum_of_coefficient_valuations {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ := ∑ i ∈ G.support, D.height_of_univariate_polynomial (G.coeff i)

def galois_prime_series_summability : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F), Module.finrank ℚ F = d → atlas_data_structure a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → D.eval_polynomial_at_pair G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    diophantine_approximation_height_bounds.ht t ≤ (30 * a * N ^ 2 * d : ℝ) ^ (17 * 10 ^ 7 * d) *
        (1 + sum_of_coefficient_valuations G + Real.log (l + 1) + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
      (30 * a * N ^ 2 * d : ℝ) ^ (31 * 10 ^ 14 * d)
def implies_height_bound_irreducibility_height_bounds : Prop := witt_vector_main_hypothesis → galois_prime_series_summability

end bounded_height_framework.irreducibility_height_bounds
