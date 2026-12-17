module
public import Proofs.frobenius_weighted_homogeneity
public import Proofs.saturation_derivation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation

section holds
variable {A : Type*} [CommRing A] {T : Polynomial A →+ Polynomial A}

theorem iterate_operator_as_derivative_power {p : ℕ} {c : A}
    (h_cd_positive : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) (n : ℕ) (f : Polynomial A) :
    T^[p * n] f = Polynomial.C (c ^ n) * Polynomial.derivative^[n] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, h_cd_positive, ih, Polynomial.iterate_derivative_C_mul,
      Function.iterate_succ_apply, pow_succ, Polynomial.C_mul, mul_assoc]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem iterate_powers_linear_independent (h : derivation_on_polynomial_ring T) {c : A} (hc : c ≠ 0)
    (h_cd_positive : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra not_indep_x
  obtain ⟨m, hm, boolean_component_weight⟩ := dependent_vector_in_saturation_of_earlier_span (fun i => T^[i] f) not_indep_x
  refine absurd (independent_count_bound_by_saturation_span (v := fun i : Fin m => T^[i] f) (iterated_derivatives_linear_independent hf hp) fun i => ?_)
    (not_le.2 hm)
  refine saturation_closes_under_scaling (pow_ne_zero (i : ℕ) hc) ?_
  rw [Polynomial.smul_eq_C_mul, ← iterate_operator_as_derivative_power h_cd_positive]
  exact iterates_in_saturation_of_span T h.smul boolean_component_weight _

theorem iterate_powers_coefficient_matrix_nonsingular (h : derivation_on_polynomial_ring T) {c : A} (hc : c ≠ 0)
    (h_cd_positive : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, h_vec_mul_zero_2⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1
    (iterate_powers_linear_independent h hc h_cd_positive hf hp) g ?_))
  rw [linear_combination_coefficient_matrix_decomposition fun i => h.degree_preserving_map_iterate_nat_degree_le f i, h_vec_mul_zero_2]
  simp

end holds

section modified_derivative_sequence
variable (p : ℕ) [Fact p.Prime]

theorem frobenius_on_constant_weighted_homogeneity_frobenius_approximation (b : ℕ) (q : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) : twisted_derivative_operator p b (Polynomial.C q) = Polynomial.C (MvPolynomial.pderiv 0 q) := by
  simp [twisted_derivative_operator, Polynomial.sum_C_index]

theorem frobenius_on_X (b : ℕ) :
    twisted_derivative_operator p b Polynomial.X = Polynomial.C (-(MvPolynomial.C (b : base_ring_p p) * MvPolynomial.X 1 ^ p * MvPolynomial.X 0 ^ (p - 1))) := by
  simp [twisted_derivative_operator, Polynomial.sum_X_index]

def frobenius_add_monoid_hom (h_lev_derivation : lev_and_derivation) (b : ℕ) : poly_over_mv_poly p →+ poly_over_mv_poly p :=
  AddMonoidHom.mk' (twisted_derivative_operator p b) fun f g => (h_lev_derivation p 0 b 0 f g).2.2.2

theorem frobenius_is_ring_hom (h_lev_derivation : lev_and_derivation) (b : ℕ) : derivation_on_polynomial_ring (frobenius_add_monoid_hom p h_lev_derivation b) where
  mul f g := by
    change twisted_derivative_operator p b (f * g) = f * twisted_derivative_operator p b g + g * twisted_derivative_operator p b f
    rw [(h_lev_derivation p 0 b 0 f g).2.2.1]
    ring
  const q := ⟨_, frobenius_on_constant_weighted_homogeneity_frobenius_approximation p b q⟩
  var := ⟨_, frobenius_on_X p b⟩

end modified_derivative_sequence

theorem frobenius_composition_determinant_nonzero (frobenius_semilinear : iterate_frobenius_2) (h_lev_derivation : lev_and_derivation) : determinant_nonzero_weighted_homogeneity_frobenius_approximation := by
  intro p _ b T Q corollary_Q uniform_height_bound_for_large_k hQ hT h_cd_positive
  subst hT
  haveI : CharP (base_ring_p p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (base_ring_p p)).injective p
  haveI : CharP (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) p := charP_of_injective_algebraMap (algebraMap (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)).injective p
  have hb : (b : base_ring_p p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (base_ring_p p) p]
    exact fun h => absurd (Nat.le_of_dvd corollary_Q h) (not_le.2 uniform_height_bound_for_large_k)
  have hc : (MvPolynomial.C (b : base_ring_p p) * MvPolynomial.X 1 ^ p : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, MvPolynomial.C_eq_zero]) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  exact iterate_powers_coefficient_matrix_nonsingular (frobenius_is_ring_hom p h_lev_derivation b) hc (frobenius_semilinear p b) hQ h_cd_positive

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
