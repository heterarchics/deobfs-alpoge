module
public import Proofs.witt_vector_diophantine_approx

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable (p : ℕ)

def pair_to_fin2 (i j : Fin 2) : tree_node_tree_pullback_submodule uniform_degree_two := ⟨(i, (j : ℕ)), j.isLt⟩

def frobenius_defect_divided (Φ : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ (expand p Φ - Φ ^ p).support, monomial m ((expand p Φ - Φ ^ p).coeff m / (p : ℤ))

def binomial_gap_polynomial (a b : ℕ) (x : Fin 2 → ℤ) : MvPolynomial (Fin 2) ℤ := C (x 1 ^ a) * X 0 ^ b - C (x 0 ^ b) * X 1 ^ a

def padic_definable_families (a b w : ℕ) : ℕ := ((Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q => a * q.1 + b * q.2 = w).card

variable [Fact p.Prime]

abbrev base_ring_p : Type := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
abbrev mv_poly_ring_weighted_homogeneity_frobenius_approximation : Type := MvPolynomial (Fin 2) (base_ring_p p)
abbrev poly_over_mv_poly : Type := Polynomial (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)

def reduce_phi_mod_p (Φ : MvPolynomial (Fin 2) ℤ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p := map (Int.castRingHom (base_ring_p p)) Φ

def reduce_frobenius_defect (Φ : MvPolynomial (Fin 2) ℤ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p := map (Int.castRingHom (base_ring_p p)) (frobenius_defect_divided p Φ)

def algebraic_integer_discriminant_bounds (a b : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  Squarefree (reduce_phi_mod_p p Φ) ∧ ((a = 1 ∧ b = 1) ∨ (¬ (X 0 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ∣ reduce_phi_mod_p p Φ ∧ ¬ (X 1 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ∣ reduce_phi_mod_p p Φ))

def lo : mv_poly_ring_weighted_homogeneity_frobenius_approximation p →ₐ[base_ring_p p] computable_with_exp_bound (base_ring_p p) uniform_degree_two := rename fun i => pair_to_fin2 i 0

def artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation (a b : ℕ) : computable_with_exp_bound (base_ring_p p) uniform_degree_two :=
  C (b : base_ring_p p) * X (pair_to_fin2 1 0) ^ p * X (pair_to_fin2 0 1) - C (a : base_ring_p p) * X (pair_to_fin2 0 0) ^ p * X (pair_to_fin2 1 1)

def pair_shift (a b : ℕ) : poly_over_mv_poly p →+* computable_with_exp_bound (base_ring_p p) uniform_degree_two := Polynomial.eval₂RingHom (lo p).toRingHom (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation p a b)

def specialized_evaluation_weighted_homogeneity_frobenius_approximation (a b : ℕ) (x : Fin 2 → ℤ) (f : poly_over_mv_poly p) : base_ring_p p := ev (base_ring_p p) uniform_degree_two (int_to_witt_vector p (base_ring_p p) x) (pair_shift p a b f)

def twisted_derivative_operator (b : ℕ) (f : poly_over_mv_poly p) : poly_over_mv_poly p :=
  f.sum (fun j q => Polynomial.monomial j (pderiv 0 q)) -
    Polynomial.C (C (b : base_ring_p p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f

def auxiliary_poly_b (b : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : poly_over_mv_poly p :=
  Polynomial.C (pderiv 0 (reduce_phi_mod_p p Ψ) ^ p) * Polynomial.X + Polynomial.C (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Ψ)

def auxiliary_poly_a (a : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : poly_over_mv_poly p :=
  -(Polynomial.C (pderiv 1 (reduce_phi_mod_p p Ψ) ^ p) * Polynomial.X) + Polynomial.C (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Ψ)

def computably_presentable_predicate_closure (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p :=
  C (algebraMap (ZMod p) (base_ring_p p) l) * pderiv 0 (reduce_phi_mod_p p Ψ) + C (algebraMap (ZMod p) (base_ring_p p) m) * pderiv 1 (reduce_phi_mod_p p Ψ)

def weighted_difference_poly (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : poly_over_mv_poly p :=
  Polynomial.C (C (algebraMap (ZMod p) (base_ring_p p) l)) * auxiliary_poly_b p b Ψ - Polynomial.C (C (algebraMap (ZMod p) (base_ring_p p) m)) * auxiliary_poly_a p a Ψ

def weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation (a b E : ℕ) (f : poly_over_mv_poly p) : Prop :=
  ∀ j, (f.coeff j).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (E - p * (a + b) * j) ∧
    (E < p * (a + b) * j → f.coeff j = 0)

def coprime_factorization_condition (a b : ℕ) (h : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (om : poly_over_mv_poly p) (r : ℕ) (Q : poly_over_mv_poly p) : Prop :=
  ∃ (s : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (w n : ℕ) (c : ℕ → mv_poly_ring_weighted_homogeneity_frobenius_approximation p), s.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w ∧ IsRelPrime s h ∧
    (∀ j, h ^ (r - p * j) ∣ c j) ∧ Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j

def good_om_condition (a b : ℕ) (h : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (om : poly_over_mv_poly p) : Prop :=
  ∃ (u v g : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (w : ℕ), om = Polynomial.C u * Polynomial.X + Polynomial.C v ∧
    u.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w ∧ IsRelPrime u h ∧ twisted_derivative_operator p b om = Polynomial.C (h ^ (p - 1) * g)

def iteration_coefficient_matrix (b T : ℕ) (Q : poly_over_mv_poly p) : Matrix (Fin (T + 1)) (Fin (T + 1)) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := fun k j => ((twisted_derivative_operator p b)^[k] Q).coeff j

end

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
