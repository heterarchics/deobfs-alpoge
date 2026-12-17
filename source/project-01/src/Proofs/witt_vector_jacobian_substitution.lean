module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.height_bound_implications.bounded_pole_structure bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence bounded_height_framework_2.V.primcodable_structure
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open Fintype (card)

def embed_index_gaussian_theta_transformations {ι : Type} (m : ℕ) (i : ι) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def successor_index_embedding {ι : Type} (m : ℕ) (v : ι × Fin m) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def frobenius_lift_polynomial (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) : local_chart_data_theta_series_lie_algebra K (m + 1) ι :=
  ∑ b ∈ q.support, rename (fun i => embed_index_gaussian_theta_transformations m (e.symm i)) (q.coeff b) *
    (∏ i, X (embed_index_gaussian_theta_transformations m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b)) *
    ∏ v ∈ b.support, X (successor_index_embedding m (e.symm v.1, v.2)) ^ b v

def support_restricted_submodule_number_field_approximation_and_witt_vectors (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def witt_vector_variable_substitution {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def witt_jacobian_determinant_constant_coeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def auxiliary_weighted_sum_operator (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) :
    poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b)) * ∏ v ∈ b.support, η v ^ b v

def numerical_bound_hypothesis_number_field_approximation_and_witt_vectors_2 : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def main_existence_statement_number_field_approximation_and_witt_vectors_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), variable_substitution_properties p K → wit_pigeonhole_existence →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    poly_ring_galois_valuation_descent (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (degree_weight_witt_verschiebung_filtration p v) (η v) ∧ ∀ b, ((η v).coeff b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * degree_weight_witt_verschiebung_filtration p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ (l + 10 * n + 10) * p ^ m) ∧
    mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, mv_polynomial_weight_bounded (weight_exponent p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (weight_exponent p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (auxiliary_weighted_sum_operator p K D (W * p ^ m) (witt_jacobian_determinant_constant_coeff (p := p) (witt_vector_variable_substitution e ρ)) η q).coeff b = 0

def coefficient_degree_bound_number_field_approximation_and_witt_vectors : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ m) →
    ∀ a ∈ (frobenius_lift_polynomial p K e m D q).support, ∀ l, iterated_power_tower_bounded_height_finiteness p a l ≤ (D + 1) * p ^ m

def nonvanishing_under_weight_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ m) → q ≠ 0 → frobenius_lift_polynomial p K e m D q ≠ 0

def evaluation_vanishing_implies_resultant_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) → poly_ring_galois_valuation_descent (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : valuation_ring_structure p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (witt_eval_hom_witt_vector_polynomial_idioms p K x (Matrix.of fun i j => pderiv j (witt_vector_variable_substitution e ρ i)).det).coeff 0 ^ (2 * degree_weight_witt_verschiebung_filtration p v) *
      (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (witt_eval_hom_witt_vector_polynomial_idioms p K x (witt_vector_variable_substitution e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : poly_ring_galois_valuation_descent (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ (2 ^ l)) → mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) w q →
  (∀ b, (∃ i, Finsupp.weight (weight_exponent p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (auxiliary_weighted_sum_operator p K D w (witt_jacobian_determinant_constant_coeff (p := p) (witt_vector_variable_substitution e ρ)) η q).coeff b = 0) →
  wit_jacobian_span_condition p (2 ^ l) K ρ (card ν * (l - y - 4)) (frobenius_lift_polynomial p K e (2 ^ l) D q)

def iterative_bound_propagation_number_field_approximation_and_witt_vectors : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  base_case_coefficient_bound_witt_coefficient_bounds p K ∧ witt_filtration_ideal_membership p K ∧ final_coefficient_bound p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W → (∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ m) → mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, mv_polynomial_weight_bounded (weight_exponent p i₀) ((l + 10 * card ι + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p _ m e' i₀ q)) →
  ∀ e' ε N, has_int_sieve_bilinear_intersection_axioms_2 p D W e' ε N →
    wit_teichmuller_approximation p m K (frobenius_lift_polynomial p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def main_theorem_implication_chain_number_field_approximation_and_witt_vectors : Prop := main_existence_statement_number_field_approximation_and_witt_vectors_2 → coefficient_degree_bound_number_field_approximation_and_witt_vectors → nonvanishing_under_weight_bound →
  evaluation_vanishing_implies_resultant_bound → iterative_bound_propagation_number_field_approximation_and_witt_vectors → main_implication_chain_2_number_field_approximation_and_witt_vectors

end bounded_height_framework_2.V.four_distinct_indices
