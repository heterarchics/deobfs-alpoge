import Proofs.witt_vector_approximation

section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure bounded_height_framework.height_bound_implications.subalgebra_extension_existence bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open Fintype (card)

def zero_index_embedding {ι : Type} (m : ℕ) (i : ι) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def successor_index_embedding {ι : Type} (m : ℕ) (v : ι × Fin m) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def frobenius_lift_polynomial (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin n) K) n m) : witt_mv_polynomial K (m + 1) ι :=
  ∑ b ∈ q.support, rename (fun i => zero_index_embedding m (e.symm i)) (q.coeff b) *
    (∏ i, X (zero_index_embedding m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b)) *
    ∏ v ∈ b.support, X (successor_index_embedding m (e.symm v.1, v.2)) ^ b v

def support_restricted_submodule_number_field_approximation_and_witt_vectors (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def variable_substitution_map_witt_vector_approximation_2 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def witt_jacobian_determinant_constant_coeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def auxiliary_weighted_sum_operator (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin n) K) n m) (q : mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin n) K) n m) :
    mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b)) * ∏ v ∈ b.support, η v ^ b v

def numerical_bound_hypothesis_number_field_approximation_and_witt_vectors_2 : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def axiom_auxiliary_construction : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), polynomial_transformation_properties p K → counting_bound_statement_number_field_approximation_and_witt_vectors →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (degree_weight_witt_verschiebung_filtration p v) (η v) ∧ ∀ b, ((η v).coeff b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * degree_weight_witt_verschiebung_filtration p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ (l + 10 * n + 10) * p ^ m) ∧
    mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, mv_polynomial_weight_bounded (weight_exponent p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (frobenius_like_endomorphism_witt_verschiebung_filtration_3 p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (weight_exponent p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (auxiliary_weighted_sum_operator p K D (W * p ^ m) (witt_jacobian_determinant_constant_coeff (p := p) (variable_substitution_map_witt_vector_approximation_2 e ρ)) η
          q).coeff b = 0

def coefficient_weight_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ m) →
    ∀ a ∈ (frobenius_lift_polynomial p K e m D q).support, ∀ l, level_weight p a l ≤ (D + 1) * p ^ m

def nonvanishing_under_weight_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ m) → q ≠ 0 → frobenius_lift_polynomial p K e m D q ≠ 0

def vanishing_implies_rank_bound_number_field_approximation_and_witt_vectors_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : tree_lift_data p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (witt_vector_eval_hom p K x (Matrix.of fun i j => pderiv j (variable_substitution_map_witt_vector_approximation_2 e ρ i)).det).coeff
        0 ^ (2 * degree_weight_witt_verschiebung_filtration p v) *
      (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (witt_vector_eval_hom p K x (variable_substitution_map_witt_vector_approximation_2 e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ (2 ^ l)) → mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) w q →
  (∀ b, (∃ i, Finsupp.weight (weight_exponent p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (auxiliary_weighted_sum_operator p K D w (witt_jacobian_determinant_constant_coeff (p := p) (variable_substitution_map_witt_vector_approximation_2 e ρ)) η q).coeff b = 0) →
  ideal_membership_condition_number_field_approximation_and_witt_vectors p (2 ^ l) K ρ (card ν * (l - y - 4)) (frobenius_lift_polynomial p K e (2 ^ l) D q)

def derivative_shift_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  base_case_congruence p K ∧ inductive_step_congruence p K ∧ full_congruence_with_exponents p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ m) → mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, mv_polynomial_weight_bounded (weight_exponent p i₀) ((l + 10 * card ι + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (frobenius_like_endomorphism_witt_verschiebung_filtration_3 p _ m e' i₀ q)) →
  ∀ e' ε N, has_int_sieve_bilinear_intersection_axioms_3 p D W e' ε N →
    teichmuller_expansion_property p m K (frobenius_lift_polynomial p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def main_theorem_implication_chain_number_field_approximation_and_witt_vectors : Prop := axiom_auxiliary_construction → coefficient_weight_bound → nonvanishing_under_weight_bound →
  vanishing_implies_rank_bound_number_field_approximation_and_witt_vectors_2 → derivative_shift_bound → main_implication_chain_number_field_approximation_and_witt_vectors_4

end bounded_height_framework.V.four_distinct_indices

end

end

section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.height_bound_implications.Core (witt_vector_truncation_agreement_core_diophantine_approximation)

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def witt_vector_coeff_extraction_number_field_approximation_and_witt_vectors (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : witt_mv_polynomial K (m + 1) ι :=
  (witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def witt_eval_coeff (x : tree_lift_data p ι Ω) (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def witt_aeval_substitution (T : Finset ι) (x : tree_lift_data p ι Ω) :
    witt_mv_polynomial K (m + 1) ι →ₐ[K] MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (witt_eval_coeff (m := m) x v) else X v
end Defs

def derivative_power_identity : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : tree_lift_data p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (witt_vector_coeff_extraction_number_field_approximation_and_witt_vectors (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def ideal_membership_transfer_number_field_approximation_and_witt_vectors : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : tree_lift_data p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (witt_mv_polynomial K (m + 1) ι)) (f : witt_mv_polynomial K (m + 1) ι) (s : MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) Ω),
    eval (witt_eval_coeff x) s ≠ 0 →
    s * witt_aeval_substitution T x f ∈ Ideal.span (witt_aeval_substitution T x '' G) →
    ∃ s' : witt_mv_polynomial K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def main_implication_chain_number_field_approximation_and_witt_vectors_3 : Prop := derivative_power_identity → ideal_membership_transfer_number_field_approximation_and_witt_vectors → implication_to_number_field_approximation_and_witt_vectors_3

end bounded_height_framework.V.four_distinct_indices

end

end
