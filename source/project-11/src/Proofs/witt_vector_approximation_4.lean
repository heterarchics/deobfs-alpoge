import Proofs.witt_vector_jacobian_3

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open Fintype (card)

def zero_index_embedding {ι : Type} (m : ℕ) (i : ι) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def successor_index_embedding {ι : Type} (m : ℕ) (v : ι × Fin m) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def multivariate_poly_lift (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m) : number_field_height_closure.witt_polynomial_ring K (m + 1)
        ι :=
  ∑ b ∈ q.support, rename (fun i => zero_index_embedding m (e.symm i)) (q.coeff b) *
    (∏ i, X (zero_index_embedding m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (number_field_height_closure.modified_weight p i)
        b)) *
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

def weighted_sum_operator (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m) (q :
        number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m) :
    number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (number_field_height_closure.modified_weight p
      i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (number_field_height_closure.secondary_exponent p) b)) * ∏ v ∈ b.support, η v ^ b v

def numerical_bound_hypothesis_number_field_approximation_and_witt_vectors_2 : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def main_existence_statement_witt_vector_approximation_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), witt_vector_frobenius_compatibility p K → counting_inequality_witt_vector_approximation_2 →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) (number_field_height_closure.secondary_exponent p v) (η v) ∧ ∀ b, ((η v).coeff
      b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * number_field_height_closure.secondary_exponent p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈
      support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ (l + 10 * n + 10) * p ^ m)
        ∧
    mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, mv_polynomial_weight_bounded (number_field_height_closure.modified_weight p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs)
        * p ^ m)
      (number_field_height_closure.frobenius_lift_algebra_endomorphism p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (weighted_sum_operator p K D (W * p ^ m) (witt_jacobian_determinant_constant_coeff (p := p) (variable_substitution_map_witt_vector_approximation_2 e ρ)) η
          q).coeff b = 0

def support_weight_bound_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ D * p ^ m) →
    ∀ a ∈ (multivariate_poly_lift p K e m D q).support, ∀ l, level_weight p a l ≤ (D + 1) * p ^ m

def nonzero_preservation_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ D * p ^ m) → q ≠ 0 →
      multivariate_poly_lift p K e m D q ≠ 0

def evaluation_vanishing_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : witt_vector_family p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (Matrix.of fun i j => pderiv j (variable_substitution_map_witt_vector_approximation_2 e ρ i)).det).coeff
      0 ^ (2 * number_field_height_closure.secondary_exponent p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval
          fun l => (x l).coeff 0).toRingHom
        (fun v' => (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (variable_substitution_map_witt_vector_approximation_2 e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ D * p ^ (2 ^ l)) → mv_polynomial_weight_bounded
      (number_field_height_closure.secondary_exponent p) w q →
  (∀ b, (∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (weighted_sum_operator p K D w (witt_jacobian_determinant_constant_coeff (p := p) (variable_substitution_map_witt_vector_approximation_2 e ρ)) η q).coeff b = 0) →
  jacobian_membership_condition p (2 ^ l) K ρ (card ν * (l - y - 4)) (multivariate_poly_lift p K e (2 ^ l) D q)

def main_inductive_bound_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  number_field_height_closure.base_submodule_relation p K ∧ number_field_height_closure.inductive_submodule_relation p K ∧ number_field_height_closure.general_submodule_relation p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ D * p ^ m) → mv_polynomial_weight_bounded
      (number_field_height_closure.secondary_exponent p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, mv_polynomial_weight_bounded (number_field_height_closure.modified_weight p i₀) ((l + 10 * card ι + 10 + ∑ i, (e'
      i).natAbs) * p ^ m)
      (number_field_height_closure.frobenius_lift_algebra_endomorphism p _ m e' i₀ q)) →
  ∀ e' ε N, kappa_component_bounds p D W e' ε N →
    teichmuller_lift_identity_witt_vector_approximation_2 p m K (multivariate_poly_lift p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def main_theorem_implication_chain_number_field_approximation_and_witt_vectors : Prop := main_existence_statement_witt_vector_approximation_2 → support_weight_bound_prop → nonzero_preservation_prop →
  evaluation_vanishing_prop → main_inductive_bound_prop → conditional_main_implication_witt_vector_approximation_2

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
