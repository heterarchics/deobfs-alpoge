import Proofs.witt_vector_filtration_4
import Proofs.tower_diophantine_bound

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom perturbed_point)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]
def index (Γ : ℕ) (I : grid_index_type fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v => p ^ v.1.2 * (Γ - 2 * v.1.2)) I
def edge_point [Fintype κ] (x : tree_lift_data p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : witt_mv_polynomial K (m + 1) ι) :
    computable_with_exp_bound S fun _ : κ => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) + ∑ k,
      WittVector.map C (ν l k) * teichm_ller_lift p (fun _ : κ => m + 1) S k) Q
def main_arithmetic_geometry_results (Γ θ : ℕ) (x : tree_lift_data p ι S) (Q : witt_mv_polynomial K (m + 1) ι) (𝔅 : Submodule K S) : Prop :=
  ∀ I, index p m Γ I < θ * p ^ m → (shift p m x Q).coeff I ∈ 𝔅
def invertible_with_weight_bound (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (c : ℕ)
    (a : WittVector p S) : Prop :=
  coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c a ∧ ∃ a', a * a' = 1 ∧ coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c a'
def support_bound_condition (B T : ℕ) (Q : witt_mv_polynomial K (m + 1) ι) : Prop := ∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
  ∀ I ∈ (edge_point p m (teichm_ller_lift p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q).support,
    level_weight p I () ≤ T * p ^ m
def auxiliary_coefficient_divisibility_condition {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ k : ℕ)
    (Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E ≤ k, (witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (jacobian_matrix_outside_set ρ)).coeff
      0 ^ (E * p ^ m) * Q ∈
    perturbed_point p K (m + 1) θ k (fun i => witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * weight_le_submodule_graded_ideal_witt_constructions_2
        p _ K 1 k
end Defs

def witt_vector_weighted_frobenius : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ]
    [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y B : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → B ≤ 2 ^ l → y + 4 ≤ l →
  (g + 1) * (3 * l + δ + 10 * g + 30) ≤ 2 ^ y →
    ∃ Q, good_polynomial_number_field_approximation_and_witt_vectors p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10))
        (card ν * (l - y - 4)) Q ∧
      auxiliary_coefficient_divisibility_condition p (2 ^ l) ρ (card ν * (l - y - 4))
          (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) Q ∧
      support_bound_condition p (2 ^ l) B (l + g * (10 * g + 15 + y)) Q

def linear_map_laurent_valuation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ : ℕ) (K κ μ : Type) [Field K] [CharP K p]
    [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ], 2 * m ≤ Γ → ∃ M : (grid_index_type fun _ : κ => m + 1) →
      (grid_index_type fun _ : μ => m + 1) → witt_mv_polynomial K (m + 1) (κ × μ),
    (∀ I' I, ∀ b ∈ (M I' I).support, (∀ i, ∑ k, level_weight p b (i, k) = level_weight p I' i) ∧
        (∀ k, ∑ i, level_weight p b (i, k) = level_weight p I k) ∧
      index p m Γ I' + 2 * Finsupp.weight (fun v => v.1.2 * p ^ v.1.2) b ≤ index p m Γ I) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (a : Matrix κ μ (WittVector p S))
        (I : grid_index_type fun _ : μ => m + 1),
      (∀ (ι : Type) (x : tree_lift_data p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : witt_mv_polynomial K (m + 1) ι),
        (edge_point p m x (ν * a) Q).coeff I =
          ∑ I' ∈ (edge_point p m x ν Q).support,
              (edge_point p m x ν Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)) ∧
      ∀ (x : tree_lift_data p κ S) (Q : witt_mv_polynomial K (m + 1) κ), (edge_point p m x a Q).coeff I =
        ∑ I' ∈ (shift p m x Q).support, (shift p m x Q).coeff I' * ev K _ (fun q => a q.1 q.2)
            (M I' I)

def matrix_proportionality : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S κ : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (Φ : ℤ → Submodule K S) (ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ), Monotone Φ → (1 : S) ∈ Φ 0 →
  (∀ a b, Φ a * Φ b ≤ Φ (a + b)) →
  let N : ℤ → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  (∀ γ a b, N γ a → N γ b → N γ (a + b) ∧ N γ (-a)) ∧
      (∀ γ γ' a b, N γ a → N γ' b → N (γ + γ') (a * b)) ∧
    ∀ (ι : Type) (γ : ι → ℤ) (η : tree_lift_data p ι (computable_with_exp_bound S fun _ : κ => m + 1)), (∀ l, N (γ l) (η l)) →
      ∀ (I' : grid_index_type fun _ : ι => m + 1) I, (ev K _ η (monomial I' 1)).coeff I ∈
        Φ (Finsupp.weight ω I - Finsupp.weight
            (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I')

def implicit_function_invertibility : Prop := ∀ (A ι : Type) [CommRing A] [Fintype ι] [DecidableEq ι]
    (Φ : ℕ → AddSubgroup A) (c t : ℕ)
  (h : ι → MvPolynomial ι A) (B : Matrix ι ι A), Monotone Φ → (1 : A) ∈ Φ 0 →
  (∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) →
      (∀ i, (h i).coeff 0 = 0 ∧ ∀ a, (h i).coeff a ∈ Φ c) →
  (∀ i j, B i j ∈ Φ c) → B * (Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)) = 1 →
    ∃ g : ι → MvPolynomial ι A, ∀ i, (g i).coeff 0 = 0 ∧
        (∀ a, (g i).coeff a ∈ Φ (3 * c * a.degree)) ∧
      (∀ a ∈ (aeval g (h i) - X i).support, t < a.degree) ∧ ∀ a ∈ (aeval h (g i) - X i).support,
          t < a.degree

def polynomial_vanishing_criterion_witt_vector_valuation_filtration_3_3 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (A : Finset K) (d t : ℕ)
    (f : MvPolynomial ι K),
  f.totalDegree ≤ d → card ι * d < A.card * t →
  (∀ a : ι → K, (∀ l, a l ∈ A) → ∀ b ∈ (aeval (fun l => C (a l) + X l) f :
      MvPolynomial ι K).support, t ≤ b.degree) → f = 0

def coefficient_membership_via_shift : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ B T d c : ℕ) (K S ι κ η : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq κ] (Q : witt_mv_polynomial K (m + 1) ι) (x : tree_lift_data p ι S)
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : grid_index_type fun _ : κ => m + 1) (k : κ), 2 * m ≤
      Γ → B < p →
  2 * card ι * d < B → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d → support_bound_condition p m B T Q →
      (∀ l a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (ν l a)) →
  main_arithmetic_geometry_results p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m → (T + 1) * p ^ m ≤ level_weight p I k →
    (edge_point p m x ν Q).coeff I ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w (c * d : ℕ)

def extended_coefficient_membership_witt_vector_valuation_filtration_3_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν)) (x : tree_lift_data p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (𝔅 : Submodule K S)
  (I : grid_index_type fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → auxiliary_coefficient_divisibility_condition p m ρ t k Q →
      (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l) ∧ ∀ a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (v l a)) →
  invertible_with_weight_bound p m K w c (witt_vector_eval_hom p K x (jacobian_matrix_outside_set ρ)) → main_arithmetic_geometry_results p m Γ θ x Q 𝔅 →
      index p m Γ I < (θ + 1) * p ^ m →
  ∑ a ∈ Aᶜ, level_weight p I a + 3 * p ^ m ≤ t * p ^ m → (edge_point p m x v Q).coeff I ∈
    (𝔅 ⊔ eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (witt_vector_eval_hom p K x (ρ i.1)) fun a => ∑ l, witt_vector_eval_hom p K x (pderiv l (ρ i.1)) * v l a) *
      witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def generalized_coefficient_divisibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : witt_mv_polynomial K (m + 1) ι) (e : ι → ℤ)
      (x u' t : tree_lift_data p ι S) (u : WittVector p S)
  (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S)
  (𝔅 : Submodule K S)
  (I : grid_index_type fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k →
      Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  teichmuller_expansion_property p m K Q D k e ε N → (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) →
      (∀ l, t l * u' l = u ^ ε) →
  (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) →
  (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) → invertible_with_weight_bound p m K w c u →
  (∀ l, invertible_with_weight_bound p m K w c (x l)) → (∀ i, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (y i)) → main_arithmetic_geometry_results p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m → u.coeff 0 ^ ((N + δ) * p ^ m) * (edge_point p m x v Q).coeff I ∈
    Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} *
      witt_vector_weight_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def triangular_system_coefficient_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y G s : ℕ) (K S : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (I : grid_index_type fun _ : Fin N × Fin N => m + 1), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
      (∀ q, q.2 < q.1 → b q = 0) →
  (∀ k, σ k ≤ s) → 2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
      (∀ i, ∑ k, level_weight p I (i, k) ≤ T * p ^ m) →
  (∀ k, ∑ i, level_weight p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, level_weight p I (i, k) + y * p ^ m →
  ∑ k, σ k * ∑ i, level_weight p I (i, k) + s * p ^ m ≤ G * p ^ m →
    v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I 1) ∈
      Submodule.span K {(∏ i : Fin N with j ≤ i.val,
          (b (i, i)).coeff 0) ^ ((T - 2 * y - 1) * p ^ m)} *
        witt_vector_weight_submodule p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b) (G + N * T : ℕ)

def multi_step_construction (G : ℕ → ℕ → ℕ) : Prop := ∀ m d : ℕ, ∃ e ≤ G m d, ∀ (p : ℕ) [Fact p.Prime], G m d < p →
  ∀ (K S ι : Type) [Field K] [CharP K p] [Infinite K] [CommRing S] [Algebra K S] [Fintype ι]
      [DecidableEq ι]
    (Q : witt_mv_polynomial K (m + 1) ι) (x : tree_lift_data p ι S) (𝔅 : Submodule K S) (l : ι) (t : ℕ), Q ≠ 0 →
        (∀ a ∈ Q.support, ∀ i, level_weight p a i ≤ d * p ^ m) →
    (∀ I, degree_2 p 1 I ≤ ((card ι - 1) * d + 1 : ℕ) → (shift p m x Q).coeff I ∈ 𝔅) →
    (x l).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(x l).coeff 0 ^ ((e + t) * p ^ m)} *
      witt_vector_weight_submodule p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((x l).coeff 0))
          (G m d * (t + 1) : ℕ) ⊔
      𝔅 * witt_vector_weight_submodule p K (m + 1) x (G m d * (t + 1) : ℕ)

def main_theorem_chain_one_witt_vector_valuation_filtration_3_2 : Prop := counting_bound_statement_number_field_approximation_and_witt_vectors → jacobian_determinant_factorization_number_field_approximation_and_witt_vectors → witt_vector_weighted_frobenius
def witt_truncation_weight : Prop := matrix_proportionality → linear_map_laurent_valuation
def main_theorem_chain_three_ax_hth : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → polynomial_vanishing_criterion_witt_vector_valuation_filtration_3_3 → coefficient_membership_via_shift
def main_theorem_implication_chain_witt_vector_valuation_filtration_3 : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → linear_map_laurent_valuation → implicit_function_invertibility →
    extended_coefficient_membership_witt_vector_valuation_filtration_3_4
def main_theorem_chain_five : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → linear_map_laurent_valuation → generalized_coefficient_divisibility
def multidegree_valuation : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → good_function_property_number_field_approximation_and_witt_vectors → (∀ a, derivative_decomposition_number_field_approximation_and_witt_vectors a (step_three a 1)) →
  multi_step_construction fun m d => step_three (m + 2) 2 d

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial NumberField Module entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One (lead hermite_bound_exists triangular_coefficient_exists degree_factorial_bound)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

structure monomial_kind (ι : Type) where
  kind : Fin 3
  real : Bool
  e : ι → ℤ
  i₀ : ι

def monomial_kind.bounded_error_term {ι : Type} (κ : monomial_kind ι) (W : ℕ) : Prop :=
  (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
def monomial_kind.monomial_kind_degree {ι : Type} [Fintype ι] (κ : monomial_kind ι) (D W : ℕ) : ℕ :=
  ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] κ.kind

structure elimination_data_witt_vector_valuation_filtration_3 (s r : ℕ) (φ : Type) where
  j₁ : ℕ
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  σ : ℕ → Fin (s + r) → ℕ
  y : ℕ → ℕ
  G : ℕ → ℕ
  shape : φ → monomial_kind (Fin s ⊕ Fin r)
  l₁ : Fin s ⊕ Fin r

structure elimination_variables (s r : ℕ) (φ R : Type) where
  x : Fin s ⊕ Fin r → R
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) R
  u : Bool → R
  v : Bool → R
  u' : φ → Fin s ⊕ Fin r → R
  t : φ → Fin s ⊕ Fin r → R
  y : Fin (s + 1) → φ → Option (Fin s ⊕ Fin r) × Fin (s + r) → R
  b : Fin (s + 1) → φ → Fin (s + r) × Fin (s + r) → R
  β : Option (Fin (s + 1)) → φ → R

abbrev index_type_for_evaluation (s r : ℕ) : Type := ((Option (Fin s ⊕ Fin r) ⊕ (Fin s ⊕ Fin r)) ⊕ Option
    (Fin s ⊕ Fin r) × Fin (s + r)) ⊕
  Option (Fin (s + r) × Fin (s + r))

namespace elimination_data_witt_vector_valuation_filtration_3
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : elimination_variables s r φ R)
def param_matrix (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k =>
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then z.ν l ⟨k, h.2⟩ else if l = P.π j k then 1 else 0
def indicator_map (j : Option (Fin (s + 1))) (f : φ) : index_type_for_evaluation s r → R :=
  Sum.elim (Sum.elim (Sum.elim (fun o => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f))
      (z.y (j.getD 0) f))
    fun o => o.elim (z.v (P.shape f).real) (z.b (j.getD 0) f)
def tendsto_cubic_bound (D W T e t : ℕ) : Prop := z.v false = 1 ∧ ∀ f,
    let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
  (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
    z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
  z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e) ∧ ∀ j : Fin (s + 1),
    (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
    (∀ l k, u * v ^ P.σ j k * P.param_matrix z j l k =
      ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)) ∧
    z.β (some j) f * u ^ κ.monomial_kind_degree D W * v ^ P.G j =
      (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
          z.b j f (i, i)) ^ (T - 2 * P.y j - 1)
def large_parameters_hypotheses (q : R → Prop) : Prop := (∀ l, q (z.x l)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧ ∀ j :
    Fin (s + 1),
  q ((P.param_matrix z j).submatrix finSumFinEquiv.symm id).det ∧ ∀ f i, q (z.b j f (i, i))
def predicate_q_holds_on_all_constructions (q : R → Prop) : Prop := (∀ l, q (z.x l) ∧ ∀ k, q (z.ν l k)) ∧
    (∀ a, q (z.u a) ∧ q (z.v a)) ∧
  ∀ j f i, q (P.indicator_map z j f i)
def parameter_constraints_structure_lattice_approximation_construction (W T θ g : ℕ) : Prop := 1 ≤ P.j₁ ∧ P.j₁ ≤ s ∧ r * T + 3 ≤ θ + P.y s ∧
    (∀ f, (P.shape f).bounded_error_term W) ∧
  (∀ j, P.G j ≤ g ∧ ∀ k, P.σ j k ≤ g) ∧
  (∀ k : Fin (s + r), P.j₁ ≤ k → (k : ℕ) < s → T * ∑ i,
      P.σ (k + 1) i + Finset.univ.sup (P.σ (k + 1)) +
    P.y (k + 1) * P.σ (k + 1) k ≤ P.G (k + 1) + P.y k * P.σ (k + 1) k) ∧
  ∃ a, (∀ k : Fin (s + r), (k : ℕ) < P.j₁ → a ≤ P.σ P.j₁ k) ∧
    T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a ≤ P.G P.j₁ + T * a
end elimination_data_witt_vector_valuation_filtration_3

def kernel_eval_map {s r : ℕ} {φ R : Type} [CommRing R] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) R)
    (z : elimination_variables s r φ R)
    (i : Fin r × Option (Fin s)) : R :=
  i.2.elim (eval z.x (ρ i.1)) fun a => ∑ l, eval z.x (pderiv l (ρ i.1)) * (z.x l * z.ν l a)

def growth_bound_main_statement (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1),
    ∀ (s r W T θ B t g : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ),
  P.parameter_constraints_structure_lattice_approximation_construction W T θ g → D + 1 ≤ T → 2 * (s + r) ^ 2 * (D + 1) < B →
      m + s + r + W + T + B + t + G m (D + 1) ≤ g →
  ∃ len ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3, ∃ flat_case_split : ℕ → Option (Fin (s + 1)),
    (∀ a j, flat_case_split a = some j → P.j₁ ≤ j.val) ∧ ∀ (p : ℕ) [Fact p.Prime], g < p →
    ∀ (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S]
      (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K))
      (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
      (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S), (∀ i, (ρ i).totalDegree ≤ g) →
      good_polynomial_number_field_approximation_and_witt_vectors p m K ρ D W θ Q → auxiliary_coefficient_divisibility_condition p m ρ θ g Q → support_bound_condition p m B (T - 1) Q →
          P.tendsto_cubic_bound z D W T e t →
      P.large_parameters_hypotheses z (invertible_with_weight_bound p m K w g) → invertible_with_weight_bound p m K w g (witt_vector_eval_hom p K z.x (jacobian_matrix_outside_set ρ)) →
      P.predicate_q_holds_on_all_constructions z (coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w g) → ∀ k ≥ (g + 2) ^ 100, filtration_existence_witt_vector_valuation_filtration_3 (witt_vector_weight_submodule p K (m + 1) w k)
        (eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (kernel_eval_map (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z))
        (fun a f => Submodule.span K {(z.β (flat_case_split a) f).coeff 0 ^ p ^ m} * witt_vector_weight_submodule p K (m + 1)
            (P.indicator_map z (flat_case_split a) f) k) len

def transfer_principle_statement_witt_vector_valuation_filtration_3 : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
    (𝓛 : system_data (Fin s) r),
  P.parameter_constraints_structure_lattice_approximation_construction W T θ g → 𝓛.size_parameter_class g → s + r + D + W + T + e + t + card φ ≤ g →
  ∃ (ι : Type) (_ : Fintype ι) (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 𝓛.γ ι (index_type_for_evaluation s r) φ (Option (Fin (s + 1)))
      (Fin r × Option (Fin s))),
    card ι ≤ (card φ + 1) * (s + r + 2) ^ 3 ∧ 𝒜.size_parameter_class ((g + 2) ^ 20) ∧
    (∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ι → R) (E : R), eval_split_vars_hom c x 𝒜.D * E = 1 →
      let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧ a =
          E * eval_split_vars_hom c x A
      let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
      ∃ z : elimination_variables s r φ R, P.tendsto_cubic_bound z D W T e t ∧ P.large_parameters_hypotheses z q' ∧
          q' (eval z.x (jacobian_matrix_outside_set fun i => subst c (𝓛.ρ i))) ∧
        P.predicate_q_holds_on_all_constructions z q ∧ (∀ j f, z.β j f = E * eval_split_vars_hom c x (𝒜.β j f) ∧ ∀ i, P.indicator_map z j f i =
            E * eval_split_vars_hom c x (𝒜.z j f i)) ∧
        ∀ i, kernel_eval_map (fun i => subst c (𝓛.ρ i)) z i = eval_split_vars_hom c x (𝒜.ρ i)) ∧
    ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : elimination_variables s r φ F) (q : F → Prop), P.tendsto_cubic_bound z D W T e t →
        P.large_parameters_hypotheses z (· ≠ 0) →
      eval z.x (jacobian_matrix_outside_set fun i => subst c (𝓛.ρ i)) ≠ 0 → P.predicate_q_holds_on_all_constructions z q → ∃ x : ι → F,
          (∀ l, q (x l)) ∧
        eval_split_vars_hom c x 𝒜.D ≠ 0 ∧ (∀ j f, eval_split_vars_hom c x (𝒜.β j f) / eval_split_vars_hom c x 𝒜.D = z.β j f ∧
          ∀ i, eval_split_vars_hom c x (𝒜.z j f i) / eval_split_vars_hom c x 𝒜.D = P.indicator_map z j f i) ∧
        ∀ i, eval_split_vars_hom c x (𝒜.ρ i) = kernel_eval_map (fun i => subst c (𝓛.ρ i)) z i

def height_bound_with_units : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [Nonempty ι]
    (K D W : ℕ) (x : ι → F) (J : ℝ),
  card ι ≤ K → D ≤ W → 0 < W → (∀ l, x l ≠ 0) →
      (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * height_offset F ≤ J →
  ∑ l, ht (x l) ≤ K * J → ∃ (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι)
      (κ₁ : FinitePlace F → monomial_kind ι)
    (S : Finset (FinitePlace F)), (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
    (∀ w, (infinite_place_coefficient_data w).bounded_error_term W ∧ (infinite_place_coefficient_data w).real = true ∧ (infinite_place_coefficient_data w).kind = 2 ∧ w (u true) ≤ 1 ∧
      ∀ l, w (x l * u true ^ (-(infinite_place_coefficient_data w).e l)) ≤ 1 ∧ w (u true ^ ((infinite_place_coefficient_data w).e l + 1) / x l) ≤ 1) ∧
    (∀ w, (κ₁ w).bounded_error_term W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧ w (u false) ≤ 1 ∧
      (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
        w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
    -(∑ w : InfinitePlace F, w.mult * (infinite_place_coefficient_data w).monomial_kind_degree D W * Real.log (w (u true)) +
      ∑ w ∈ S, (κ₁ w).monomial_kind_degree D W * Real.log (w (u false))) ≤
      (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) + finrank ℚ F *
          (10 * (K + 1) ^ 2 * J)

def matrix_reduction_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] (s : ℕ)
    (V : Matrix ι (Fin s) F)
  (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)), Function.Injective V.mulVec →
  (∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)) →
  ∃ (C : Matrix (Fin s) (Fin s) F) (L : Fin s → ℝ), C.det ≠ 0 ∧ Monotone L ∧
    (∀ l k, (∀ w : FinitePlace F, w ((Φ w * (V * C)) l k) ≤ 1) ∧ ∀ w : InfinitePlace F,
        w ((V * C) l k) ≤ Real.exp (L k)) ∧
    (∀ k, L k ≤ ∑ l, ∑ a, ht (V l a) + 2 * height_offset F) ∧
    ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
        (o' : InfinitePlace F → ℝ),
      (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
      (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
      finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤ ∑ w ∈ T, o w + ∑ w : InfinitePlace F,
          w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * height_offset F)

def irreducible_decomposition : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L)
    (τ : Fin n ≃ ι),
  (∀ i, lead M τ i ≠ 0) → ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
    (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, bounded_rational_expression ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, bounded_rational_expression ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue L ℝ, (∀ i l, w (One.next_lead_determinant M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧ ∀ τ' j, w (lead M τ' j) ≤
          c * w (lead M τ j)

def small_solution_exists {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] (x : ι → F)
    (V : Matrix σ ι F) (X : ℝ) : Prop :=
  ∃ a : σ → F, a ≠ 0 ∧ (∀ w, padic_valuation_condition w x (Matrix.vecMul a V)) ∧
    ∀ (w : InfinitePlace F) l, w (Matrix.vecMul a V l / x l) ≤ Real.exp X

def main_construction_statement_witt_vector_valuation_filtration_3_3 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
    (K k s r D W T θ y g : ℕ) (𝓛 : system_data (Fin s) r)
  (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W →
      (K + 1) ^ K ≤ W →
  r * T + 3 ≤ θ + y → 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T →
      W ≤ g → 𝓛.size_parameter_class g →
  etale_point_data 𝓛 c x V A → G g * (conductor_sum c + height_offset F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      ¬ small_solution_exists x V (J / k) →
  ∃ (φ : Type) (_ : Fintype φ) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
      P.parameter_constraints_structure_lattice_approximation_construction W T θ (G g) ∧ ∀ e : ℕ,
    ∃ (z : elimination_variables s r φ F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), z.x = x ∧
        P.tendsto_cubic_bound z D W T e (G g) ∧
      P.large_parameters_hypotheses z (· ≠ 0) ∧ P.predicate_q_holds_on_all_constructions z (ht · ≤ G g * J) ∧
          (∀ i, kernel_eval_map (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.indicator_map z j (a w) i) ≤ 1) ∧
          (∀ j (w : FinitePlace F) i, w (P.indicator_map z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) → finrank ℚ F * J ≤
          log_absolute_value_diophantine_approximation_framework_2 (z.β j) a b

def explicit_constant_formula_witt_vector_valuation_filtration_3 (K k L s : ℕ) : ℕ := 10 ^ 25 * k * (K + 1) ^ 7 * (2 ^ s * (s + 2).factorial) * (L + 1)

def small_solution_existence_witt_vector_valuation_filtration_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L s r : ℕ)
    (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K →
      𝓛.size_parameter_class (2 ^ 2 ^ L) → etale_point_data 𝓛 c x V A →
  (2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s : ℕ) * (conductor_sum c + height_bound_function_number_field_height_approximation (2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s) F) ≤ J → ∑ l,
      ht (x l) ≤ K * J →
  small_solution_exists x V (J / k)

def tower_growth_bounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L : ℕ) (x₀ : F)
  (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.size_parameter_class (2 ^ 2 ^ L) →
  nonvanishing_jacobian_on_embedding 𝓛 c (charpoly_coeff_vector k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ defect_at_b x₀ →
  let M := explicit_constant_formula_witt_vector_valuation_filtration_3 (degree_factorial_bound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d
  let g := step_three d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))
  (2 ^ 2 ^ M : ℕ) * (conductor_sum c + height_bound_function_number_field_height_approximation (2 ^ M) k) ≤ ht x₀ →
      height_bound_exists_diophantine_approximation_framework_2 g (g * conductor_sum c) (charpoly_coeff_vector k d x₀ ∘ 𝓛.e)

def main_theorem_implication_chain_1_witt_vector_valuation_filtration_3 : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → coefficient_membership_via_shift → extended_coefficient_membership_witt_vector_valuation_filtration_3_4 → generalized_coefficient_divisibility →
    triangular_system_coefficient_bound →
  ∀ G, multi_step_construction G → growth_bound_main_statement G
def auxiliary_implication_witt_vector_valuation_filtration_3 : Prop := polynomial_l1_norm_height → transfer_principle_statement_witt_vector_valuation_filtration_3
def place_log_height_bounds : Prop := auxiliary_element_existence → infinite_place_element_existence → height_bound_with_units
def matrix_reduction_implication : Prop := den_clearing_bound → matrix_reduction_bound
def product_formula_x : Prop := good_function_property_number_field_approximation_and_witt_vectors → polynomial_l1_norm_height → den_clearing_bound → height_growth_bound_algebraic_independence_bounding (step_three 0 1) →
    hermite_bound_exists → height_bound_with_units →
  matrix_reduction_bound → irreducible_decomposition → main_construction_statement_witt_vector_valuation_filtration_3_3 (step_three 0 2)
def witt_vector_degree_monotone : Prop := height_bound_monotonicity_number_field_height_approximation → good_function_property_number_field_approximation_and_witt_vectors → auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → witt_vector_weighted_frobenius →
    (growth_bound_main_statement fun m d => step_three (m + 2) 2 d) →
  transfer_principle_statement_witt_vector_valuation_filtration_3 → main_construction_statement_witt_vector_valuation_filtration_3_3 (step_three 0 2) → (number_field_height_bound_witt_vector_valuation_filtration_3 fun y => (y + 2) ^ 10 ^ 20) → small_solution_existence_witt_vector_valuation_filtration_3
def height_degree_bounds : Prop := height_bound_monotonicity_number_field_height_approximation → good_function_property_number_field_approximation_and_witt_vectors → matrix_existence_from_condition →
    (∀ d, polynomial_approximation_dichotomy d (step_three d 3)) → lattice_polynomial_extension_field_jacobian_criterion_main_2 →
  height_bound_power_basis_field_jacobian_criterion_main_2 → schanuel_height_assembly → small_solution_existence_witt_vector_valuation_filtration_3 → tower_growth_bounds
def iterated_growth_contradiction : Prop := height_bound_monotonicity_number_field_height_approximation → good_function_property_number_field_approximation_and_witt_vectors → lattice_step_extension → (∀ d, height_sum_bound_field_jacobian_criterion_main_3 d (step_three d 3)) →
    height_bound_power_basis_field_jacobian_criterion_main_2 →
  tower_growth_bounds → tower_degree_bound_witt_vector_valuation_filtration_3_2

end bounded_height_framework.witt_vector_valuation_filtration

end
