import Proofs.witt_vector_filtration_12

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def mv_poly_coeff_submodule {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (𝔅 : Submodule K S) :
    Submodule K (MvPolynomial σ S) where
  carrier := {f | ∀ b, f.coeff b ∈ 𝔅}
  add_mem' ha hb b := by simpa using 𝔅.add_mem (ha b) (hb b)
  zero_mem' b := by simp
  smul_mem' a f hf b := by simpa using 𝔅.smul_mem a (hf b)

def witt_matrix_generic (S ι κ : Type) [CommRing S] :
    Matrix ι κ (WittVector p (computable_with_exp_bound S fun _ : ι × κ => m + 1)) :=
  fun l k => teichm_ller_lift p (fun _ : ι × κ => m + 1) S (l, k)

def witt_matrix_column_update {R ι κ : Type} [CommRing R] [DecidableEq κ] (a : ι → ℕ) (k : κ)
    (ν : Matrix ι κ (WittVector p R)) : Matrix ι κ (WittVector p (computable_with_exp_bound R fun _ : ι => m + 1)) :=
  fun l k' => if k' = k then (a l : WittVector p _) + teichm_ller_lift p (fun _ : ι => m + 1) R l
    else WittVector.map C (ν l k')

end Defs

def main_construction_statement_witt_vector_valuation_filtration_3_2 : Prop := linear_map_laurent_valuation → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ d : ℕ)
  (K S ι κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (Q : witt_mv_polynomial K (m + 1) ι) (x : tree_lift_data p ι S) (𝔅 : Submodule K S)
  (I : grid_index_type fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d → main_arithmetic_geometry_results p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (edge_point p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (computable_with_exp_bound S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            teichm_ller_lift p _ _ l) G =
        (edge_point p m (tree_lift_data.map C (tree_lift_data.map C x)) (witt_matrix_column_update p m a k (witt_matrix_generic p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ mv_poly_coeff_submodule 𝔅 →
        2 * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → degree_2 p 1 γ + degree_2 p 1 b ≤ d

def frobenius_ghost_teichmuller : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : witt_mv_polynomial K (m + 1) ι) (x : tree_lift_data p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : grid_index_type fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → support_bound_condition p m B T Q →
  (T + 1) * p ^ m ≤ level_weight p I k →
    ∀ c ∈ ((edge_point p m (tree_lift_data.map C x) (witt_matrix_column_update p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) c

def witt_vector_coeff_sigma_weight : Prop := polynomial_vanishing_criterion_witt_vector_valuation_filtration_3_3 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : computable_with_exp_bound K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)) + teichm_ller_lift p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0

def coefficients_in_submodule_criterion : Prop := witt_vector_coeff_sigma_weight → polynomial_vanishing_criterion_witt_vector_valuation_filtration_3_3 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : computable_with_exp_bound A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (computable_with_exp_bound A fun _ : ι => m + 1)) + teichm_ller_lift p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z

def evaluation_in_ideal_product : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ mv_poly_coeff_submodule 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → degree_2 p 1 γ + degree_2 p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * witt_vector_weight_submodule p K (m + 1) w (c * d : ℕ)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom perturbed_point)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def substituted_polynomial_map (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (witt_vector_eval_hom p K x (ρ i))

def good_polynomial_pair_condition (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support,
        T < a.degree

def evaluated_polynomial_coefficient (x : tree_lift_data p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν)) : computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def existence_of_good_polynomial_pair : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l)) →
  invertible_with_weight_bound p m K w c (witt_vector_eval_hom p K x (jacobian_matrix_outside_set ρ)) →
    ∃ g, good_polynomial_pair_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g

def coefficient_membership_submodule_witt_vector_valuation_filtration_3_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν)) (x : tree_lift_data p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : grid_index_type fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l)) → good_polynomial_pair_condition p m K w ((c + k + 2) ^ 4) T
      (substituted_polynomial_map p ρ x) g →
  main_arithmetic_geometry_results p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (evaluated_polynomial_coefficient p m x g Q).coeff I ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def coefficient_membership_ideal_product_witt_vector_valuation_filtration_3_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν)) (x : tree_lift_data p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : grid_index_type fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → auxiliary_coefficient_divisibility_condition p m ρ t k Q →
  (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l)) → invertible_with_weight_bound p m K w c (witt_vector_eval_hom p K x (jacobian_matrix_outside_set ρ)) →
  good_polynomial_pair_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g → index p m Γ I ≤ T →
  ∑ i, level_weight p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (evaluated_polynomial_coefficient p m x g Q).coeff I ∈
      eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_vector_eval_hom p K x (ρ i)) * witt_vector_weight_submodule p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)

def extended_coefficient_membership_witt_vector_valuation_filtration_3_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
      [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν)) (x : tree_lift_data p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : grid_index_type fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
      Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l) ∧ ∀ a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (v l a)) →
  good_polynomial_pair_condition p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (substituted_polynomial_map p ρ x) g →
  (∀ I' : grid_index_type fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (evaluated_polynomial_coefficient p m x g Q).coeff I' ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : grid_index_type fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, level_weight p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (evaluated_polynomial_coefficient p m x g Q).coeff I' ∈
      eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_vector_eval_hom p K x (ρ i)) * witt_vector_weight_submodule p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, level_weight p I a + 3 * p ^ m ≤ t * p ^ m →
      (edge_point p m x v Q).coeff I ∈
    (𝔅 ⊔ eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (witt_vector_eval_hom p K x (ρ i.1)) fun a => ∑ l, witt_vector_eval_hom p K x (pderiv l (ρ i.1)) * v l a) *
      witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def vanishing_under_unit_condition_witt_vector_valuation_filtration_3_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν)) (x : tree_lift_data p (σ ⊕ ν) S),
  k < t → auxiliary_coefficient_divisibility_condition p m ρ t k Q → IsUnit (witt_vector_eval_hom p K x (jacobian_matrix_outside_set ρ)) → Q = 0

def coeffs_in_valuation_subgroup : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → implicit_function_invertibility → existence_of_good_polynomial_pair
def witt_filtration_weight_coefficient_bounds : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → coefficient_membership_submodule_witt_vector_valuation_filtration_3_3
def witt_vector_coeff_truncation_eval : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → coefficient_membership_ideal_product_witt_vector_valuation_filtration_3_3
def witt_filtration_axioms_witt_vector_valuation_filtration_3 : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → linear_map_laurent_valuation → extended_coefficient_membership_witt_vector_valuation_filtration_3_3

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def witt_vector_map_definition (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : tree_lift_data p (σ ⊕ ν) (computable_with_exp_bound S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * teichm_ller_lift p (fun _ : κ => m + 1) S a

def evaluate_polynomial_system_witt_vector_valuation_filtration_3 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : tree_lift_data p (σ ⊕ ν) (computable_with_exp_bound S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (witt_vector_map_definition p m v) (substituted_polynomial_map p ρ x l)

def partial_derivative_matrix_product (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : tree_lift_data p (ν × A) S :=
  fun i => ∑ l, witt_vector_eval_hom p K x (pderiv l (ρ i.1)) * v l i.2

def bounded_submodule_from_evaluation (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (partial_derivative_matrix_product p ρ x v A)).toLinearMap
    (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def coefficient_membership_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν))
  (x : tree_lift_data p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : grid_index_type fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l)) →
  good_polynomial_pair_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (evaluated_polynomial_coefficient p m x g Q).coeff I' ∈ witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def coefficient_equality_via_evaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν)) (x : tree_lift_data p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : grid_index_type fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → good_polynomial_pair_condition p m K w d ((θ + k + 1) * p ^ m) (substituted_polynomial_map p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (edge_point p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v)
        (evaluated_polynomial_coefficient p m x g Q)).coeff I

def coefficient_in_supremum_submodule : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : grid_index_type fun _ : σ ⊕ ν => m + 1) (I : grid_index_type fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l) ∧ ∀ a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, level_weight p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, level_weight p I a + U ∧ U ≤ ∑ a ∈ A, level_weight p I a),
        bounded_submodule_from_evaluation p m ρ x v A U * witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def main_result_part_one_witt_vector_valuation_filtration_3 : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → coefficient_membership_bound
def witt_vector_truncation_divisibility : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → coefficient_equality_via_evaluation
def main_result_part_three : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → coefficient_in_supremum_submodule
def main_result_combined_witt_vector_valuation_filtration_3_2 : Prop :=
  auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → coefficient_membership_bound → coefficient_equality_via_evaluation → coefficient_in_supremum_submodule →
    extended_coefficient_membership_witt_vector_valuation_filtration_3_3

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def unit_correction_factor {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def teichmuller_lift_component (x : tree_lift_data p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    tree_lift_data p ι (computable_with_exp_bound S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    unit_correction_factor p ((δ : WittVector p _) * WittVector.map C u₁ *
      teichm_ller_lift p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l))

def evaluated_lifted_polynomial {K : Type} [Field K] [Algebra K S] (Q : witt_mv_polynomial K (m + 1) ι) (x : tree_lift_data p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : computable_with_exp_bound S fun _ : Option ι => m + 1 :=
  ev K _ (teichmuller_lift_component p m x u₁ e δ n) Q

def hypothesis_bundle_witt_vector_valuation_filtration_3 {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : witt_mv_polynomial K (m + 1) ι) (e : ι → ℤ) (x u' t : tree_lift_data p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
    teichmuller_expansion_property p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ invertible_with_weight_bound p m K w c u ∧
    (∀ l, invertible_with_weight_bound p m K w c (x l)) ∧ ∀ i, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (y i)
end Defs

def matrix_factorization_existence_witt_vector_valuation_filtration_3_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ)
    (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : witt_mv_polynomial K (m + 1) ι) (e : ι → ℤ)
      (x u' t : tree_lift_data p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  hypothesis_bundle_witt_vector_valuation_filtration_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (grid_index_type fun _ : Option ι => m + 1) → (grid_index_type fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (edge_point p m x v Q).coeff I =
      ∑ J ∈ (evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support,
          (evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ witt_vector_weight_submodule p K (m + 1) w
        ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      witt_vector_weight_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 5 : ℕ)

def coefficients_in_submodule_product : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : witt_mv_polynomial K (m + 1) ι) (e : ι → ℤ)
      (x u' t : tree_lift_data p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  hypothesis_bundle_witt_vector_valuation_filtration_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → main_arithmetic_geometry_results p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (evaluated_lifted_polynomial p m Q x u₁ e δ
        ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def coefficient_bound_induction_step : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : witt_mv_polynomial K (m + 1) ι) (e : ι → ℤ)
      (x u' t : tree_lift_data p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  hypothesis_bundle_witt_vector_valuation_filtration_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (evaluated_lifted_polynomial p m Q x u₁ e δ
      ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) *
        (evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * witt_vector_weight_submodule p K (m + 1)
          (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
              ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def main_implication_chain_witt_vector_valuation_filtration_3_4 : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → linear_map_laurent_valuation →
    matrix_factorization_existence_witt_vector_valuation_filtration_3_3
def submodule_theorem_conditional_witt_vector_valuation_filtration_3_2 : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → coefficients_in_submodule_product
def span_theorem_conditional : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → coefficient_bound_induction_step

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def transition_matrix_construction [DecidableEq ι] (x : tree_lift_data p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l =
      l' then x l else 0

def auxiliary_element_construction_witt_vector_valuation_filtration_3 (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    tree_lift_data p (Option ι) (computable_with_exp_bound S fun _ : Option ι => m + 1) :=
  let Y := teichm_ller_lift p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * unit_correction_factor p
      h (-e l) n - 1
end Defs

def coeff_expansion_via_auxiliary : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : witt_mv_polynomial K (m + 1) ι) (e : ι → ℤ) (x : tree_lift_data p ι S)
      (u₁ : WittVector p S)
  (I : grid_index_type fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (edge_point p m x (transition_matrix_construction p x u₁ e δ) Q).coeff I =
        ∑ J ∈ (evaluated_lifted_polynomial p m Q x u₁ e δ n).support,
      (evaluated_lifted_polynomial p m Q x u₁ e δ n).coeff J *
          (ev K _ (auxiliary_element_construction_witt_vector_valuation_filtration_3 p m u₁ e δ n) (monomial J 1)).coeff I

def inverse_coefficient_ideal_membership : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    witt_vector_weight_submodule p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def matrix_entry_index_and_ideal_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : grid_index_type fun _ : Option ι => m + 1),
      2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (auxiliary_element_construction_witt_vector_valuation_filtration_3 p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ witt_vector_weight_submodule p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def implies_main_to_secondary : Prop := matrix_proportionality → coeff_expansion_via_auxiliary
def implies_base_to_coefficient_bound : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → inverse_coefficient_ideal_membership
def implies_coefficient_to_monomial_bound : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → inverse_coefficient_ideal_membership → matrix_entry_index_and_ideal_bound
def implies_monomial_to_final : Prop :=
  auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → coeff_expansion_via_auxiliary → matrix_entry_index_and_ideal_bound → matrix_factorization_existence_witt_vector_valuation_filtration_3_3

end bounded_height_framework.witt_vector_valuation_filtration

end
