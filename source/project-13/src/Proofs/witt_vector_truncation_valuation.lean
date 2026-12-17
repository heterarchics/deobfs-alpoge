import Proofs.witt_vector_filtration_poly
import Proofs.witt_vector_filtration_12

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom perturbed_point)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def lift_witt_vector_element {S σ ν : Type} [CommRing S] (x : tree_lift_data p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    tree_lift_data p (σ ⊕ ν) (computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def ideal_of_index_lt (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (computable_with_exp_bound S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def evaluation_difference_in_truncation_ideal : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : witt_mv_polynomial K (m + 1) ν), 2 * m + 2 ≤ Γ →
  good_polynomial_pair_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g →
    ev K _ (fun i => witt_vector_eval_hom p K (lift_witt_vector_element p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (witt_vector_eval_hom p K x (ρ i)) +
          teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ ideal_of_index_lt p m Γ T (σ ⊕ ν) S

def coefficient_membership_from_multiplicity : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : witt_mv_polynomial K (m + 1) ν) (I : grid_index_type fun _ : σ ⊕ ν => m + 1),
  M ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 k →
  ∑ i, level_weight p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k r

def evaluation_coefficient_bounded : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : witt_mv_polynomial K (m + 1) (σ ⊕ ν)) (I : grid_index_type fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l)) →
  good_polynomial_pair_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g → B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (lift_witt_vector_element p m x g) B).coeff I ∈ witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def existence_of_inverting_element : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : tree_lift_data p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l)) → invertible_with_weight_bound p m K w c (witt_vector_eval_hom p K x (jacobian_matrix_outside_set ρ)) →
  good_polynomial_pair_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g →
    ∃ V : computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ witt_vector_weight_submodule p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (witt_vector_eval_hom p K (lift_witt_vector_element p m x g) (jacobian_matrix_outside_set ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        ideal_of_index_lt p m Γ T (σ ⊕ ν) S

def witt_vector_bounded_coefficients : Prop := matrix_proportionality → evaluation_difference_in_truncation_ideal
def witt_valuation_submodule : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → evaluation_coefficient_bounded
def growth_submodule_polynomial_bounds : Prop :=
  auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_proportionality → existence_of_inverting_element

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V
open Fintype (card)

def combinatorial_diagonal_bound_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y : ℕ)
  (I : grid_index_type fun _ : Fin N × Fin N => m + 1), (∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) →
  2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
  (∀ i, ∑ k, level_weight p I (i, k) ≤ T * p ^ m) → (∀ k, ∑ i, level_weight p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, level_weight p I (i, k) + y * p ^ m →
    ∀ i : Fin N, j ≤ i.val → (T - 2 * y - 1) * p ^ m ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩

def witt_vector_coefficient_membership_witt_vector_valuation_filtration_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m σ : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (w : η → WittVector p S) (o o' : η) (a : WittVector p S),
  (w o).coeff 0 ≠ 0 → a * w o ^ σ = w o' → ∀ j ≤ m,
    (w o).coeff 0 ^ (σ * (j + 1) * p ^ j) * a.coeff j ∈
      auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K (m + 1) w (((1 + σ * j) * p ^ j : ℕ) / p ^ m : ℝ)

def witt_vector_coefficient_membership_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : ℕ) (K S : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S)
      (σ : Fin N → ℕ)
  (J : grid_index_type fun _ : Fin N × Fin N => m + 1) (E : ℕ), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
  Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E →
    v.coeff 0 ^ E * ev K _ a (monomial J 1) ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((E + Finsupp.weight (fun q => p ^ q.1.2) J : ℕ) / p ^ m : ℝ)

def implies_coefficient_to_ev : Prop := witt_vector_coefficient_membership_witt_vector_valuation_filtration_3 → witt_vector_coefficient_membership_prop
def implies_combinatorial_to_ev_witt_vector_valuation_filtration_3_2 : Prop := combinatorial_diagonal_bound_witt_vector_valuation_filtration_3_2 → witt_vector_coefficient_membership_prop → triangular_system_coefficient_bound

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom perturbed_point)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

def submodule_ideal_membership_prop_v1 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → filtration_existence_witt_vector_valuation_filtration_3 𝒪 𝓡 𝓕 len

def weighted_bound_monotonicity : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p]
    [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ)
      (Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → auxiliary_coefficient_divisibility_condition p m ρ θ k Q → auxiliary_coefficient_divisibility_condition p m ρ θ' k' Q

def shift_equals_chain_indicator_transform : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : tree_lift_data p ι S) (Q : witt_mv_polynomial K (m + 1) ι), edge_point p m x 1 Q = shift p m x Q

def finsupp_weight_graded_submodule : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation →
    ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : witt_mv_polynomial K (m + 1) ι) (x : tree_lift_data p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : grid_index_type fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, level_weight p I i < d →
    (edge_point p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : grid_index_type fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, level_weight p I i < d →
    (edge_point p m x (ν * a) Q).coeff I ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w (c * θ : ℕ)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

def submodule_ideal_membership_prop_v2 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → filtration_existence_witt_vector_valuation_filtration_3 𝒪 𝓡 𝓕 len

def power_tower_sum_expansion : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
    [DecidableEq ι]
  (P : witt_mv_polynomial K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, level_weight p b l ≤ d * p ^ m) → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d

def iterated_power_tower_weight_identity : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι]
  (I : grid_index_type fun _ : ι => m + 1), degree_2 p 1 I = (∑ l, level_weight p I l : ℕ) / (p : ℝ) ^ m

def monotone_in_k_prop_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : witt_mv_polynomial K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → teichmuller_expansion_property p m K Q D k e ε N →
    teichmuller_expansion_property p m K Q D k' e ε N

def gauss_norm_submodule : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : tree_lift_data p ι S) (ν : Matrix ι κ (WittVector p S))
      (w : η → WittVector p S)
  (Q : witt_mv_polynomial K (m + 1) ι) (I : grid_index_type fun _ : κ => m + 1), Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d →
      (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l)) →
  (∀ l k, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (ν l k)) →
      (edge_point p m x ν Q).coeff I ∈ witt_vector_weight_submodule p K (m + 1) w (c * d : ℕ)

def finsupp_domain_reindex : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S]
    [Algebra K S]
  (n k k' : ℕ) (r : tree_lift_data p κ S) (e : κ' → κ), k ≤ k' → eigenform_submodule_witt_vector_valuation_filtration_3 p K n k (r ∘ e) ≤ eigenform_submodule_witt_vector_valuation_filtration_3 p K n k' r

structure elimination_data_witt_vector_valuation_filtration_3.witt_setup_data {s r : ℕ} {φ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (p : ℕ) [Fact p.Prime]
    (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
    (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  lattice_invariant_bounds : P.parameter_constraints_structure_lattice_approximation_construction W T θ g
  degree_lt : D + 1 ≤ T
  clamped_quantized_step : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  g_lt_p : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  finite_field_main_approximation : good_polynomial_number_field_approximation_and_witt_vectors p m K ρ D W θ Q
  valuation_lt_one_iff_membership : auxiliary_coefficient_divisibility_condition p m ρ θ g Q
  directional_derivative_form_partial_derivative_coefficient_bound : support_bound_condition p m B (T - 1) Q
  structure_property_gamma : P.tendsto_cubic_bound z D W T e t
  units : P.large_parameters_hypotheses z (invertible_with_weight_bound p m K w g)
  witt_unit_cond : invertible_with_weight_bound p m K w g (witt_vector_eval_hom p K z.x (jacobian_matrix_outside_set ρ))
  elements : P.predicate_q_holds_on_all_constructions z (coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w g)

namespace elimination_data_witt_vector_valuation_filtration_3
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : elimination_variables s r φ R)
def scaled_matrix_column_entry (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.param_matrix z j l k
def pair_adjoin_ratios (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse
      (z.u (P.shape f).real))
def index_trichotomy (p m T j : ℕ) (I : grid_index_type fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ level_weight p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, level_weight p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * level_weight p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end elimination_data_witt_vector_valuation_filtration_3

def sandwich_submodule {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : elimination_variables s r φ (WittVector p S))
        (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.index_trichotomy p m T j I ∧
      (edge_point p m z.x (P.scaled_matrix_column_entry z j) Q).coeff I = c}

def rank_submodule {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K))
        (z : elimination_variables s r φ (WittVector p S)) :
    Submodule K S :=
  eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (kernel_eval_map (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def gamma_bound (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def theta_prime_bound_witt_vector_valuation_filtration_3_3 (m D n : ℕ) : ℕ := gamma_bound m D n * ((n - 1) * (D + 1) + 1)

def base_case_coefficient_membership_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : grid_index_type fun _ : Fin (s + r) => m + 1),
  P.witt_setup_data p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  main_arithmetic_geometry_results p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, level_weight p I i + P.y s * p ^ m < r * T * p ^ m →
  (edge_point p m z.x (P.scaled_matrix_column_entry z s) Q).coeff I ∈
    (𝔅 ⊔ rank_submodule p m k ρ z) * witt_vector_weight_submodule p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def shape_transformed_coefficient_membership : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : grid_index_type fun _ : Fin (s + r) => m + 1),
  P.witt_setup_data p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  main_arithmetic_geometry_results p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).monomial_kind_degree D W * p ^ m) *
      (edge_point p m z.x (P.pair_adjoin_ratios z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      witt_vector_weight_submodule p K (m + 1) (P.indicator_map z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_vector_weight_submodule p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def inductive_step_transformed_coefficient : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ),
  P.witt_setup_data p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  main_arithmetic_geometry_results p m Γ θ' z.x Q 𝔅 → (∀ I : grid_index_type fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, level_weight p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (edge_point p m z.x (P.scaled_matrix_column_entry z j) Q).coeff I ∈ 𝔅) →
  ∀ I : grid_index_type fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, level_weight p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (edge_point p m z.x (P.pair_adjoin_ratios z j f) Q).coeff I ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def bounded_coefficient_membership : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : grid_index_type fun _ : Fin (s + r) => m + 1),
  P.witt_setup_data p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  main_arithmetic_geometry_results p m Γ θ' z.x Q 𝔅 → (∀ I' : grid_index_type fun _ : Fin (s + r) => m + 1,
                                   index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, level_weight p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (edge_point p m z.x (P.scaled_matrix_column_entry z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, level_weight p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * level_weight p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (edge_point p m z.x (P.scaled_matrix_column_entry z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      witt_vector_weight_submodule p K (m + 1) (P.indicator_map z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_vector_weight_submodule p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)

def matrix_invertibility_witt_vector_valuation_filtration_3_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)),
      P.witt_setup_data p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.scaled_matrix_column_entry z j = 1 ∧
      P.scaled_matrix_column_entry z j * M = 1 ∧
    ∀ i l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def coefficient_set_inclusion_step : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ),
      P.witt_setup_data p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  sandwich_submodule p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : grid_index_type fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, level_weight p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (edge_point p m z.x (P.scaled_matrix_column_entry z j) Q).coeff I ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def final_elimination : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.witt_setup_data p m D W T θ B e t g K S η ρ Q z w →
  Γ = gamma_bound m D (s + r) → θ' ≤ theta_prime_bound_witt_vector_valuation_filtration_3_3 m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  sandwich_submodule p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  main_arithmetic_geometry_results p m Γ (θ' + 1) z.x Q (𝔅 * witt_vector_weight_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def lift_reduction_interpolation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1))
  (f : φ), P.witt_setup_data p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
      main_arithmetic_geometry_results p m Γ θ' z.x Q (𝔄 * witt_vector_weight_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → sandwich_submodule p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  sandwich_submodule p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      witt_vector_weight_submodule p K (m + 1) (P.indicator_map z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ rank_submodule p m k ρ z) * witt_vector_weight_submodule p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) :
        Submodule K S) : Set S)

def unit_extraction (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1),
    ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type)
  (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : elimination_variables s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.witt_setup_data p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → main_arithmetic_geometry_results p m (gamma_bound m D (s + r))
      (theta_prime_bound_witt_vector_valuation_filtration_3_3 m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      witt_vector_weight_submodule p K (m + 1) (P.indicator_map z none f) k ⊔ 𝔅 * witt_vector_weight_submodule p K (m + 1) w k) ∧
    ∃ y ∈ witt_vector_weight_submodule p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def witt_vector_norm_bound : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → extended_coefficient_membership_witt_vector_valuation_filtration_3_4 → weighted_bound_monotonicity → power_tower_sum_expansion →
    finsupp_domain_reindex → base_case_coefficient_membership_witt_vector_valuation_filtration_3_2
def prime_decomposition_bound : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → generalized_coefficient_divisibility → monotone_in_k_prop_witt_vector_valuation_filtration_3_2 → power_tower_sum_expansion →
    shape_transformed_coefficient_membership
def main_theorem_part3_statement : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → finsupp_weight_graded_submodule → inductive_step_transformed_coefficient
def witt_vector_ideal_bounds : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → coefficient_membership_via_shift → triangular_system_coefficient_bound →
    power_tower_sum_expansion →
  shape_transformed_coefficient_membership → inductive_step_transformed_coefficient → bounded_coefficient_membership
def main_theorem_part5_statement : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_invertibility_witt_vector_valuation_filtration_3_3
def witt_bound_monotonicity : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → finsupp_weight_graded_submodule → matrix_invertibility_witt_vector_valuation_filtration_3_3 →
    coefficient_set_inclusion_step
def index_sum_polynomial_inequalities : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → shift_equals_chain_indicator_transform → power_tower_sum_expansion → matrix_invertibility_witt_vector_valuation_filtration_3_3 →
    final_elimination
def witt_filtration_norm_bounds : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → coefficient_membership_via_shift → power_tower_sum_expansion → base_case_coefficient_membership_witt_vector_valuation_filtration_3_2 → bounded_coefficient_membership →
    coefficient_set_inclusion_step →
  lift_reduction_interpolation
def witt_vector_power_index_bound : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → iterated_power_tower_weight_identity → ∀ G, multi_step_construction G → unit_extraction G
def power_bound_inequalities_2 : Prop := submodule_ideal_membership_prop_v2 → auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → power_tower_sum_expansion → gauss_norm_submodule →
    finsupp_domain_reindex →
  iterated_power_tower_weight_identity → lift_reduction_interpolation → final_elimination → ∀ G, unit_extraction G → growth_bound_main_statement G

end bounded_height_framework.witt_vector_valuation_filtration

end
