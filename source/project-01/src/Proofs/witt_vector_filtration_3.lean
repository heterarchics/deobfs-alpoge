import Proofs.witt_vector_ideal_shift

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

def ideal_membership_prop : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → filtration_existence_witt_vector_valuation_filtration_3 𝒪 𝓡 𝓕 len

def power_tower_sum_expansion : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι]
  (P : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, iterated_power_tower_bounded_height_finiteness p b l ≤ d * p ^ m) → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d

def valuation_sum_formula_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
  (I : spanning_communicator_condition fun _ : ι => m + 1), degree_2 p 1 I = (∑ l, iterated_power_tower_bounded_height_finiteness p I l : ℕ) / (p : ℝ) ^ m

def monotone_in_k_prop_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → wit_teichmuller_approximation p m K Q D k e ε N →
    wit_teichmuller_approximation p m K Q D k' e ε N

def gauss_norm_submodule : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : valuation_ring_structure p ι S) (ν : Matrix ι κ (WittVector p S)) (w : η → WittVector p S)
  (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (I : spanning_communicator_condition fun _ : κ => m + 1), Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d → (∀ l, derivation_in_unit_ball p K (m + 1) w c (x l)) →
  (∀ l k, derivation_in_unit_ball p K (m + 1) w c (ν l k)) → (edge_point p m x ν Q).coeff I ∈ witt_filter_submodule p K (m + 1) w (c * d : ℕ)

def finsupp_domain_reindex : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S] [Algebra K S]
  (n k k' : ℕ) (r : valuation_ring_structure p κ S) (e : κ' → κ), k ≤ k' → eigenform_submodule_witt_vector_valuation_filtration_3 p K n k (r ∘ e) ≤ eigenform_submodule_witt_vector_valuation_filtration_3 p K n k' r


structure elimination_data_witt_vector_valuation_filtration_3.problem_setup {s r : ℕ} {φ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
    (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  main_conjunction_of_bounds : P.parameter_constraints_germ_weight_and_complexity_bounds W T θ g
  degree_lt : D + 1 ≤ T
  exists_floor_interval : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  g_lt_p : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  finite_field_main_approximation : wit_good_polynomial p m K ρ D W θ Q
  valuation_lt_one_iff_membership : polynomial_membership_product_condition p m ρ θ g Q
  directional_derivative_form_partial_derivative_coefficient_bound : bounded_support_index_condition p m B (T - 1) Q
  structure_property_gamma : P.tendsto_cubic_bound z D W T e t
  units : P.lifting_hypotheses z (witt_vector_is_unit p m K w g)
  witt_unit_cond : witt_vector_is_unit p m K w g (witt_eval_hom_witt_vector_polynomial_idioms p K z.x (det_ratio_def ρ))
  elements : P.elimination_full_membership z (derivation_in_unit_ball p K (m + 1) w g)

namespace elimination_data_witt_vector_valuation_filtration_3
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : subadditive_bound_class s r φ R)
def std_index_map (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.extend_derivations_to_adjoin z j l k
def fin2_decompose (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse (z.u (P.shape f).real))
def linear_dependence_transfer_simultaneous_vanishing_lift (p m T j : ℕ) (I : spanning_communicator_condition fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ iterated_power_tower_bounded_height_finiteness p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, iterated_power_tower_bounded_height_finiteness p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * iterated_power_tower_bounded_height_finiteness p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end elimination_data_witt_vector_valuation_filtration_3

def sandwich_submodule {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : subadditive_bound_class s r φ (WittVector p S)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.linear_dependence_transfer_simultaneous_vanishing_lift p m T j I ∧ (edge_point p m z.x (P.std_index_map z j) Q).coeff I = c}

def span_from_polynomials {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : subadditive_bound_class s r φ (WittVector p S)) :
    Submodule K S :=
  eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (kernel_eval_hom (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def gamma_bound (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def theta_prime_bound_witt_vector_valuation_filtration_3_2 (m D n : ℕ) : ℕ := gamma_bound m D n * ((n - 1) * (D + 1) + 1)


def main_coefficient_membership_s : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
  (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (I : spanning_communicator_condition fun _ : Fin (s + r) => m + 1),
  P.problem_setup p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  main_arithmetic_geometry_results p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, iterated_power_tower_bounded_height_finiteness p I i + P.y s * p ^ m < r * T * p ^ m →
  (edge_point p m z.x (P.std_index_map z s) Q).coeff I ∈
    (𝔅 ⊔ span_from_polynomials p m k ρ z) * witt_filter_submodule p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def shape_coefficient_membership : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
  (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : spanning_communicator_condition fun _ : Fin (s + r) => m + 1),
  P.problem_setup p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  main_arithmetic_geometry_results p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).valuation_log_sup D W * p ^ m) * (edge_point p m z.x (P.fin2_decompose z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      witt_filter_submodule p K (m + 1) (P.indicator_map z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_filter_submodule p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def shape_inductive_step : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
  (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ),
  P.problem_setup p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  main_arithmetic_geometry_results p m Γ θ' z.x Q 𝔅 → (∀ I : spanning_communicator_condition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, iterated_power_tower_bounded_height_finiteness p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (edge_point p m z.x (P.std_index_map z j) Q).coeff I ∈ 𝔅) →
  ∀ I : spanning_communicator_condition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, iterated_power_tower_bounded_height_finiteness p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (edge_point p m z.x (P.fin2_decompose z j f) Q).coeff I ∈ 𝔅 * witt_filter_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def sigma_bound_coefficient_membership : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
  (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : spanning_communicator_condition fun _ : Fin (s + r) => m + 1),
  P.problem_setup p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  main_arithmetic_geometry_results p m Γ θ' z.x Q 𝔅 → (∀ I' : spanning_communicator_condition fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, iterated_power_tower_bounded_height_finiteness p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (edge_point p m z.x (P.std_index_map z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, iterated_power_tower_bounded_height_finiteness p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * iterated_power_tower_bounded_height_finiteness p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (edge_point p m z.x (P.std_index_map z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      witt_filter_submodule p K (m + 1) (P.indicator_map z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_filter_submodule p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)


def matrix_invertibility_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
  (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)), P.problem_setup p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.std_index_map z j = 1 ∧ P.std_index_map z j * M = 1 ∧
    ∀ i l, derivation_in_unit_ball p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def inductive_coefficient_propagation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
  (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ), P.problem_setup p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  sandwich_submodule p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : spanning_communicator_condition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, iterated_power_tower_bounded_height_finiteness p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (edge_point p m z.x (P.std_index_map z j) Q).coeff I ∈ 𝔅 * witt_filter_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def main_theorem_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
  (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.problem_setup p m D W T θ B e t g K S η ρ Q z w →
  Γ = gamma_bound m D (s + r) → θ' ≤ theta_prime_bound_witt_vector_valuation_filtration_3_2 m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  sandwich_submodule p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  main_arithmetic_geometry_results p m Γ (θ' + 1) z.x Q (𝔅 * witt_filter_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def main_step_subset_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
  (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1)) (f : φ), P.problem_setup p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → main_arithmetic_geometry_results p m Γ θ' z.x Q (𝔄 * witt_filter_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → sandwich_submodule p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  sandwich_submodule p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      witt_filter_submodule p K (m + 1) (P.indicator_map z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ span_from_polynomials p m k ρ z) * witt_filter_submodule p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) : Submodule K S) : Set S)

def auxiliary_invertibility_bound (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
  (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.problem_setup p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → main_arithmetic_geometry_results p m (gamma_bound m D (s + r)) (theta_prime_bound_witt_vector_valuation_filtration_3_2 m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      witt_filter_submodule p K (m + 1) (P.indicator_map z none f) k ⊔ 𝔅 * witt_filter_submodule p K (m + 1) w k) ∧
    ∃ y ∈ witt_filter_submodule p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def witt_vector_norm_bound : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → ax_hth_extended_step → weighted_bound_monotonicity → power_tower_sum_expansion → finsupp_domain_reindex → main_coefficient_membership_s
def prime_decomposition_bound : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → ax_hth_with_units_step_witt_vector_valuation_filtration_3_2 → monotone_in_k_prop_witt_vector_valuation_filtration_3_2 → power_tower_sum_expansion → shape_coefficient_membership
def main_theorem_part3_statement : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → finsupp_weight_graded_submodule → shape_inductive_step
def witt_vector_ideal_bounds : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → ax_hth_main_step → matrix_coefficient_bound_witt_vector_valuation_filtration_3 → power_tower_sum_expansion →
  shape_coefficient_membership → shape_inductive_step → sigma_bound_coefficient_membership
def main_theorem_part5_statement : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → matrix_invertibility_witt_vector_valuation_filtration_3_2
def witt_bound_monotonicity : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → finsupp_weight_graded_submodule → matrix_invertibility_witt_vector_valuation_filtration_3_2 → inductive_coefficient_propagation
def main_theorem_part7_hypotheses : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → shift_equals_coeff_one → power_tower_sum_expansion → matrix_invertibility_witt_vector_valuation_filtration_3_2 → main_theorem_witt_vector_valuation_filtration_3_2
def witt_filtration_norm_bounds : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → ax_hth_main_step → power_tower_sum_expansion → main_coefficient_membership_s → sigma_bound_coefficient_membership → inductive_coefficient_propagation →
  main_step_subset_bound
def witt_vector_power_index_bound : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → valuation_sum_formula_prop → ∀ G, multi_step_construction G → auxiliary_invertibility_bound G
def power_bound_inequalities_2 : Prop := ideal_membership_prop → abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → power_tower_sum_expansion → gauss_norm_submodule → finsupp_domain_reindex →
  valuation_sum_formula_prop → main_step_subset_bound → main_theorem_witt_vector_valuation_filtration_3_2 → ∀ G, auxiliary_invertibility_bound G → main_effective_bound_statement G

end bounded_height_framework_2.witt_vector_valuation_filtration
