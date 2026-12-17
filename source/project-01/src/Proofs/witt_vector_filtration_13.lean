import Proofs.witt_vector_filtration_6

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms perturbed_point)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]
def index (Γ : ℕ) (I : spanning_communicator_condition fun _ : κ => m + 1) : ℕ := Finsupp.weight (fun v => p ^ v.1.2 * (Γ - 2 * v.1.2)) I
def edge_point [Fintype κ] (x : valuation_ring_structure p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) : computable_with_exp_bound S fun _ : κ => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * teichm_ller_lift p (fun _ : κ => m + 1) S k) Q
def main_arithmetic_geometry_results (Γ θ : ℕ) (x : valuation_ring_structure p ι S) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (𝔅 : Submodule K S) : Prop :=
  ∀ I, index p m Γ I < θ * p ^ m → (shift p m x Q).coeff I ∈ 𝔅
def witt_vector_is_unit (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (c : ℕ) (a : WittVector p S) : Prop :=
  derivation_in_unit_ball p K (m + 1) w c a ∧ ∃ a', a * a' = 1 ∧ derivation_in_unit_ball p K (m + 1) w c a'
def bounded_support_index_condition (B T : ℕ) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) : Prop := ∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
  ∀ I ∈ (edge_point p m (teichm_ller_lift p (fun _ : ι => m + 1) K) (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q).support,
    iterated_power_tower_bounded_height_finiteness p I () ≤ T * p ^ m
def polynomial_membership_product_condition {σ ν : Type} [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ k : ℕ)
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E ≤ k, (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (det_ratio_def ρ)).coeff 0 ^ (E * p ^ m) * Q ∈
    perturbed_point p K (m + 1) θ k (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k
end Defs

def witt_vector_weighted_frobenius : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y B : ℕ), 0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → B ≤ 2 ^ l → y + 4 ≤ l →
  (g + 1) * (3 * l + δ + 10 * g + 30) ≤ 2 ^ y →
    ∃ Q, wit_good_polynomial p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q ∧
      polynomial_membership_product_condition p (2 ^ l) ρ (card ν * (l - y - 4)) (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) Q ∧
      bounded_support_index_condition p (2 ^ l) B (l + g * (10 * g + 15 + y)) Q

def linear_map_laurent_valuation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ : ℕ) (K κ μ : Type) [Field K] [CharP K p] [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ], 2 * m ≤ Γ → ∃ M : (spanning_communicator_condition fun _ : κ => m + 1) → (spanning_communicator_condition fun _ : μ => m + 1) → local_chart_data_theta_series_lie_algebra K (m + 1) (κ × μ),
    (∀ I' I, ∀ b ∈ (M I' I).support, (∀ i, ∑ k, iterated_power_tower_bounded_height_finiteness p b (i, k) = iterated_power_tower_bounded_height_finiteness p I' i) ∧ (∀ k, ∑ i, iterated_power_tower_bounded_height_finiteness p b (i, k) = iterated_power_tower_bounded_height_finiteness p I k) ∧
      index p m Γ I' + 2 * Finsupp.weight (fun v => v.1.2 * p ^ v.1.2) b ≤ index p m Γ I) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (a : Matrix κ μ (WittVector p S)) (I : spanning_communicator_condition fun _ : μ => m + 1),
      (∀ (ι : Type) (x : valuation_ring_structure p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι),
        (edge_point p m x (ν * a) Q).coeff I =
          ∑ I' ∈ (edge_point p m x ν Q).support, (edge_point p m x ν Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)) ∧
      ∀ (x : valuation_ring_structure p κ S) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) κ), (edge_point p m x a Q).coeff I =
        ∑ I' ∈ (shift p m x Q).support, (shift p m x Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)

def phase_map_structure_matrix_quadratic_forms_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (Φ : ℤ → Submodule K S) (ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ), Monotone Φ → (1 : S) ∈ Φ 0 →
  (∀ a b, Φ a * Φ b ≤ Φ (a + b)) →
  let N : ℤ → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  (∀ γ a b, N γ a → N γ b → N γ (a + b) ∧ N γ (-a)) ∧ (∀ γ γ' a b, N γ a → N γ' b → N (γ + γ') (a * b)) ∧
    ∀ (ι : Type) (γ : ι → ℤ) (η : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1)), (∀ l, N (γ l) (η l)) →
      ∀ (I' : spanning_communicator_condition fun _ : ι => m + 1) I, (ev K _ η (monomial I' 1)).coeff I ∈
        Φ (Finsupp.weight ω I - Finsupp.weight (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I')

def formal_inverse_function_exists : Prop := ∀ (A ι : Type) [CommRing A] [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
  (h : ι → MvPolynomial ι A) (B : Matrix ι ι A), Monotone Φ → (1 : A) ∈ Φ 0 →
  (∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) → (∀ i, (h i).coeff 0 = 0 ∧ ∀ a, (h i).coeff a ∈ Φ c) →
  (∀ i j, B i j ∈ Φ c) → B * (Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)) = 1 →
    ∃ g : ι → MvPolynomial ι A, ∀ i, (g i).coeff 0 = 0 ∧ (∀ a, (g i).coeff a ∈ Φ (3 * c * a.degree)) ∧
      (∀ a ∈ (aeval g (h i) - X i).support, t < a.degree) ∧ ∀ a ∈ (aeval h (g i) - X i).support, t < a.degree

def schwarz_lemma_type_witt_vector_valuation_filtration_3 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (A : Finset K) (d t : ℕ) (f : MvPolynomial ι K),
  f.totalDegree ≤ d → card ι * d < A.card * t →
  (∀ a : ι → K, (∀ l, a l ∈ A) → ∀ b ∈ (aeval (fun l => C (a l) + X l) f : MvPolynomial ι K).support, t ≤ b.degree) → f = 0

def ax_hth_main_step : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ B T d c : ℕ) (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq κ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (x : valuation_ring_structure p ι S)
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : spanning_communicator_condition fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → B < p →
  2 * card ι * d < B → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d → bounded_support_index_condition p m B T Q → (∀ l a, derivation_in_unit_ball p K (m + 1) w c (ν l a)) →
  main_arithmetic_geometry_results p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m → (T + 1) * p ^ m ≤ iterated_power_tower_bounded_height_finiteness p I k →
    (edge_point p m x ν Q).coeff I ∈ 𝔅 * witt_filter_submodule p K (m + 1) w (c * d : ℕ)

def ax_hth_extended_step : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) (x : valuation_ring_structure p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : spanning_communicator_condition fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → polynomial_membership_product_condition p m ρ t k Q → (∀ l, derivation_in_unit_ball p K (m + 1) w c (x l) ∧ ∀ a, derivation_in_unit_ball p K (m + 1) w c (v l a)) →
  witt_vector_is_unit p m K w c (witt_eval_hom_witt_vector_polynomial_idioms p K x (det_ratio_def ρ)) → main_arithmetic_geometry_results p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m →
  ∑ a ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p I a + 3 * p ^ m ≤ t * p ^ m → (edge_point p m x v Q).coeff I ∈
    (𝔅 ⊔ eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i.1)) fun a => ∑ l, witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i.1)) * v l a) *
      witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def ax_hth_with_units_step_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (e : ι → ℤ) (x u' t : valuation_ring_structure p ι S) (u : WittVector p S)
  (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : spanning_communicator_condition fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  wit_teichmuller_approximation p m K Q D k e ε N → (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) → (∀ l, t l * u' l = u ^ ε) →
  (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) →
  (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) → witt_vector_is_unit p m K w c u →
  (∀ l, witt_vector_is_unit p m K w c (x l)) → (∀ i, derivation_in_unit_ball p K (m + 1) w c (y i)) → main_arithmetic_geometry_results p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m → u.coeff 0 ^ ((N + δ) * p ^ m) * (edge_point p m x v Q).coeff I ∈
    Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} *
      witt_filter_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def matrix_coefficient_bound_witt_vector_valuation_filtration_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y G s : ℕ) (K S : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (I : spanning_communicator_condition fun _ : Fin N × Fin N => m + 1), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) → (∀ q, q.2 < q.1 → b q = 0) →
  (∀ k, σ k ≤ s) → 2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m → (∀ i, ∑ k, iterated_power_tower_bounded_height_finiteness p I (i, k) ≤ T * p ^ m) →
  (∀ k, ∑ i, iterated_power_tower_bounded_height_finiteness p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, iterated_power_tower_bounded_height_finiteness p I (i, k) + y * p ^ m →
  ∑ k, σ k * ∑ i, iterated_power_tower_bounded_height_finiteness p I (i, k) + s * p ^ m ≤ G * p ^ m →
    v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I 1) ∈
      Submodule.span K {(∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ ((T - 2 * y - 1) * p ^ m)} *
        witt_filter_submodule p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b) (G + N * T : ℕ)

def multi_step_construction (G : ℕ → ℕ → ℕ) : Prop := ∀ m d : ℕ, ∃ e ≤ G m d, ∀ (p : ℕ) [Fact p.Prime], G m d < p →
  ∀ (K S ι : Type) [Field K] [CharP K p] [Infinite K] [CommRing S] [Algebra K S] [Fintype ι] [DecidableEq ι]
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (x : valuation_ring_structure p ι S) (𝔅 : Submodule K S) (l : ι) (t : ℕ), Q ≠ 0 → (∀ a ∈ Q.support, ∀ i, iterated_power_tower_bounded_height_finiteness p a i ≤ d * p ^ m) →
    (∀ I, degree_2 p 1 I ≤ ((card ι - 1) * d + 1 : ℕ) → (shift p m x Q).coeff I ∈ 𝔅) →
    (x l).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(x l).coeff 0 ^ ((e + t) * p ^ m)} *
      witt_filter_submodule p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((x l).coeff 0)) (G m d * (t + 1) : ℕ) ⊔
      𝔅 * witt_filter_submodule p K (m + 1) x (G m d * (t + 1) : ℕ)

def main_theorem_hypotheses_witt_verschiebung_filtration : Prop := wit_pigeonhole_existence → wit_coefficient_interpolation → witt_vector_weighted_frobenius
def witt_truncation_weight : Prop := phase_map_structure_matrix_quadratic_forms_2 → linear_map_laurent_valuation
def main_theorem_chain_three_ax_hth : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → schwarz_lemma_type_witt_vector_valuation_filtration_3 → ax_hth_main_step
def main_theorem_chain_four : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → linear_map_laurent_valuation → formal_inverse_function_exists → ax_hth_extended_step
def main_theorem_chain_five : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → linear_map_laurent_valuation → ax_hth_with_units_step_witt_vector_valuation_filtration_3_2
def multidegree_valuation : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → (∀ a, derivative_decomposition_number_field_approximation_and_witt_vectors a (step_three a 1)) →
  multi_step_construction fun m d => step_three (m + 2) 2 d

end bounded_height_framework_2.witt_vector_valuation_filtration
