import Proofs.witt_vector_filtration_13

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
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
  [DecidableEq κ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (x : valuation_ring_structure p ι S) (𝔅 : Submodule K S)
  (I : spanning_communicator_condition fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d → main_arithmetic_geometry_results p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (edge_point p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (computable_with_exp_bound S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            teichm_ller_lift p _ _ l) G =
        (edge_point p m (valuation_ring_structure.map C (valuation_ring_structure.map C x)) (witt_matrix_column_update p m a k (witt_matrix_generic p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ mv_poly_coeff_submodule 𝔅 →
        2 * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → degree_2 p 1 γ + degree_2 p 1 b ≤ d

def frobenius_ghost_teichmuller : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (x : valuation_ring_structure p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : spanning_communicator_condition fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → bounded_support_index_condition p m B T Q →
  (T + 1) * p ^ m ≤ iterated_power_tower_bounded_height_finiteness p I k →
    ∀ c ∈ ((edge_point p m (valuation_ring_structure.map C x) (witt_matrix_column_update p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) c

def witt_vector_coeff_sigma_weight : Prop := schwarz_lemma_type_witt_vector_valuation_filtration_3 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : computable_with_exp_bound K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)) + teichm_ller_lift p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0

def coefficients_in_submodule_criterion : Prop := witt_vector_coeff_sigma_weight → schwarz_lemma_type_witt_vector_valuation_filtration_3 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : computable_with_exp_bound A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (computable_with_exp_bound A fun _ : ι => m + 1)) + teichm_ller_lift p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z

def evaluation_in_ideal_product : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, derivation_in_unit_ball p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ mv_poly_coeff_submodule 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → degree_2 p 1 γ + degree_2 p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * witt_filter_submodule p K (m + 1) w (c * d : ℕ)

end bounded_height_framework_2.witt_vector_valuation_filtration
