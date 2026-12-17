module
public import Proofs.valuation_lift_polynomial
public import Proofs.encard_transform_shift_bounds

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {s : graph_data_with_weight_condition} {φ : Type} [Finite φ]
include hG

private theorem hilbert_iancu_auxiliary_data.model_bounded.lift_tower_step {κ : Type} {N : ℕ} {t : hilbert_iancu_auxiliary_data κ N S}
    (ht : t.model_bounded (trivial_size_measure S) (G^[i] b)) {R : Type} [CommRing R] {ν : subadditive_monotone_functional R} {ρ : R →+* S}
    (h : ν.val_approximates_set ρ t.bad_prime_set) : ∃ t₀ : hilbert_iancu_auxiliary_data κ N R, t₀.pair_data_map ρ = t ∧ t₀.model_bounded ν (G^[i + 5] b) := by
  choose χ hχ hχs using fun c => (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩)).basis_change_preserves_F
    hG (ht.eqn c)
  choose τ hτ h_tendsto_8 using fun γ => (h.mono fun x hx => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩)).ghost_is_polynomial_aeval
    hG (ht.trace γ)
  refine ⟨⟨χ, τ⟩, ?_, ⟨hχs, h_tendsto_8⟩⟩
  cases t
  simp only [hilbert_iancu_auxiliary_data.pair_data_map, hχ, hτ]

theorem table_data.model_bounded.lift_tower_step {t : table_data s φ S} (ht : t.model_bounded (trivial_size_measure S) (G^[i] b))
    (hs : s.model_bounded (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : subadditive_monotone_functional R) (ρ : R →+* S), ν.val_approximates_set ρ Z →
        ∃ t₀ : table_data s φ R, t₀.pair_data_map ρ = t ∧ t₀.model_bounded ν (G^[i + 5] b) := by
  refine ⟨(⋃ f, ⋃ η, (t.table f η).bad_prime_set) ∪ ⋃ f, Set.range (t.scale f), ?_, fun R _ ν ρ h => ?_⟩
  · have hη : Nat.card s.extended_vertex_type ≤ G^[i + 15] b := hG.up (hs.extended_vertex_type_card_bound hG) (by omega)
    have h1 : (⋃ f, ⋃ η, (t.table f η).bad_prime_set).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.encard_iUnion_finite_bound (hG.up hφ (by omega)) fun f =>
        hG.encard_iUnion_finite_bound hη fun η => (ht.table f η).encard_bound_shift15 hG hs
    have h2 : (⋃ f, Set.range (t.scale f)).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.encard_iUnion_finite_bound (hG.up hφ (by omega)) fun f =>
        hG.encard_range_finite_bound (hG.up (extended_fiber_index_card_bound hG hs.model.genus_2) (by omega)) _
    exact hG.encard_monotone_iterate_bound (hG.encard_union_iterate_bound h1 h2) (by omega)
  · choose sc eval2_homogeneous_scaling_compatible_embedding_lifting h_scaling_compatible using fun f c =>
      h.fiber_function_constant hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, c, rfl⟩))
    choose tb product_valuation_bound_relation_valuation_construction h_lift_tower using fun f η => hilbert_iancu_auxiliary_data.model_bounded.lift_tower_step hG (ht.table f η)
      (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
    refine ⟨⟨sc, tb⟩, ?_, ⟨h_scaling_compatible, h_lift_tower⟩⟩
    cases t
    simp only [table_data.pair_data_map, eval2_homogeneous_scaling_compatible_embedding_lifting, product_valuation_bound_relation_valuation_construction]

theorem cell_solution_data.model_bounded.lift_tower_step {t : cell_solution_data s φ S} (ht : t.model_bounded (trivial_size_measure S) (G^[i] b))
    (hs : s.model_bounded (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : subadditive_monotone_functional R) (ρ : R →+* S), ν.val_approximates_set ρ Z →
        ∃ t₀ : cell_solution_data s φ R, t₀.pair_data_map ρ = t ∧ t₀.model_bounded ν (G^[i + 5] b) := by
  obtain ⟨combined_structural_conditions_analytic_coordinate_subalgebra, h_combined_conditions, hb⟩ := coefficient_data.model_bounded.lift_tower_step hG ht.base hs
  obtain ⟨polynomial_closure, hZc, hc⟩ := table_data.model_bounded.lift_tower_step hG ht.classes hs hφ
  refine ⟨combined_structural_conditions_analytic_coordinate_subalgebra ∪ polynomial_closure ∪ (⋃ f, Set.range (t.θ f)) ∪ ⋃ f, Set.range (t.M f), ?_, fun R _ ν ρ h => ?_⟩
  · have hd : Nat.card (Fin (fiber_dim_formula s.σ.g 4)) ≤ G^[i + 31] b := hG.fin_card_le_iterated_growth (hG.up
      (fiber_dim_formula_iterate_upper_bound hG (i := i + 2) (hG.up hs.model.genus_2 (by omega)) (hG.iterate_bound_1000 (by norm_num))) (by omega))
    have hφ' : Nat.card φ ≤ G^[i + 31] b := hG.up hφ (by omega)
    have hθ : (⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 32] b : ℕ) :=
      hG.encard_iUnion_finite_bound hφ' fun f => hG.encard_range_finite_bound hd _
    have hM : (⋃ f, Set.range (t.M f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.encard_monotone_iterate_bound (hG.encard_iUnion_finite_bound hφ' fun f => hG.encard_range_finite_bound hd _) (by omega)
    have hbc : (combined_structural_conditions_analytic_coordinate_subalgebra ∪ polynomial_closure ∪ ⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.encard_union_iterate_bound (hG.encard_monotone_iterate_bound (hG.encard_union_iterate_bound h_combined_conditions hZc) (by omega)) hθ
    exact hG.encard_monotone_iterate_bound (hG.encard_union_iterate_bound hbc hM) (by omega)
  · obtain ⟨b₀, hb₀, h_b_zero_exists⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl hx)))
    obtain ⟨c₀, hc₀, h_bound_104⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr hx)))
    choose θ hθ hθs using fun f a =>
      h.fiber_function_constant hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩)))
    choose M hM hMs using fun f a =>
      h.fiber_function_constant hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩))
    refine ⟨⟨b₀, c₀, θ, M⟩, ?_, ⟨h_b_zero_exists, h_bound_104, hθs, hMs⟩⟩
    cases t
    simp only [cell_solution_data.pair_data_map, hb₀, hc₀, hθ, hM]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
