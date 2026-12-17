module
public import Proofs.tower_lifting_bounds

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {s : graph_data_with_weight_condition} {ψ φ : Type} [Finite ψ] [Finite φ]
include hG

theorem pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.lift_tower_step {t : pair_data_linear_recurrence_and_polynomial_bounds S} (ht : t.model_bounded (trivial_size_measure S) (G^[i] b)) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 20] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : subadditive_monotone_functional R) (ρ : R →+* S), ν.val_approximates_set ρ Z →
        ∃ t₀ : pair_data_linear_recurrence_and_polynomial_bounds R, t₀.pair_data_map ρ = t ∧ t₀.model_bounded ν (G^[i + 5] b) := by
  refine ⟨bivariate_coeff_range t.num ∪ bivariate_coeff_range t.den ∪ bivariate_coeff_range t.poly_ring_2 ∪ bivariate_coeff_range t.bivariate_poly ∪
    coeff_range t.n ∪ coeff_range t.term_hdrcwx ∪ coeff_range t.a ∪ bivariate_coeff_range t.χ ∪ {t.lcInv}, ?_, fun R _ ν ρ h => ?_⟩
  · have hu {j : ℕ} {Z W : Set S} (morphism_evaluation_at_points : Z.encard ≤ (G^[j] b : ℕ)) (hW : W.encard ≤ (G^[i + 5] b : ℕ))
        (hj : i + 5 ≤ j) : (Z ∪ W).encard ≤ (G^[j + 1] b : ℕ) :=
      hG.encard_union_iterate_bound morphism_evaluation_at_points (hG.encard_monotone_iterate_bound hW hj)
    have h₂ {q : S[X][Y]} (hq : (trivial_size_measure S).half_module.size q ≤ G^[i] b) :
        (bivariate_coeff_range q).encard ≤ (G^[i + 5] b : ℕ) := (trivial_size_measure S).encard_poly_bivariate_bound hG hq
    have h₁ {q : S[X]} (hq : (trivial_size_measure S).product_ball.size q ≤ G^[i] b) :
        (coeff_range q).encard ≤ (G^[i + 5] b : ℕ) := hG.encard_monotone_iterate_bound ((trivial_size_measure S).encard_poly_univariate_bound hG hq) (by omega)
    have hl : ({t.lcInv} : Set S).encard ≤ (G^[i + 5] b : ℕ) :=
      hG.encard_monotone_iterate_bound (hG.encard_singleton_iterate_bound (i := i) t.lcInv) (by omega)
    exact hG.encard_monotone_iterate_bound (hu (hu (hu (hu (hu (hu (hu (hu (h₂ ht.num) (h₂ ht.den) le_rfl) (h₂ ht.poly_ring_2)
      (by omega)) (h₂ ht.bivariate_poly) (by omega)) (h₁ ht.poly) (by omega)) (h₁ ht.term_hdrcwx) (by omega))
      (h₁ ht.inverse) (by omega)) (h₂ ht.eqn) (by omega)) hl (by omega)) (by omega)
  · obtain ⟨num, hnum, intro_hypothesis_11⟩ := (h.mono fun x hx => by simp [hx]).basis_change_preserves_F hG ht.num
    obtain ⟨den, hden, h_diff_determinant⟩ := (h.mono fun x hx => by simp [hx]).basis_change_preserves_F hG ht.den
    obtain ⟨pc, hpc, h_basis_change_2⟩ := (h.mono fun x hx => by simp [hx]).basis_change_preserves_F hG ht.poly_ring_2
    obtain ⟨omega_matrix_def, hwc, h_basis_change⟩ := (h.mono fun x hx => by simp [hx]).basis_change_preserves_F hG ht.bivariate_poly
    obtain ⟨n, hn, hns⟩ := (h.mono fun x hx => by simp [hx]).ghost_is_polynomial_aeval hG ht.poly
    obtain ⟨w, hw, hws⟩ := (h.mono fun x hx => by simp [hx]).ghost_is_polynomial_aeval hG ht.term_hdrcwx
    obtain ⟨a, ha, map_6⟩ := (h.mono fun x hx => by simp [hx]).ghost_is_polynomial_aeval hG ht.inverse
    obtain ⟨χ, hχ, hχs⟩ := (h.mono fun x hx => by simp [hx]).basis_change_preserves_F hG ht.eqn
    obtain ⟨l, hl, hls⟩ := h.fiber_function_constant hG (i := i) (z := t.lcInv) (by simp)
    refine ⟨⟨num, den, pc, omega_matrix_def, n, w, t.degree_bound_3, a, χ, l⟩, ?_,
      ⟨intro_hypothesis_11, h_diff_determinant, h_basis_change_2, h_basis_change, hns, hws, hG.up ht.degree_bound_3 (by omega), map_6, hχs, hls⟩⟩
    cases t
    simp only [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, hnum, hden, hpc, hwc, hn, hw, ha, hχ, hl]

theorem full_data_linear_recurrence_and_polynomial_bounds.model_bounded.lift_tower_step {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ S} (ht : t.model_bounded (trivial_size_measure S) (G^[i] b))
    (hs : s.model_bounded (G^[i] b)) (hψ : Nat.card ψ ≤ G^[i] b) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : subadditive_monotone_functional R) (ρ : R →+* S), ν.val_approximates_set ρ Z →
        ∃ t₀ : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R, t₀.pair_data_map ρ = t ∧ t₀.model_bounded ν (G^[i + 5] b) := by
  obtain ⟨combined_structural_conditions_analytic_coordinate_subalgebra, h_combined_conditions, hb⟩ := coefficient_data.model_bounded.lift_tower_step hG ht.base hs
  obtain ⟨polynomial_closure, hZc, hc⟩ := table_data.model_bounded.lift_tower_step hG ht.classes hs hφ
  choose small_leading_coefficient h_bound_41 hP using fun f => pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.lift_tower_step hG (ht.pair f)
  refine ⟨combined_structural_conditions_analytic_coordinate_subalgebra ∪ polynomial_closure ∪ (⋃ f, small_leading_coefficient f) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.part x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.coeff_map_4 x.1 x.2.1 x.2.2), ?_, fun R _ ν ρ h => ?_⟩
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.fin_card_le_iterated_growth hs.branch.values
    have hx : Nat.card (φ × Fin s.β.r × Fin s.β.r) ≤ G^[i + 32] b :=
      hG.up (hG.prod_card_le_iterated_growth (hG.up hφ (by omega)) (hG.prod_card_le_iterated_growth hr hr)) (by omega)
    have hU : (⋃ f, small_leading_coefficient f).encard ≤ (G^[i + 31] b : ℕ) :=
      hG.encard_monotone_iterate_bound (hG.encard_iUnion_finite_bound (hG.up hψ (by omega)) h_bound_41) (by omega)
    have h₁ := hG.encard_union_iterate_bound (hG.encard_union_iterate_bound h_combined_conditions hZc) hU
    have h₂ := hG.encard_union_iterate_bound h₁ (hG.encard_range_finite_bound hx fun x => t.part x.1 x.2.1 x.2.2)
    exact hG.encard_monotone_iterate_bound (hG.encard_union_iterate_bound h₂
      (hG.encard_range_finite_bound (hG.up hx (by omega)) fun x => t.coeff_map_4 x.1 x.2.1 x.2.2)) (by omega)
  · obtain ⟨b₀, hb₀, h_b_zero_exists⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx))))
    obtain ⟨c₀, hc₀, h_bound_104⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx))))
    choose P₀ hP₀ choose_witness_4 using fun f =>
      hP f R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨f, hx⟩))))
    choose u hu hus using fun f k l =>
      h.fiber_function_constant hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ ⟨(f, k, l), rfl⟩))
    choose v frame_derivative_formula hvs using fun f k l => h.fiber_function_constant hG (i := i) (Set.mem_union_right _ ⟨(f, k, l), rfl⟩)
    refine ⟨⟨b₀, c₀, P₀, u, v⟩, ?_, ⟨h_b_zero_exists, h_bound_104, choose_witness_4, hus, hvs⟩⟩
    cases t
    simp only [full_data_linear_recurrence_and_polynomial_bounds.pair_data_map, hb₀, hc₀, hP₀, hu, frame_derivative_formula]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
