import Proofs.minkowski_diophantine_approx

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
open NumberField Module bounded_height_framework_2.number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski

namespace infinite_place_house_bounds
variable {F : Type} [Field F] [NumberField F]

theorem infinitePlace_le_house (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem house_bound_from_places (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem height_bound_by_sup_place {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : log_house x ≤ Real.log C + Real.log K := by
  unfold log_house
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (house_bound_from_places _ (by positivity) h))

theorem log_degree_le_mahler (hμ : 2 ≤ approximation_constant F) : Real.log (approximation_constant F) ≤ minkowski_log_constant F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem infinite_place_mul (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem infinite_place_sub_triangle_infinite_place_poly_bounds (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end infinite_place_house_bounds

open infinite_place_house_bounds in
theorem linear_combination_height_bound_from_axioms (hR : division_approximation_property_algebraic_number_theory_minkowski) (hC : minkowski_hypotheses) : infinite_place_house_bounds := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ approximation_constant F := (hC F).2.1
  have nonvanishing_log_representation := log_degree_le_mahler hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := height_bound_by_sup_place (x := ζ - c * φ) (by linarith) (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((infinitePlace_le_house _ w).trans (le_max_right _ _)) (by linarith))
    have e : log_house φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * approximation_constant F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (infinitePlace_le_house (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (infinitePlace_le_house (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have H_product_rule := infinite_place_mul w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at H_product_rule
      have hsub := infinite_place_sub_triangle_infinite_place_poly_bounds w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [infinite_place_mul] at hsub
      have hr := hc w
      have beta_ne_zero : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have h_delta_bound_7 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have phi_bound : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤ w (φ : F) * (w (s₀ : F) + approximation_constant F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr beta_ne_zero]
      have graded_eigenvector_fixed : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + approximation_constant F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have rho_inv_mul_eq_one : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have implication_chain_14 : approximation_constant F * w (β : F) ≤ approximation_constant F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans rho_inv_mul_eq_one) (by linarith)
      have galois_division_valuation : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := height_bound_by_sup_place (by linarith) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : log_house β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : log_house s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have phi_preserves_sum_condition : minkowski_log_constant F = Real.log (3 * approximation_constant F) := rfl
    linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
