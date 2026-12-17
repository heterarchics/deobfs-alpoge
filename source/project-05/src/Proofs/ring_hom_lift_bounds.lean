module

public import Proofs.sextic_lift_chain

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

private theorem ring_hom_commutes_with_bilinear_form {K L : Type} [Field K] [Field L] (φ : K →+* L)
    (α β γ δ z w : K) :
    φ (bilinear_form_algebraic_height_bounds_2 α β γ δ z w) = bilinear_form_algebraic_height_bounds_2 (φ α) (φ β) (φ γ) (φ δ) (φ z) (φ w) := by
  simp [bilinear_form_algebraic_height_bounds_2]

private theorem lift_triple_exponential_bound {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 ^ (2 * G (G g) + 1) ≤ G' g := by
  have hG := h.1
  have hb : G (G g) ≤ G^[2] g := le_rfl
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.thousand_le_double_iterate g) (by norm_num))
  have h3 : 3 ≤ G^[4] g := le_trans (by norm_num) (hG.up (hG.thousand_le_double_iterate g) (by norm_num))
  exact h.le (hG.two_pow_q_le_C h3 (hG.c_plus_8_le_C (hG.entropy_subadditive h2 hb) h1)) (by norm_num)

theorem lift_implies_complex_interpolation_bound_alias : lift_implies_complex_interpolation_bound := by
  intro G G' hL hD hC hQ hF g S p hS hp hp0 hp1 hp2
  obtain ⟨hinj, hpS, hpd⟩ := hp
  have moller_character_formula : ∀ i, dist_is_bounded_rational g (p i) 0 := fun i => by rw [← hp0]; exact hpd i 0
  have moller_column_decomposition : ∀ i, dist_is_bounded_rational g (p i) 1 := fun i => by rw [← hp1]; exact hpd i 1
  have zero_in_s : (0 : ℂ) ∈ S := by rw [← hp0]; exact hpS 0
  have h_one_mem_3 : (1 : ℂ) ∈ S := by rw [← hp1]; exact hpS 1
  obtain ⟨F, _, _, τ, φ, h_norm_bound_5, h_phi_eq_tau_pow, obtain_result_3_2, h_approx_bound_12⟩ :=
    hQ g S (p 2) hS zero_in_s h_one_mem_3 (hpS 2) hp2 (moller_character_formula 2) (moller_column_decomposition 2)
  choose q hq using fun i => Set.mem_range.mp (obtain_result_3_2 (hpS i))
  have hT : square_norm_difference_property τ (φ ⁻¹' S) := by
    intro x hx y hy
    obtain ⟨t, hdist⟩ := hS _ hx _ hy
    refine ⟨t, φ.injective ?_⟩
    rw [map_mul, h_phi_eq_tau_pow, map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hdist]
    simp
  have h_q_exists_4 : ∀ i, q i ∈ φ ⁻¹' S := fun i => by
    rw [Set.mem_preimage, hq]
    exact hpS i
  have h_q_injective : Function.Injective q := fun i j h => hinj (by rw [← hq, ← hq, h])
  have h_choose_q : ∀ i, ht (q i) ≤ G g := fun i =>
    h_approx_bound_12 _ (by rw [hq]; exact moller_character_formula i) (by rw [hq]; exact moller_column_decomposition i)
  have box_extension_bound : ∀ x ∈ φ ⁻¹' S, ht x ≤ G (G g) → ∀ i, dist_is_bounded_rational (G' g) (φ x) (p i) := by
    intro x hx hxh i
    have hb : (G g : ℝ) ≤ G (G g) := by exact_mod_cast (hL.1.lower_tail_sup _).le
    obtain ⟨t, hdist⟩ := hS _ hx _ (hpS i)
    rw [← hq i]
    refine (hD F τ φ h_phi_eq_tau_pow _ x (q i) hxh ((h_choose_q i).trans hb) ⟨t, ?_⟩).mono (lift_triple_exponential_bound hL g)
    rw [Complex.dist_eq, hq, hdist]
  rcases hF (G g) F τ (φ ⁻¹' S) q h_norm_bound_5 hT h_q_injective h_q_exists_4 h_choose_q with
    cubic_diophantine_bound_for_helper_fn | ⟨α, β, γ, δ, kernel_nonzero, ⟨e, he⟩, hoff⟩
  · left
    intro z hz i
    obtain ⟨x, rfl⟩ := obtain_result_3_2 hz
    exact box_extension_bound x hz (cubic_diophantine_bound_for_helper_fn x hz) i
  right
  have h_solution_exists : ∀ x, bilinear_form_algebraic_height_bounds_2 α β γ δ x (τ x) = 0 →
      bilinear_form_algebraic_height_bounds_2 (φ α) (φ β) (φ γ) (φ δ) (φ x) (starRingEnd ℂ (φ x)) = 0 := fun x h => by
    rw [← h_phi_eq_tau_pow, ← ring_hom_commutes_with_bilinear_form, h, map_zero]
  have hne' : φ α ≠ 0 ∨ φ β ≠ 0 ∨ φ γ ≠ 0 ∨ φ δ ≠ 0 := by
    simpa only [map_ne_zero] using kernel_nonzero
  have height_zero_one_bound : φ (q (e 0)) ≠ φ (q (e 1)) := fun h => by
    simpa using e.injective (h_q_injective (φ.injective h))
  obtain ⟨Γ, hΓ, hon⟩ := hC _ _ _ _ _ _ hne' height_zero_one_bound (h_solution_exists _ (he 0)) (h_solution_exists _ (he 1))
  refine ⟨Γ, hΓ, ⟨e, fun k => ?_⟩, ?_⟩
  · rw [← hq]
    exact hon _ (h_solution_exists _ (he k))
  · rintro z ⟨hz, h_intro_var_9⟩ i
    obtain ⟨x, rfl⟩ := obtain_result_3_2 hz
    exact box_extension_bound x hz (hoff x hz fun h => h_intro_var_9 (hon _ (h_solution_exists x h))) i

end valuation_height_bounds_4.algebraic_height_bounds
