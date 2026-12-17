module
public import Proofs.valuation_height_framework
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2
open diophantine_approximation_height_bounds NumberField MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field

private theorem ht_nonneg_heights_valuations_kahler_3 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : main_estimates_and_descent e P) :
    main_estimates_and_descent e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx

private theorem bounded_monotone_params {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (he : e ≤ e') (hr : r ≤ r') (h : bounded_height_framework.V.height_bound_exists_diophantine_approximation_framework_2 e r t) : bounded_height_framework.V.height_bound_exists_diophantine_approximation_framework_2 e' r' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hr, hz⟩

namespace filtration_data_structure_submodule_filtration_floor_decomposition
variable (X : filtration_data_structure_submodule_filtration_floor_decomposition)

private theorem structure_degree_bound_monotone {g g₁ : ℕ} (h : g ≤ g₁) (hX : X.size_bound_class g) : X.size_bound_class g₁ := by
  obtain ⟨hi, hb, ht, hc, ⟨h1, h2, h3⟩⟩ := hX
  exact ⟨hi, hb, ht, hc.trans h, fun j => approximation_monotone_in_degree_approximation_ring_operations h (h1 j), fun l => approximation_monotone_in_degree_approximation_ring_operations h (h2 l),
    fun i => approximation_monotone_in_degree_approximation_ring_operations h (h3 i)⟩

private theorem property_monotone_nullstellensatz_lift_framework_4 {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (left_kernel_of_one_minus_eps : 0 ≤ J) (hX : X.height_bound_embedding_conditions_and_enumeration g J) : X.height_bound_embedding_conditions_and_enumeration g₁ J := by
  have hm : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) left_kernel_of_one_minus_eps
  exact ⟨fun l => (hX.1 l).trans hm, fun i => (hX.2 i).trans hm⟩

private theorem antitone_in_N_height_bound_descent_and_lift {N N₁ : ℕ} {J : ℝ} (h : N₁ ≤ N) (hX : X.height_bound_algebraic_independence N J) : X.height_bound_algebraic_independence N₁ J := by
  refine ⟨(Nat.cast_le.mpr h).trans hX.1, fun k => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (ht_nonneg_heights_valuations_kahler_3 _)).trans (hX.2 k)

private theorem combined_monotone_in_degree_and_bound {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (hX : X.local_approximation e r) : X.local_approximation e' r' :=
  hX.imp (eval_vanishes_monotone he) (bounded_monotone_params he hr)

end filtration_data_structure_submodule_filtration_floor_decomposition

theorem bound_transfer_under_inequalities : bound_transfer_lemma := by
  intro G G' X g g₁ k J hG hg hg₁ hG' ⟨hsize, h_bound_9, g', hg', height_and_eval_zero, h_last_component_5⟩
  have left_kernel_of_one_minus_eps : 0 ≤ J := (Nat.cast_nonneg _).trans height_and_eval_zero.1
  have h₁ : g₁ ≤ G^[k] g' := hg₁.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hg')
  have h₂ : G (g' + g₁) ≤ G' g' := by
    have hs : g' + g₁ ≤ G^[k + 1] g' := hG.c_plus_8_le_C (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k g') h₁
    exact ((hG.iterate_bound_apply_g hs).trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (by omega) le_rfl)).trans (hG' g' hg')
  have h₃ : G g₁ ≤ G' g :=
    ((hG.iterate_bound_apply_g hg₁).trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (by omega) le_rfl)).trans (hG' g le_rfl)
  have h₄ : J / ((g' + g₁ : ℕ) + 1 : ℝ) ≤ J / (g' + 1 : ℝ) :=
    div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (by positivity) (by push_cast; linarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)])
  refine ⟨X.structure_degree_bound_monotone hg hsize, X.property_monotone_nullstellensatz_lift_framework_4 hg left_kernel_of_one_minus_eps h_bound_9, g' + g₁, by omega, X.antitone_in_N_height_bound_descent_and_lift h₂ height_and_eval_zero,
    fun hx => h_last_component_5 (X.combined_monotone_in_degree_and_bound h₃ h₄ hx)⟩
