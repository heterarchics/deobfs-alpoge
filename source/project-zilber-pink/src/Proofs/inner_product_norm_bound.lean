import Proofs.trace_valuation_height_bound
import Proofs.ring_hom_evaluation_commutes

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open Fintype (card)

namespace inner_product_norm

theorem inner_product_norm_bound {N m : ℕ} (hN : 1 ≤ N) (hm : m ≠ 0) (B : ℝ) (a b : Fin N → ℂ)
    (ha : ∀ j, ‖a j‖ ≤ 2 * Real.exp (m * B)) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖∑ j, a j * b j‖ ≤ (2 * N * Real.exp B) ^ m := by
  have h1 : ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := by
    refine (_root_.norm_sum_le _ _).trans ?_
    calc ∑ j, ‖a j * b j‖ ≤ ∑ _j : Fin N, 2 * Real.exp (m * B) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc ‖a j‖ * ‖b j‖ ≤ (2 * Real.exp (m * B)) * 1 :=
                mul_le_mul (ha j) (hb j) (norm_nonneg _) (by positivity)
            _ = 2 * Real.exp (m * B) := mul_one _
      _ = N * (2 * Real.exp (m * B)) := by simp
  have h2 : (2 * N : ℝ) ≤ (2 * N) ^ m := le_self_pow₀ (by norm_cast; omega) hm
  calc ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := h1
    _ = (2 * N) * Real.exp B ^ m := by rw [Real.exp_nat_mul]; ring
    _ ≤ (2 * N) ^ m * Real.exp B ^ m := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 * N * Real.exp B) ^ m := (mul_pow _ _ _).symm

end inner_product_norm

open inner_product_norm in
theorem main_hypothesis_chain_as_theorem : inner_product_norm := by
  intro h_eval_formulas q_exists evaluate_at_onepoint limit_of_frobenius_twists F γ σ E _ _ _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c B R y z q t₀ h_total_degree_bound_7 D ω hW hN hy hq hD h_d_eq_eval hω
    h_tau_4 t ϑ hreg b
  obtain ⟨π, hπ⟩ : ∃ π : E →ₗ[F] F, ∀ a, π a = Algebra.trace F E (ω * (algebraMap F E (D : F) * a)) :=
    ⟨Algebra.trace F E ∘ₗ LinearMap.mulLeft F ω ∘ₗ LinearMap.mulLeft F (algebraMap F E (D : F)), fun _ => rfl⟩
  have h_trace_comp : (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) = π ∘ z b :=
    funext fun k => (hπ (z b k)).symm
  have h_kaehler_diff_mem := ring_hom_evaluation_commutes.S_preserved_under_ring_hom 𝒮 (algebraMap F E) hreg
  have h_derivative_vanishing : 𝒮.pderivative_vanishing_condition ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (z b) :=
    (hW.2.2.2 E (algebraMap F E ∘ t) (algebraMap F E ϑ) h_kaehler_diff_mem b).1
  refine ⟨h_trace_comp ▸ (h_eval_formulas F E γ σ s r 𝒮 ρ π c t ϑ).2 (z b) h_derivative_vanishing, fun I v hI boolean_component_weight l => ?_⟩
  rw [h_trace_comp] at boolean_component_weight ⊢
  have hIE : 𝒮.next_lead_determinant (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) I ≠ 0 := by
    rw [ring_hom_evaluation_commutes.left_inverse_submatrix_commutes_with_ring_hom]
    exact (map_ne_zero _).2 hI
  obtain ⟨u, hu⟩ := ring_hom_evaluation_commutes.exists_solution_of_nonzero 𝒮 hIE (z b)
  have h_equiv_2 : ∀ l', 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (π ∘ z b) (π ∘ u)) l' =
      π (𝒮.partial_derivative_log_ratio (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l') := by
    intro l'
    rw [(h_eval_formulas F E γ σ s r 𝒮 ρ π c t ϑ).1 (Sum.elim (z b) u) l', Sum.comp_elim]
  have hvu : π ∘ u = v := ring_hom_evaluation_commutes.solution_uniqueness_ring_hom_evaluation_commutes 𝒮 hI (π ∘ z b)
    (fun j => by rw [h_equiv_2, hu j, map_zero]) boolean_component_weight
  rw [← hvu, h_equiv_2, hπ]
  set x := algebraMap F E (D : F) *
    𝒮.partial_derivative_log_ratio (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l
  obtain ⟨e, f, he, hff, hfi, hx⟩ := q_exists F γ σ E s r n N 𝒮 ρ c B y z q t₀ h_total_degree_bound_7 D hW hN hy hq hD h_d_eq_eval t ϑ hreg b I u
    hI hu l
  refine ⟨fun w hw => evaluate_at_onepoint F E w n N x ω e f (fun k j => (he k j).1) (fun k j => hff k j w hw) hω hx,
    fun w hw => ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (Nat.succ_pos n)) hN
  refine limit_of_frobenius_twists F E w n x ω (fun k => ∑ j, e k j * algebraMap F E (f k j)) (2 * N * Real.exp B) R (by positivity)
    (fun τ hτ => ⟨fun k => ?_, h_tau_4 τ⟩) hx
  rw [map_sum]
  simp only [map_mul]
  refine inner_product_norm_bound hN1 (by omega) B _ _ (fun j => (he k j).2 τ) (fun j => ?_)
  have := hfi k j w hw
  rw [← hτ, InfinitePlace.apply] at this
  exact this

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2
