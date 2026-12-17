module
public import Proofs.schwarz_lemma_wronskian_bound
public import Proofs.fast_growing_iterate_bounds
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open Fintype (card)

namespace schwarz_lemma_core_existence

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.one_mem, ↓reduceDIte]
  exact map_one z.φ

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, ha, hb, z.A.mul_mem ha hb, ↓reduceDIte]
  rw [← map_mul]
  rfl

theorem rel_inv_eq_inv_val {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {a : K} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations])
  have h1 : z.val a * z.val a⁻¹ = 1 := by rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z ha hi, mul_inv_cancel₀ ha0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  exact eq_inv_of_mul_eq_one_right h1

end schwarz_lemma_core_existence

open schwarz_lemma_core_existence in
theorem twelfth_power_schwarz_inequality : axiom_d_twelfth_power_schwarz := by
  intro h_dichotomy G hG _ h_coeff_2 h_extra_36 E g s γ _ c D τ₀ hc hs hD h_tau0_nonneg F _ z w hz hz₀
  have h_g_dominates : g ≤ G g := (hG.lower_tail_sup g).le
  have hτ : card E.τ ≤ G g := hc.1.trans h_g_dominates
  let S : Set E.K := {f | f ∈ gen c ∧ bounded_dependence_with_constant (G g) E.y f}
  have hfin : S.Finite := (h_coeff_2 E (G g) hτ).1.subset fun f hf => hf.2
  have : Fintype S := hfin.fintype
  have hle : G^[4] (G g) ≤ G^[12] g := by
    rw [← Function.iterate_succ_apply]
    exact hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl
  have hmem : ∀ σ : Fin s → E.K, (∀ a, bounded_dependence_with_constant (G g) E.y (σ a)) →
      wronskian_determinant_diophantine_approximation_framework_2_2 D σ ∈ z.A ∧ (wronskian_determinant_diophantine_approximation_framework_2_2 D σ)⁻¹ ∈ z.A := by
    intro σ hσ
    have h := h_extra_36 E (G g) s D σ hτ (hs.trans h_g_dominates) (fun a i => approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (hD a i)) hσ
    exact ⟨hz _ (approximation_monotone_in_degree_approximation_ring_operations hle h.1), hz _ (approximation_monotone_in_degree_approximation_ring_operations hle h.2)⟩
  let j : (Fin s → S) → F := fun σ => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D (Subtype.val ∘ σ))
  let τ₁ : Fin s → S := fun a => ⟨τ₀ a, h_tau0_nonneg a⟩
  have hj : j ≠ 0 := fun h => hz₀ (congrFun h τ₁)
  obtain ⟨σ, h_sigma_exists, hσ⟩ := h_dichotomy F S w s (fun f => z.val f.1) j hj
  refine ⟨Subtype.val ∘ σ, fun a => (σ a).2, fun h => h_sigma_exists ?_, h_sigma_exists, ?_⟩
  · change z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D (Subtype.val ∘ σ)) = 0
    rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  intro b f hf bilinear_form_sub_left
  let f₁ : S := ⟨f, hf, bilinear_form_sub_left⟩
  have h_update_col : Function.update (Subtype.val ∘ σ) b f = Subtype.val ∘ Function.update σ b f₁ :=
    (Function.comp_update Subtype.val σ b f₁).symm
  have hm₁ := hmem (Subtype.val ∘ Function.update σ b f₁) fun a => (Function.update σ b f₁ a).2.2
  have hm₀ := hmem (Subtype.val ∘ σ) fun a => (σ a).2.2
  have complex_sign_to_zmod2 : z.val (derivation_wronskian_ratio_adjugate_derivation_axiom_system D (Subtype.val ∘ σ) b f) = j (Function.update σ b f₁) * (j σ)⁻¹ := by
    rw [derivation_wronskian_ratio_adjugate_derivation_axiom_system, h_update_col, div_eq_mul_inv, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hm₁.1 hm₀.2, rel_inv_eq_inv_val z hm₀.1 hm₀.2 h_sigma_exists]
  have hpos : 0 < w (j σ) := w.pos h_sigma_exists
  rw [complex_sign_to_zmod2, map_mul, map_inv₀, ← div_eq_mul_inv]
  exact ⟨(div_le_one hpos).2 (hσ b f₁).1, fun h1 h2 => (div_lt_one hpos).2 ((hσ b f₁).2 h1 h2)⟩

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
