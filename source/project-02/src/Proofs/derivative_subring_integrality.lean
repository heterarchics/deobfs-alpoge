import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace opaque_prop_a8_holds
open KaehlerDifferential

variable {E K : Type} [Field E] [Field K] [Algebra E K]

def good_function_structure_probabilistic_independence_bounds (R : Subring K) (κ : K) (ϑ : Ω[K⁄E]) (g : K) : Prop :=
  ∃ e ∈ R, D E K g = (e * κ) • ϑ

theorem integral_polynomial_mul {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g h : K} (hg : g ∈ R) (hh : h ∈ R)
    (hg' : good_function_structure_probabilistic_independence_bounds R κ ϑ g) (hh' : good_function_structure_probabilistic_independence_bounds R κ ϑ h) : good_function_structure_probabilistic_independence_bounds R κ ϑ (g * h) := by
  obtain ⟨e₁, he₁, h₁⟩ := hg'
  obtain ⟨e₂, he₂, h₂⟩ := hh'
  refine ⟨g * e₂ + h * e₁, add_mem (mul_mem hg he₂) (mul_mem hh he₁), ?_⟩
  rw [Derivation.leibniz, h₁, h₂, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem inverse_is_distinguished {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g : K} (hg : g⁻¹ ∈ R)
    (hg' : good_function_structure_probabilistic_independence_bounds R κ ϑ g) : good_function_structure_probabilistic_independence_bounds R κ ϑ g⁻¹ := by
  obtain ⟨e, he, h⟩ := hg'
  refine ⟨-(g⁻¹ ^ 2 * e), neg_mem (mul_mem (pow_mem hg 2) he), ?_⟩
  rw [Derivation.leibniz_inv, h, smul_smul]
  congr 1
  ring

theorem integral_closure_of_adjoin_elements {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {S : Set K}
    (hR : (Algebra.adjoin E S : Set K) ⊆ R) (hS : ∀ s ∈ S, good_function_structure_probabilistic_independence_bounds R κ ϑ s) {g : K}
    (hg : g ∈ Algebra.adjoin E S) : good_function_structure_probabilistic_independence_bounds R κ ϑ g := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e₁, he₁, h₁⟩ := hx
    obtain ⟨e₂, he₂, h₂⟩ := hy
    exact ⟨e₁ + e₂, add_mem he₁ he₂, by rw [map_add, h₁, h₂, ← add_smul, add_mul]⟩
  | mul x y hx' hy' hx hy => exact integral_polynomial_mul (hR hx') (hR hy') hx hy

end opaque_prop_a8_holds

theorem opaque_prop_a8_holds : prop_a8_implication_chain := by
  intro hG hU hV hR hP hS hF hN Φ E _ _ φ ϑ h_threshold_pos z
  have hη : derivative_region φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have homogeneous_submodule_as_span : derivative_region φ.q ⤳ φ.i z := hη ▸ (genericPoint_specializes z).map φ.i.continuous
  have h_deriv_nonzero : Φ.c (derivative_region φ.q) ≠ 0 := (hS Φ (derivative_region φ.q)).1
  have hunit : regular_and_invertible (derivative_region φ.q) (Φ.c (φ.i z) / Φ.c (derivative_region φ.q)) := (hS Φ (φ.i z)).2.2.1 _ homogeneous_submodule_as_span
  obtain ⟨⟨v, frame_derivative_formula, cons_le_sum_pairs⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have mul_small_valuation_stays_small : ∀ a b α β, stalk_eval_at_point φ.q a α → stalk_eval_at_point φ.q b β → stalk_eval_at_point φ.q (a * b) (α * β) := by
    intro a b α β ha hb
    obtain ⟨imaginary_part_inequality, rfl⟩ := (frame_derivative_formula _ _).1 ha
    obtain ⟨hb1, rfl⟩ := (frame_derivative_formula _ _).1 hb
    exact (frame_derivative_formula _ _).2 ⟨mul_mem imaginary_part_inequality hb1, by rw [← map_mul]; rfl⟩
  set κ := v ⟨_, hunit.2.1⟩ with hκ
  have h_nonneg_expression : κ ≠ 0 := (cons_le_sum_pairs _).2 hunit
  have h_extra_bound_9 : stalk_eval_at_point φ.q (Φ.c (φ.i z) / Φ.c (derivative_region φ.q)) κ := (frame_derivative_formula _ _).2 ⟨_, rfl⟩
  have step : ∀ F e, Φ.power_condition (Φ.c (φ.i z)) F e → e ∈ smooth_proper_integral_curve.stalk_image_subring (φ.i z) → ∀ f',
      stalk_eval_at_point φ.q F f' → ∃ e' ∈ smooth_proper_integral_curve.stalk_image_subring z, (regular_and_invertible z e' ↔ regular_and_invertible (φ.i z) e) ∧
        KaehlerDifferential.D E φ.C.field f' = (e' * κ) • ϑ := by
    intro F e group_action_jet_smoothness he f' hf'
    obtain ⟨e', hr_factor, obtain_e_prime, h_exists, -⟩ := (hR φ.C.X Φ.X φ.i).2 z e he
    refine ⟨e', obtain_e_prime, h_exists, h_threshold_pos.2 F (e * (Φ.c (φ.i z) / Φ.c (derivative_region φ.q))) f' (e' * κ) ?_ hf'
      (mul_small_valuation_stays_small _ _ _ _ hr_factor h_extra_bound_9)⟩
    unfold geometric_setup_field_extension_valuation.power_condition at group_action_jet_smoothness ⊢
    rw [group_action_jet_smoothness]
    congr 1
    field_simp
  refine ⟨κ, h_nonneg_expression, h_extra_bound_9, ?_, ?_⟩
  · intro f hf
    obtain ⟨χ, third_component_2⟩ := Φ.elim_2 (φ.i z)
    have h_upper_tail_sup_3 : derivative_region φ.q ∈ χ.U := homogeneous_submodule_as_span.mem_open χ.U.isOpen third_component_2
    obtain ⟨t, ρ, hres⟩ := ((hF Φ E φ) χ.toaffine_cover_pair).1 h_upper_tail_sup_3
    obtain ⟨-, hW, hadj, -⟩ := ((hF Φ E φ) χ.toaffine_cover_pair).2 t ρ hres
    have h_monomial_in : genericPoint φ.C.X ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := by
      show φ.i (genericPoint φ.C.X) ∈ χ.U
      rw [← hη]
      exact h_upper_tail_sup_3
    have h_witness_141 : z ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := third_component_2
    have h_witness_22 := hG.sections' E φ.C.X φ.C.hom ((TopologicalSpace.Opens.map φ.i.base).obj χ.U) h_monomial_in
    have hsub : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) ⊆ smooth_proper_integral_curve.stalk_image_subring z := by
      intro g hg
      rw [hadj] at hg
      exact (h_witness_22.2.1 g).1 hg z h_witness_141
    have hgen : ∀ s ∈ Set.range ρ, opaque_prop_a8_holds.good_function_structure_probabilistic_independence_bounds (smooth_proper_integral_curve.stalk_image_subring z) κ ϑ s := by
      rintro _ ⟨a, rfl⟩
      have pair_weight_measure_pos := ((hU Φ.X).2.2 χ.U χ.mem a (φ.i z) third_component_2).1
      obtain ⟨e, he, group_action_jet_smoothness⟩ := (hS Φ (φ.i z)).2.2.2 _ pair_weight_measure_pos
      obtain ⟨e', coroot_commutes_with_other_e, -, hD⟩ := step _ e group_action_jet_smoothness he (ρ a) (hres.2.2 a)
      exact ⟨e', coroot_commutes_with_other_e, hD⟩
    obtain ⟨s, h_log_sum_bound, hs0, h_inv_in_b, h_approx_transfer⟩ := (h_witness_22.2.2 hW).1 z h_witness_141 f hf
    rw [← hadj] at h_log_sum_bound h_approx_transfer
    have hgs := opaque_prop_a8_holds.integral_closure_of_adjoin_elements hsub hgen h_log_sum_bound
    have h_integral_closure_adjoin := opaque_prop_a8_holds.integral_closure_of_adjoin_elements hsub hgen h_approx_transfer
    have hfe : f = s * f * s⁻¹ := by field_simp
    rw [hfe]
    exact opaque_prop_a8_holds.integral_polynomial_mul (hsub h_approx_transfer) h_inv_in_b h_integral_closure_adjoin (opaque_prop_a8_holds.inverse_is_distinguished h_inv_in_b hgs)
  · obtain ⟨F, hF', e, group_action_jet_smoothness, h_u_distinct⟩ := (hN Φ E φ).1 z
    obtain ⟨f', h_exists_f, h_f_exists_4, -, -⟩ := (hR φ.C.X Φ.X φ.i).2 z F hF'
    obtain ⟨e', -, h_exists, hD⟩ := step F e group_action_jet_smoothness h_u_distinct.2.1 f' h_exists_f
    exact ⟨f', h_f_exists_4, e', h_exists.2 h_u_distinct, hD⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
