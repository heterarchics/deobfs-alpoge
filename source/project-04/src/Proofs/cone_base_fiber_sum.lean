import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.Cone

private lemma fiber_sum_scaling_cone_fundamental_theory {Y X : Type} (π : Y → X) (S : Set X) (d : ℕ)
    (hd : ∀ x ∈ S, (π ⁻¹' {x}).encard = d) (g : X → ℝ≥0∞) :
    ∑' z : π ⁻¹' S, g (π z) = d * ∑' x : S, g x := by
  let f : π ⁻¹' S → S := fun z => ⟨π z, z.2⟩
  rw [← (Equiv.sigmaFiberEquiv f).tsum_eq, ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  have hg : ∀ z : {z // f z = x}, g (π z.1) = g x := fun z => by
    rw [show π z.1 = x.1 from congrArg Subtype.val z.2]
  simp only [Equiv.sigmaFiberEquiv_apply]
  rw [tsum_congr hg, ENNReal.tsum_const]
  congr 1
  have e : {z // f z = x} ≃ π ⁻¹' {x.1} :=
    { toFun := fun z => ⟨z.1.1, congrArg Subtype.val z.2⟩
      invFun := fun w => ⟨⟨w.1, show π w.1 ∈ S by rw [show π w.1 = x.1 from w.2]; exact x.2⟩,
        Subtype.ext (show π w.1 = x.1 from w.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [ENat.card_congr e, ← Set.encard, hd x.1 x.2]
  simp

theorem main_result_cone_base_condition : cone_base_condition := by
  intro h n X _ U A κ Λ _ hA f hf
  obtain ⟨hpos, hcov, height_invariance_under_field_embedding, -⟩ := h.level X A 0
  obtain ⟨non_splitting_chain, house_zero_eq_zero_house_function_and_theta_polynomials, top_val_eq⟩ := hf
  have hc := (hcov n U).2
  have hπ := height_invariance_under_field_embedding.continuous
  have pullback_pos_def_instance : f ∘ A.proj 0 ∈ (U.pull (A.proj 0)).adjoin_element_reduction_mod_p (Λ ∘ A.proj 0) := by
    refine ⟨fun O σ hσ => ?_, fun z hz => house_zero_eq_zero_house_function_and_theta_polynomials _ hz, ?_⟩
    · exact non_splitting_chain O (A.proj 0 ∘ σ) ⟨hσ.1, hπ.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
    · have hm : ∫⁻ ξ, ∑' x : U.fiber_of_p ξ, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x)) < ⊤ := top_val_eq
      have key : ∀ ξ, ∑' z : A.proj 0 ⁻¹' U.fiber_of_p ξ,
          ‖f (A.proj 0 z)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (A.proj 0 z))) =
            ((A.N 0).index : ℝ≥0∞) * ∑' x : U.fiber_of_p ξ, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x)) :=
        fun ξ => fiber_sum_scaling_cone_fundamental_theory (A.proj 0) (U.fiber_of_p ξ) _ (fun x hx => hc x hx.1)
          (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x)))
      show ∫⁻ ξ, ∑' z : A.proj 0 ⁻¹' U.fiber_of_p ξ,
        ‖f (A.proj 0 z)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (A.proj 0 z))) < ⊤
      rw [lintegral_congr key, lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hm
  obtain ⟨-, -, C, hC⟩ := hA 0 pullback_pos_def_instance
  refine ⟨non_splitting_chain, house_zero_eq_zero_house_function_and_theta_polynomials, C, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ : (A.proj 0 ⁻¹' {x}).Nonempty := by
    rw [← Set.encard_pos, hc x hx]
    exact_mod_cast hpos
  have hz' : A.proj 0 z = x := hz
  simpa [hz'] using hC z (show A.proj 0 z ∈ U.Ω from hz' ▸ hx)

end bounded_height_framework.height_bound_conjectures_2.Cone
