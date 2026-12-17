import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem main_theorem_implication_of_two_conditions : implication_from_to := by
  intro hC L Ω F _ _ _ _ _ _ t hB X b S M hM F' _ _ _ j hj
  have hV := hM.tocompatible_valuation_axioms
  have valuation_int_part := fun x f => (hC.frame_place_compat _ _ _ j x f).1
  have smul_2 : ∀ (c : Ω) (a : F'), j.σ (c • a) = j.τ c • j.σ a := fun c a => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, j.comm]
  have ge : ∀ (x : valuation_subring_data_reduced_basis_valuation Ω F') a, (x.map_3 j).upper_tail_sup 0 (j.σ a) ↔ x.upper_tail_sup 0 a := fun x a => by
    rw [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, valuation_subring_data_reduced_basis_valuation.upper_tail_sup, valuation_int_part, map_eq_zero]
  have hO : ∀ β a, a ∈ (M.move j).computable_with_exp_bound β ↔ j.σ a ∈ M.computable_with_exp_bound β := fun β a => and_congr_left'
    ⟨fun h => (valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation j).2.forall.mpr fun x hx => (ge x a).mpr (h x hx),
      fun h x hx => (ge x a).mp (h _ hx)⟩
  refine ⟨⟨fun i c => (congrArg _ (j.comm c)).trans (hV.ext i _), fun i i' h => hV.inj (Valuation.ext fun f => ?_),
    fun i f f' h h' => (congrArg _ (map_add j.σ f f')).trans (hV.cast_zmod_add i _ _ h h'),
    fun i f f' h h' => (congrArg _ (map_mul j.σ f f')).trans (hV.cast_zmod_mul i _ _ h h'),
    fun i c => (congrArg _ ((j.comm _).trans (congrArg _ (hj c)))).trans (hV.extend_valuation_algebra_map i c),
    fun i f => hV.extend_valuation_zero i _, fun i y => j.σ.surjective.exists.mp (hV.reduced_surjective i y), fun i => ?_⟩,
    fun β a c c' h h' => ?_, fun β => ?_, fun w hw => ?_⟩
  · obtain ⟨g, rfl⟩ := j.σ.surjective f
    exact DFunLike.congr_fun h g
  · change M.v i (j.σ (j.σ.symm _)) ≤ 1 ∧ M.red i (j.σ (j.σ.symm _)) = _
    rw [j.σ.apply_symm_apply]
    exact hV.frame i
  · have := hM.slope β (j.σ a) (j.τ c) (j.τ c') (smul_2 c a ▸ h) (smul_2 c' a ▸ h')
    rw [← smul_2, ← smul_2, ← finsum_comp _ (valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation j)] at this
    simp only [valuation_int_part] at this
    exact this
  · obtain ⟨h1, h2, h3⟩ := hM.par β
    rw [← j.σ.apply_symm_apply (M.par β)] at h1 h2
    refine ⟨(hO β _).mpr h1, h2, fun hβ => ?_⟩
    obtain ⟨c, c0, c1, e⟩ := j.τ.surjective.exists.mp (h3 hβ)
    refine ⟨c, fun h => c0 (by rw [h, map_zero]), c1, j.σ.injective ?_⟩
    rw [j.comm, ← e, map_mul]
    exact congrArg₂ _ (j.σ.apply_symm_apply _) (j.σ.apply_symm_apply _)
  · obtain ⟨β, h⟩ := hM.centre (w.comap j.σ.symm.toRingHom) (j.τ.surjective.forall.mpr fun c => by
      rw [← j.comm]
      exact (congrArg w (j.σ.symm_apply_apply _)).trans (hw c))
    exact ⟨β, fun a ha => (congrArg w (j.σ.symm_apply_apply a)).ge.trans (h _ ((hO β a).mp ha))⟩

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
