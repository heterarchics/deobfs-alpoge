module
public import Proofs.minimal_poly_frobenius_degree

@[expose] public section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace char_p_frobenius_coefficients

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

theorem approximation_by_constant_function {x : F} (hx : dual_separation_condition k x) (D : derivation_structure_standard_etale_charts k F) {α : place_type_measure_minkowski_constructions k F → F}
    (hα : α ∈ valuation_module k F)
    (h0 : ∀ h ∈ bounded_element_submodule (finsupp_valuation k x - D), ∑ᶠ P : place_type_measure_minkowski_constructions k F, reduce_element k x P (α P * h) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ bounded_functional_submodule D := by
  classical
  obtain ⟨ω, hω, hres⟩ := exists_linear_map_with_valuation_property hx
  set W := finsupp_valuation k x
  by_contra kernel_nonzero
  let α' : valuation_module k F := ⟨α, hα⟩
  have hα' : α' ∉ projective_bounded_module D := fun h => kernel_nonzero (mem_projective_bounded_iff.1 h)
  obtain ⟨η, hη, is_unit_preserved_under_ring_map⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hα' inferInstance
  have generic_point_support : η ∈ (projective_bounded_module D).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun β hβ => by
      have := Submodule.mem_map_of_mem (f := η) hβ
      rwa [is_unit_preserved_under_ring_map, Submodule.mem_bot] at this
  let ω' : Module.Dual k (valuation_module k F) := ω ∘ₗ (valuation_module k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (projective_bounded_module E).dualAnnihilator ↔ E ≤ W := fun E => dual_annihilator_membership_iff.trans
    ((and_iff_right hω.const).trans
      (Iff.trans ⟨fun a β b => a ⟨β, _, b⟩ b, fun a β => a β⟩ (hω.kill E)))
  obtain ⟨P⟩ : Nonempty (place_type_measure_minkowski_constructions k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + scaled_base_point P)).1 (z ▸ zero_mem _) P
  obtain ⟨f, hf⟩ := surjective_onto_annihilator ((m (D ⊓ W)).2 inf_le_right)
    (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (bounded_mono_divisor (inf_le_left (a := D))) _)) generic_point_support) n
  have h_diff_det_3 : f ∈ bounded_element_submodule (W - D) := by
    rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
    · exact zero_mem _
    have := annihilator_shift_by_divisor (hf ▸ generic_point_support) ((mem_divisor_module_iff (D := monomial_weight k f) (inv_ne_zero pair_zero_eq_encode_decode_state)).2 (by
      rw [← p_adic_val_times_p_pow_m (inv_ne_zero pair_zero_eq_encode_decode_state) pair_zero_eq_encode_decode_state, inv_mul_cancel₀ pair_zero_eq_encode_decode_state, valuation_zero_iff_algebraic.2 ⟨1, map_one _⟩]))
    rw [show multiply_by_function_linear_map (multiply_by_function_linear_map ω' f) f⁻¹ = ω' from LinearMap.ext fun β => by simp [eval_multiply_by_function, pair_zero_eq_encode_decode_state], m] at this
    rw [mem_divisor_module_iff pair_zero_eq_encode_decode_state, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  apply hη
  rw [← hf, eval_multiply_by_function]
  change ω (f • α) = 0
  rw [hres _ ((valuation_module k F).smul_mem f hα)]
  simpa [mul_comm] using h0 f h_diff_det_3

end char_p_frobenius_coefficients
