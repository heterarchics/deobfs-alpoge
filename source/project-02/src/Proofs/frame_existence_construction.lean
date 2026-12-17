import Proofs.ultraproduct_fiber_transfer

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open reduced_basis_valuation IntermediateField Filter

namespace frame_existence_construction

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def kernel_of_derivation_frame_existence_construction (D : Derivation k K K) : IntermediateField k K where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def generic_perturbed_map (hL : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Frame k K :=
  ⟨x, Classical.choose (hL.exists_derivation_unit k K x hx), Classical.choose_spec (hL.exists_derivation_unit k K x hx)⟩

theorem frame_existence_frame_existence_construction (hL : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k K] : Nonempty (Frame k K) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : alg_closed_char_zero_with_transcendental_ext k K).finite_type_integral_finitely_generated
  refine ⟨generic_perturbed_map hL x fun c hc => hx ?_⟩
  rw [hc]
  exact isAlgebraic_algebraMap c

end frame_existence_construction

open frame_existence_construction in
theorem main_result_72 : prop_alias_c := by
  intro hL hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_intro_130 X₀
  have hfr : ∀ i, Nonempty (Frame k (F i)) := fun i => frame_existence_frame_existence_construction hL
  have key : ∀ᶠ i in U, ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c := by
    by_contra kernel_nonzero
    rw [← Ultrafilter.eventually_not] at kernel_nonzero
    let Y : ∀ i, Frame k (F i) := fun i => (hfr i).some
    obtain ⟨z, hz⟩ := h_intro_130.gen
    have cubic_diophantine_bound_for_helper_fn : ∀ᶠ i in U, ∀ f ∈ z, (Y i).D (Φ i f) = Φ i (X₀.D f) * (Y i).D (Φ i X₀.x) :=
      (eventually_all_finset z).2 fun f _ => hD I U k₀ F₀ k F φ Φ h_intro_130 X₀ (fun i => (Y i).D) f
    obtain ⟨i, hi1, norm_inv_two_i_complex_le_one, map_inv_three⟩ := (kernel_nonzero.and (hz.and cubic_diophantine_bound_for_helper_fn)).exists
    push Not at hi1
    obtain ⟨c, hc⟩ := hi1
    have existence_of_differentiable_determinant_function : adjoin k (Φ i '' (z : Set F₀)) ≤ kernel_of_derivation_frame_existence_construction (Y i).D := by
      rw [adjoin_le_iff]
      rintro _ ⟨f, hf, rfl⟩
      show (Y i).D (Φ i f) = 0
      rw [map_inv_three f hf, hc, Derivation.map_algebraMap, mul_zero]
    rw [norm_inv_two_i_complex_le_one] at existence_of_differentiable_determinant_function
    have h0 : (Y i).D (Y i).x = 0 := existence_of_differentiable_determinant_function (mem_top (x := (Y i).x))
    rw [(Y i).hD] at h0
    exact one_ne_zero h0
  classical
  refine ⟨fun i => if h : ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c then generic_perturbed_map hL (Φ i X₀.x) h
    else (hfr i).some, ?_⟩
  filter_upwards [key] with i hi
  simp only [hi, ne_eq, not_false_eq_true, implies_true, ↓reduceDIte, generic_perturbed_map]

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
