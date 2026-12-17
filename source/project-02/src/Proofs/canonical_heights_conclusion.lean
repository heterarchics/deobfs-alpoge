import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem trivial_implication_2 : nonarchimedean_place_extension_prop := by
  intro h_ae_linear L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch h_span_ideal A A' h_le_a
  have := hx.closed
  let Q' : Submodule K (W ⧸ A) := A'.map A.mkQ
  let b := Module.finBasis K Q'
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.equivFun.toLinearMap)
  let π : W →ₗ[K] (Fin (finrank K Q') → K) := g ∘ₗ A.mkQ
  have hπ : ∀ v (frame_derivative_formula : v ∈ A'), π v = b.equivFun ⟨A.mkQ v, Submodule.mem_map_of_mem frame_derivative_formula⟩ := fun v frame_derivative_formula => by
    have := LinearMap.congr_fun hg ⟨A.mkQ v, Submodule.mem_map_of_mem frame_derivative_formula⟩
    simpa [π] using this
  have existence_of_differentiable_determinant_function : A' ⊓ LinearMap.ker π = A := by
    apply le_antisymm
    · intro v frame_derivative_formula
      have h0 := LinearMap.mem_ker.mp frame_derivative_formula.2
      rw [hπ v frame_derivative_formula.1] at h0
      have h1 : (⟨A.mkQ v, Submodule.mem_map_of_mem frame_derivative_formula.1⟩ : Q') = 0 :=
        b.equivFun.injective (by rw [h0, map_zero])
      have h2 := congrArg Subtype.val h1
      simpa [Submodule.Quotient.mk_eq_zero] using h2
    · intro v frame_derivative_formula
      refine ⟨h_le_a frame_derivative_formula, LinearMap.mem_ker.mpr ?_⟩
      simp [π, (Submodule.Quotient.mk_eq_zero A).mpr frame_derivative_formula]
  have hsurj : ∀ y, ∃ v ∈ A', π v = y := fun y => by
    obtain ⟨v, frame_derivative_formula, hv'⟩ := Submodule.mem_map.mp (b.equivFun.symm y).2
    refine ⟨v, frame_derivative_formula, ?_⟩
    rw [hπ v frame_derivative_formula]
    have : (⟨A.mkQ v, Submodule.mem_map_of_mem frame_derivative_formula⟩ : Q') = b.equivFun.symm y := Subtype.ext hv'
    rw [this, LinearEquiv.apply_symm_apply]
  have htop : A'.map π = ⊤ := eq_top_iff.mpr fun y _ => by
    obtain ⟨v, frame_derivative_formula, rfl⟩ := hsurj y
    exact Submodule.mem_map_of_mem frame_derivative_formula
  let j : Submodule K (Fin (finrank K Q') → K) → Submodule K W := fun C => A' ⊓ C.comap π
  have h_map_pi : ∀ C, (j C).map π = C := fun C => by
    apply le_antisymm
    · rintro _ ⟨v, frame_derivative_formula, rfl⟩
      exact frame_derivative_formula.2
    · intro y hy
      obtain ⟨v, frame_derivative_formula, rfl⟩ := hsurj y
      exact Submodule.mem_map_of_mem ⟨frame_derivative_formula, hy⟩
  have h_inf_le_ker : ∀ C, A' ⊓ LinearMap.ker π ≤ j C := fun C v frame_derivative_formula =>
    ⟨frame_derivative_formula.1, show π v ∈ C by rw [LinearMap.mem_ker.mp frame_derivative_formula.2]; exact C.zero_mem⟩
  have coeff_tsum_eq : ∀ C, A ≤ j C := fun C v frame_derivative_formula => h_inf_le_ker C (existence_of_differentiable_determinant_function.symm ▸ frame_derivative_formula)
  have h_j_sup_join : ∀ C, ∀ w ∈ A', j (C ⊔ K ∙ π w) = j C ⊔ K ∙ w := fun C w hw => by
    apply le_antisymm
    · intro v frame_derivative_formula
      have hv' : π v ∈ C ⊔ K ∙ π w := frame_derivative_formula.2
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine Submodule.mem_sup.mpr ⟨v - a • w, ⟨A'.sub_mem frame_derivative_formula.1 (A'.smul_mem a hw), ?_⟩, a • w,
        Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, by abel⟩
      show π (v - a • w) ∈ C
      rw [map_sub, map_smul, ← hyz]
      simpa using hy
    · refine sup_le (inf_le_inf_left _ (Submodule.comap_mono le_sup_left)) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨hw, (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _) : π w ∈ C ⊔ K ∙ π w)⟩
  have h_rank_additivity : ∀ C, finrank K (j C) = finrank K A + finrank K C := fun C => by
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (j C))
    rw [LinearMap.range_domRestrict, h_map_pi] at h1
    have h3 : j C ⊓ LinearMap.ker π = A := by
      apply le_antisymm
      · intro v frame_derivative_formula
        rw [← existence_of_differentiable_determinant_function]
        exact ⟨frame_derivative_formula.1.1, frame_derivative_formula.2⟩
      · intro v frame_derivative_formula
        exact ⟨coeff_tsum_eq C frame_derivative_formula, (existence_of_differentiable_determinant_function.symm ▸ frame_derivative_formula : v ∈ A' ⊓ LinearMap.ker π).2⟩
    have h2 : finrank K (LinearMap.ker (π.domRestrict (j C))) = finrank K A := by
      rw [LinearMap.ker_domRestrict]
      have e := (Submodule.equivMapOfInjective (j C).subtype Subtype.val_injective
        ((LinearMap.ker π).comap (j C).subtype)).finrank_eq
      rw [Submodule.map_comap_subtype, h3] at e
      exact e
    omega
  have hj0 : j ⊥ = A := by
    simp only [j, Submodule.comap_bot]
    exact existence_of_differentiable_determinant_function
  obtain ⟨G', E, hG', reduce_polynomial_identity_to_S⟩ := h_ae_linear L Ω K t x ht hx W (Fin (finrank K Q') → K) G A' π
  refine ⟨finrank K Q', G', D + E, j, ⟨by rw [hG' h_span_ideal.span, htop], ⟨by rw [hj0, sub_self], by rw [hj0, sub_self]⟩,
    fun C w' M' hst => ?_⟩, by simp [j], fun C => ⟨coeff_tsum_eq C, inf_le_left, h_rank_additivity C⟩⟩
  obtain ⟨w, hw, rfl⟩ := hsurj w'
  have h := (reduce_polynomial_identity_to_S (j C) w hw (M' - E) (h_inf_le_ker C) inf_le_left).mpr (by rw [h_map_pi, sub_add_cancel]; exact hst)
  have h' := h_span_ideal.step _ _ _ h
  rw [h_j_sup_join C w hw]
  have e1 : c (j C ⊔ K ∙ w) - c A - (c (j C) - c A) = c (j C ⊔ K ∙ w) - c (j C) := by abel
  have e2 : M' - (D + E) = M' - E - D := by abel
  rw [e1, e2]
  exact ⟨h'.1, by linarith [h'.2]⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
