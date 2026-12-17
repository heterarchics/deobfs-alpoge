import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}

private def mk_equiv_from_automorphism (C : derivation_interpolation_data L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : FieldIsomorphism Ω F F where
  σ := C.ρ γ
  τ := γ.toRingEquiv
  comm c := C.aeval_intertwining γ c

private theorem y_prime_construction (hC : conjecture_bundle_reduced_basis_valuation) (hD : kappa_formula_for_linear_shift) (C : derivation_interpolation_data L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (y : valuation_subring_data_reduced_basis_valuation Ω F) (hy : y.upper_tail_sup 0 C.X.x) (hK : C.X.K y ≠ 0) :
    let y' := y.map_3 (mk_equiv_from_automorphism C γ)
    y'.upper_tail_sup 0 C.X.x ∧ C.X.K y' ≠ 0 ∧ y'.val C.X.x = γ (y.val C.X.x) := by
  intro y'
  have hT := hC.frame_place_compat Ω F F (mk_equiv_from_automorphism C γ) y
  have hσ : ∀ f, (mk_equiv_from_automorphism C γ).σ f = C.ρ γ f := fun _ => rfl
  have hτ : ∀ c, (mk_equiv_from_automorphism C γ).τ c = γ c := fun _ => rfl
  have hfix := C.fix γ
  obtain ⟨hx, -, h_nf_bounds⟩ := hD Ω F C.X y
  obtain ⟨-, -, h_witness_41⟩ := hD Ω F C.X y'
  have hx0 : C.X.x ≠ 0 := by simpa using hx 0
  refine ⟨?_, ?_, ?_⟩
  · right
    have h1 := (hT C.X.x).1
    rw [hσ, hfix] at h1
    rw [show y' = y.map_3 (mk_equiv_from_automorphism C γ) from rfl, h1]
    exact (y.iff_le_valuation hx0).1 hy
  · set v := y.val C.X.x
    have he : y.upper_tail_sup 1 (C.X.x - algebraMap Ω F v) := y.val_residue_exists hC.val_residue_approx hy
    have kernel_nonzero : C.X.x - algebraMap Ω F v ≠ 0 := sub_ne_zero.mpr (hx v)
    have add_order_eq_n : 1 ≤ y.to_fin_conversion (C.X.x - algebraMap Ω F v) := (y.iff_le_valuation kernel_nonzero).1 he
    have group_convolution_form : ∀ c : Ω, C.X.x - algebraMap Ω F c = (1 : Ω) • C.X.x + algebraMap Ω F (-c) := by
      intro c; rw [one_smul, map_neg, sub_eq_add_neg]
    have h0 : y.to_fin_conversion ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) ≠ 0 := by
      rw [← group_convolution_form]; omega
    have homogeneous_component_preserved_under_move : C.ρ γ ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) =
        (1 : Ω) • C.X.x + algebraMap Ω F (-γ v) := by
      simp only [one_smul]
      rw [map_add, hfix, C.aeval_intertwining, map_neg]
    have h2 := (hT ((1 : Ω) • C.X.x + algebraMap Ω F (-v))).1
    rw [hσ, homogeneous_component_preserved_under_move] at h2
    have h3 : y'.to_fin_conversion ((1 : Ω) • C.X.x + algebraMap Ω F (-γ v)) ≠ 0 := by
      rw [show y' = y.map_3 (mk_equiv_from_automorphism C γ) from rfl, h2]; exact h0
    rw [h_witness_41 1 (-γ v) one_ne_zero h3, show y' = y.map_3 (mk_equiv_from_automorphism C γ) from rfl, h2,
      ← h_nf_bounds 1 (-v) one_ne_zero h0]
    exact hK
  · have h1 := (hT C.X.x).2
    rw [hσ, hfix, hτ] at h1
    exact h1

theorem main_result_valuation_residue_field_approximation : galois_stable_finset_statement := by
  intro hC hD L Ω F _ _ _ _ _ _ t _ C
  let B₀ : Finset Ω := ((C.X.K).support.filter fun y => y.upper_tail_sup 0 C.X.x).image fun y => y.val C.X.x
  refine ⟨insert 0 (insert 1 B₀), ⟨(0, 1), by simp [Finset.mem_offDiag]⟩, ?_, ?_⟩
  · intro y hy hK
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK, hy⟩, rfl⟩
  · intro γ a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y_hyp, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨k_nonneg, hK', hv'⟩ := y_prime_construction hC hD C γ y hy0 (Finsupp.mem_support_iff.mp y_hyp)
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    rw [← hv']
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK', k_nonneg⟩, rfl⟩

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
