module
public import Proofs.dual_transfer_property

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace dual_valuation_lifting_dual_space_heights
open NumberField
open scoped NNReal

public theorem dual_instance_dual_height_one_spectrum_transfer : dual_transfer_property := by
  intro h_log_inequality frobenius_twist_evaluation L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g s v T S ratio_le_sum_cross hT
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q F).injective
  obtain ⟨hfin, homogeneous_poly_norm_bound_variety_ideal_tools⟩ := frobenius_twist_evaluation L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin (S ∪ Finset.univ.image T) ∅
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let b₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  let a₁ : L₁ →+* dual_algebraic_closure_Q := algebraMap L₁ dual_algebraic_closure_Q
  have hab₁ : a₁.comp b₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, bound_exponent⟩ := homogeneous_poly_norm_bound_variety_ideal_tools L₁ b₁ a₁ hab₁
  obtain ⟨ψ₁, h_psi1_prop, hψ₁, h_psi_bound⟩ := bound_exponent K₁ hK₁
  have hS₁ : ∀ z ∈ (S ∪ Finset.univ.image T : Finset F), z ∈ ψ₁.fieldRange := by
    intro z hz
    rw [h_psi_bound]
    exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
      (show (L₁ : Set dual_algebraic_closure_Q) ⊆ Set.range a₁ from fun c hc => ⟨⟨c, hc⟩, rfl⟩))) (hS hz)
  choose T₁ hT₁ using fun i => RingHom.mem_fieldRange.mp (hS₁ (T i) (by simp))
  have h_indep_family : ψ₁ ∘ T₁ = T := funext hT₁
  have hB₁ : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L₁ T₁ := (h_log_inequality L₁ K₁ F a₁ ψ₁ h_psi1_prop g 0 T₁).1.mpr (by rw [h_indep_family]; exact hT)
  haveI : FiniteDimensional (IntermediateField.adjoin L₁ (Set.range T₁)) K₁ := hB₁.2
  let witt_frobenius_correction_poly := Module.finBasis (IntermediateField.adjoin L₁ (Set.range T₁)) K₁
  let bQ := Module.finBasis ℚ L₁
  let f : L₁ →+* F := (algebraMap dual_algebraic_closure_Q F).comp a₁
  let G : Finset F := Finset.univ.image (fun i => ψ₁ (T₁ i)) ∪ Finset.univ.image (fun k => ψ₁ (witt_frobenius_correction_poly k)) ∪
    Finset.univ.image (fun k => f (bQ k))
  obtain ⟨quaternion_lie_algebra_lift, π, h_log_height_7, hπ, -, -, complex_sign_to_zmod2⟩ := ratio_le_sum_cross.level G
  have h_lie_algebra_lift : ∀ c : L₁, f c ∈ quaternion_lie_algebra_lift := by
    intro c
    rw [← bQ.sum_repr c, map_sum]
    exact sum_mem fun k _ => by
      rw [map_rat_smul]
      exact SubfieldClass.qsmul_mem quaternion_lie_algebra_lift _ (h_log_height_7 (by simp [G]))
  have h_psi_in_lie_algebra : ∀ y : K₁, ψ₁ y ∈ quaternion_lie_algebra_lift := by
    let P : IntermediateField L₁ K₁ := (quaternion_lie_algebra_lift.comap ψ₁).toIntermediateField fun c => by
      show ψ₁ (algebraMap L₁ K₁ c) ∈ quaternion_lie_algebra_lift
      rw [← RingHom.comp_apply, h_psi1_prop.1]
      exact h_lie_algebra_lift c
    have hM : IntermediateField.adjoin L₁ (Set.range T₁) ≤ P := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact h_log_height_7 (by simp [G])
    intro y
    rw [← witt_frobenius_correction_poly.sum_repr y, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (hM (witt_frobenius_correction_poly.repr y k).2) (h_log_height_7 (by simp [G]))
  let L' : IntermediateField ℚ dual_algebraic_closure_Q := L₁ ⊔ IntermediateField.adjoin ℚ {π}
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {π}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral π)
  haveI : FiniteDimensional ℚ L' := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField L' := ⟨⟩
  have h_le_sup_left_2 : L₁ ≤ L' := le_sup_left
  have h_pi_mem_l : π ∈ L' := (le_sup_right : IntermediateField.adjoin ℚ {π} ≤ L₁ ⊔ IntermediateField.adjoin ℚ {π})
    (IntermediateField.mem_adjoin_simple_self ℚ π)
  have alg_map_mem_lift : ∀ c : L', algebraMap dual_algebraic_closure_Q F (c : dual_algebraic_closure_Q) ∈ quaternion_lie_algebra_lift := by
    let Q : IntermediateField ℚ dual_algebraic_closure_Q := (quaternion_lie_algebra_lift.comap (algebraMap dual_algebraic_closure_Q F)).toIntermediateField fun r => by
      show algebraMap dual_algebraic_closure_Q F (algebraMap ℚ dual_algebraic_closure_Q r) ∈ quaternion_lie_algebra_lift
      rw [eq_ratCast (algebraMap ℚ dual_algebraic_closure_Q) r, map_ratCast]
      exact SubfieldClass.ratCast_mem quaternion_lie_algebra_lift r
    have hQ : L' ≤ Q := sup_le (fun c hc => h_lie_algebra_lift ⟨c, hc⟩) (IntermediateField.adjoin_simple_le_iff.mpr hπ)
    exact fun c => hQ c.2
  let b : L →+* L' := a.codRestrict L' fun x => h_le_sup_left_2 (hra ⟨x, rfl⟩)
  let a' : L' →+* dual_algebraic_closure_Q := algebraMap L' dual_algebraic_closure_Q
  have hab : a'.comp b = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, cubic_diophantine_bound_for_helper_fn⟩ := homogeneous_poly_norm_bound_variety_ideal_tools L' b a' hab
  obtain ⟨ψ', h_psi_prop_2, diophantine_bound_2, hrange⟩ := cubic_diophantine_bound_for_helper_fn K' hK'
  refine ⟨L', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, a', ψ', hK', hab,
    h_psi_prop_2, diophantine_bound_2, ?_, ?_⟩
  · intro z hz
    have h1 := hS (show z ∈ ((S ∪ Finset.univ.image T : Finset F) : Set F) by simp [Finset.mem_coe.mp hz])
    have h2 : z ∈ ψ'.fieldRange := by
      rw [hrange]
      exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
        (show (L₁ : Set dual_algebraic_closure_Q) ⊆ Set.range a' from fun c hc => ⟨⟨c, h_le_sup_left_2 hc⟩, rfl⟩))) h1
    exact RingHom.mem_fieldRange.mp h2
  · intro x
    have hx : ψ' x ∈ quaternion_lie_algebra_lift := by
      have h1 : ψ' x ∈ ψ'.fieldRange := RingHom.mem_fieldRange.mpr ⟨x, rfl⟩
      rw [hrange] at h1
      refine (Subfield.closure_le.mpr ?_) h1
      rintro _ (⟨y, rfl⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
      · rw [← hψ₁]
        exact h_psi_in_lie_algebra _
      · exact alg_map_mem_lift c
    by_cases h0 : ψ' x = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨n, hn⟩ := complex_sign_to_zmod2 _ hx h0
      refine ⟨⟨π, h_pi_mem_l⟩ ^ n, ?_⟩
      rw [hn, map_zpow₀, map_zpow₀]
      rfl

end dual_valuation_lifting_dual_space_heights
end bounded_height_framework_2.gaussian_theta_transformations.Dual
