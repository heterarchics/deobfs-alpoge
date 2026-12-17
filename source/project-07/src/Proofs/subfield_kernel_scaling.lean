module

public import Proofs.hilbert_irreducibility_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

private lemma left_invertible_from_injective_mulVec {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hA : ∀ w : Fin n → K, A.mulVec w = 0 → w = 0) :
    ∃ B : Matrix (Fin n) (Fin m) K, B * A = 1 := by
  have hinj : Function.Injective A.mulVecLin := by
    intro x y hxy
    have h : A.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (hA _ h)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

private lemma mulVec_zero_preserved_under_subfield_embedding {F : Type} [Field F] (E : Subfield F) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) E) (w : Fin n → E) (hw : A.mulVec w = 0) :
    (A.map (E.subtype : E →+* F)).mulVec (fun i => (w i : F)) = 0 := by
  ext i
  have := congrArg (fun x : Fin m → E => ((x i : E) : F)) hw
  simpa [Matrix.mulVec, dotProduct] using this

theorem subfield_kernel_scaling_property : subfield_scaling_property := by
  intro F _ E m n A v boolean_component_weight hAv has_deriv_at_smul_single
  obtain ⟨w, hw0, hw⟩ : ∃ w : Fin n → E, w ≠ 0 ∧ A.mulVec w = 0 := by
    by_contra hcon
    obtain ⟨B, hB⟩ := left_invertible_from_injective_mulVec A
      (fun w hw => by_contra fun h => hcon ⟨w, h, hw⟩)
    have effective_transfer_property_holds : B.map (E.subtype : E →+* F) * A.map (E.subtype : E →+* F) = 1 := by
      rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
    apply boolean_component_weight
    rw [← Matrix.one_mulVec v, ← effective_transfer_property_holds, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  obtain ⟨a, ha⟩ := has_deriv_at_smul_single _ (mulVec_zero_preserved_under_subfield_embedding E A w hw)
  refine ⟨a, ?_, fun i => ?_⟩
  · rintro rfl
    apply hw0
    funext i
    have := congrFun ha i
    simpa using this
  · have := congrFun ha i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact (w i).2

end bounded_height_framework.height_conjectures_and_cross_ratio
