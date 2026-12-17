module
public import Proofs.cone_height_bounds
public import Proofs.height_degree_formula

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module

private lemma log_height_scales_by_degree_gaussian_theta_transformations {F M ι : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [Finite ι] (x : ι → F) :
    logHeight (fun i => algebraMap F M (x i)) = finrank F M * logHeight x := by
  have := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  rw [← logHeight_comp_equiv e x, ← logHeight_comp_equiv e (fun i => algebraMap F M (x i)),
    logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  have h := bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.mul_height_degree (F := F) (M := M) (x ∘ e)
  rw [show ((fun i => algebraMap F M (x i)) ∘ e) = fun i => algebraMap F M ((x ∘ e) i) from rfl, h,
    Real.log_pow]

theorem cone_bound_transfer_holds : cone_bound_transfer_gaussian_theta_transformations := by
  intro 𝒞 g e d ε C H L L' _ _ _ _ _ hd t y hI hΔ ht
  let K := IntermediateField.adjoin L (Set.range y)
  have : FiniteDimensional ℚ K := FiniteDimensional.left ℚ K L'
  have : NumberField K := { }
  let y' : 𝒞.η → K := fun b => ⟨y b, IntermediateField.subset_adjoin L _ ⟨b, rfl⟩⟩
  have h_map_eq : 𝒞.cone_combined_map t y = algebraMap K L' ∘ 𝒞.cone_combined_map t y' := by
    funext i
    rcases i with a | b
    · exact IsScalarTower.algebraMap_apply L K L' (t a)
    · rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ G, aeval (𝒞.cone_combined_map t y) G =
      algebraMap K L' (aeval (𝒞.cone_combined_map t y') G) := fun G => by
    rw [h_map_eq, aeval_algebraMap_apply (R := ℤ) L']
  have hinj : Function.Injective (algebraMap K L') := (algebraMap K L').injective
  have hadj : IntermediateField.adjoin L (Set.range y') = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    congr 1
    ext z
    simp [y']
  have hfin : finrank ℚ L' = finrank ℚ K * finrank K L' :=
    (Module.finrank_mul_finrank ℚ K L').symm
  have hKL : 0 < finrank K L' := Module.finrank_pos
  have h_log_le_linear : finrank ℚ K ≤ d := le_trans (by rw [hfin]; exact Nat.le_mul_of_pos_right _ hKL) hd
  have key := H L K h_log_le_linear t y' hadj
    (fun G hG => hinj (by rw [← homogeneous_form_eval_diophantine_approximation_main_2, hI G hG, map_zero]))
    (by
      obtain ⟨α, hα⟩ := hΔ
      exact ⟨α, fun h => hα (by rw [homogeneous_form_eval_diophantine_approximation_main_2, h, map_zero])⟩) ht
  have hW : (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) =
      fun f => algebraMap K L' (aeval (𝒞.cone_combined_map t y') (𝒞.W f)) := funext fun f => homogeneous_form_eval_diophantine_approximation_main_2 _
  have hh : logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L' =
      logHeight (fun f => aeval (𝒞.cone_combined_map t y') (𝒞.W f)) / finrank ℚ K := by
    rw [hW, log_height_scales_by_degree_gaussian_theta_transformations, hfin, Nat.cast_mul]
    field_simp
  change (g : ℝ) * _ / _ ≤ _
  rw [mul_div_assoc, hh, ← mul_div_assoc]
  exact key

end bounded_height_framework.gaussian_theta_transformations
