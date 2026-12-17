module
public import Proofs.absolute_value_height_bound
public import Proofs.multiplicative_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem logHeight_normalize_by_nonzero_value {F κ : Type} [Field F] [NumberField F] [Finite κ] (P : κ → F)
    (i₀ : κ) (hP₀ : P i₀ ≠ 0) :
    logHeight (fun o : Option κ => o.elim 1 fun i => P i / P i₀) = logHeight P := by
  have := Fintype.ofFinite κ
  set Q : Option κ → F := fun o => o.elim (P i₀) P
  have aeval_scaling_homogeneous_norm_and_integral_dependence : (P i₀)⁻¹ • Q = fun o : Option κ => o.elim 1 fun i => P i / P i₀ := by
    funext o
    cases o with
    | none => simp [Q, hP₀]
    | some i => simp [Q, div_eq_inv_mul]
  rw [← aeval_scaling_homogeneous_norm_and_integral_dependence, logHeight_smul_eq_logHeight Q (inv_ne_zero hP₀)]
  apply le_antisymm
  · convert logHeight_comp_le (fun o : Option κ => o.elim i₀ id) P using 2
    funext o
    cases o <;> rfl
  · exact logHeight_comp_le some Q

theorem schmidt_subspace_bounding_height {F κ : Type} [Field F] [NumberField F] [Finite κ]
    {L S : ℕ} (A : Fin (L + 1) → MvPolynomial κ ℤ) (hA : ∀ j, bounded_height_number_field_structure S (A j)) (P : κ → F)
    (i₀ : κ) (hP₀ : P i₀ ≠ 0) (y : F) (hlead : aeval (fun i => P i / P i₀) (A (Fin.last L)) ≠ 0)
    (hy : ∑ j, aeval (fun i => P i / P i₀) (A j) * y ^ (j : ℕ) = 0) :
    logHeight₁ y ≤
      finrank ℚ F * Real.log (L + 1) + S * logHeight P + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have bounded_integral_power_and_root :=
    bounded_height_framework.V.homogeneous_aeval_and_localization.logHeight_one_root_bound (fun j => aeval (fun i => P i / P i₀) (A j)) hlead y hy
  have complex_sign_to_zmod2 := log_height_bound_schmidt_bunnell_jacobian_2 A hA (fun i => P i / P i₀)
  rw [logHeight_normalize_by_nonzero_value P i₀ hP₀] at complex_sign_to_zmod2
  rw [hcard] at bounded_integral_power_and_root
  linarith

end valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
