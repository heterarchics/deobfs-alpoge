import Proofs.dual_extension_height

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
open MvPolynomial

variable {ι τ F : Type} [Field F]

private theorem lift_mvpoly_decomposition (ρ : ι → MvPolynomial τ F) (i : ι) :
    lift_poly_to_extended_vars ρ i = ∑ α : (ρ i).support,
      X (.inl ⟨i, α⟩) * rename Sum.inr (monomial α.1 (1 : ℤ)) := by
  simp only [lift_poly_to_extended_vars, rename_monomial]

private theorem eval_lift_at_support_index (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (α : (ρ i).support) :
    Sum.elim (coeff_extraction_map_dual_extension_main_theorem ρ) z (.inl ⟨i, α⟩) = (ρ i).coeff α :=
  rfl

private theorem aeval_lift_eq_eval (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) :
    aeval (Sum.elim (coeff_extraction_map_dual_extension_main_theorem ρ) z) (lift_poly_to_extended_vars ρ i) = eval z (ρ i) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [lift_mvpoly_decomposition, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one, one_mul,
    eval_lift_at_support_index, eval_monomial]

private theorem pderiv_lift_eq_pderiv (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (t : τ) :
    aeval (Sum.elim (coeff_extraction_map_dual_extension_main_theorem ρ) z) (pderiv (Sum.inr t) (lift_poly_to_extended_vars ρ i)) = eval z (pderiv t (ρ i)) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [lift_mvpoly_decomposition, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Derivation.leibniz, pderiv_X_of_ne Sum.inl_ne_inr, smul_zero, add_zero, smul_eq_mul,
    pderiv_rename Sum.inr_injective, map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, pderiv_monomial,
    pderiv_monomial, aeval_monomial, eval_lift_at_support_index, eval_monomial]
  push_cast
  ring

theorem aeval_eval_derivative_identity_main : aeval_eval_and_derivative_identity := by
  intro ι τ F _ _ _ ρ z w i
  refine ⟨aeval_lift_eq_eval ρ z i, fun hw => ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [hw, zero_mul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun t _ => by rw [pderiv_lift_eq_pderiv]

end bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
