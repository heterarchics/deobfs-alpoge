import Proofs.schanuel_transfer_props
import Proofs.poly_eval_vanishing

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.schanuel_height_main
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.four_distinct_indices.polynomial_eval_vanishing_transfer

theorem implies_from_schanuel_height_main (hg : poly_eval_specialization) : schanuel_type_property_def := by
  intro F γ σ K _ _ _ _ s r _ _ 𝒮 ρ c e x' threshold_val hT exists_orthogonal_nilpotent_element h_w_nonneg hB hA hρ S' _ _ t ϑ hreg
  obtain ⟨hW, -, kernel_nonzero⟩ := hreg
  have hBs : ∀ l : σ ⊕ Fin r, poly_eval_via_split_hom (algebraMap F S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    kernel_nonzero l (by rw [structure_quotient_projection_lift.submodule_finite_support_basis, h, div_zero])
  have hx' : (fun l => poly_eval_via_split_hom (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) threshold_val (𝒮.A l) /
      poly_eval_via_split_hom (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) threshold_val 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : poly_eval_via_split_hom (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) threshold_val (polynomial_of_mvar_eval 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [eval_auxiliary_polynomial_identity _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := hg F γ (Fin s) K S' c _ threshold_val 𝒮.W _ hT 𝒮.monic exists_orthogonal_nilpotent_element h_w_nonneg hgen t ϑ hW
    rw [eval_auxiliary_polynomial_identity _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : poly_eval_via_split_hom (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) threshold_val
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [poly_eval_via_split_hom, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [eval_at_derivation]
    have h := hg F γ (Fin s) K S' c _ threshold_val 𝒮.W _ hT 𝒮.monic exists_orthogonal_nilpotent_element h_w_nonneg hgen t ϑ hW
    simp only [poly_eval_via_split_hom, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [structure_quotient_projection_lift.submodule_finite_support_basis, div_eq_iff (hBs (.inl (e j))), poly_eval_via_split_hom, poly_eval_via_split_hom, sub_eq_zero.1 h]
    simp [eval_at_derivation, mul_comm]
end bounded_height_framework.diophantine_approximation_bounds.number_field_height.schanuel_height_main
