module
public import Proofs.polynomial_factor_subgroup
public import Proofs.galois_fixed_point_approx

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace transitive_chain_implication

theorem end_iterate_subgroup_membership {M : Type} [AddCommGroup M] (f : Module.End ℤ M) (H : AddSubgroup M)
    (hH : ∀ b, b ∈ H ↔ f b ∈ H) (j : ℕ) (b : M) : b ∈ H ↔ (f ^ j) b ∈ H := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ← hH, ih]

end transitive_chain_implication

open transitive_chain_implication in
theorem end_iterate_subgroup_membership_instance : transitive_chain_implication := by
  intro h_section_bundle_quotient_2 h_transfer_14 G G' G'' left_kernel_of_one_minus_eps hJ' hT bound_result_2 h_zero_locus_line h_le_smul_symm bounded_lie_approx h_applied_result_2 S g θ hS Ω _ _ _ _ _ _ P o ξ T Ψ σ Φ x w sigma_sq_le_v hΦ hΦs
    hxw hgen h_diff_at_2
  have hH : ∀ b, b ∈ Ψ.H ↔ S.base_tag_true σ b ∈ Ψ.H := fun b => (Ψ.basis_decomposition_implies_property σ sigma_sq_le_v b).2
  obtain ⟨Φ₁, hn, h0, hs₁, hΦ₁⟩ := image_decomposition_System (S.base_tag_true σ) Ψ.H hH hΦ hΦs
  obtain ⟨q, N, hxq, hN, h_det_nonzero, hq⟩ := galois_fixed_point_approximation h_section_bundle_quotient_2 h_transfer_14 left_kernel_of_one_minus_eps hJ' hT bound_result_2 h_zero_locus_line h_le_smul_symm bounded_lie_approx h_applied_result_2 S g θ hS Ω P
    o ξ T Ψ σ sigma_sq_le_v Φ₁ hn h0 hs₁ x w hxw hgen (hΦ₁ x h_diff_at_2)
  obtain ⟨c, hc⟩ := h_det_nonzero
  have q_in_span_2 : (S.base_tag_true σ ^ (G'' g).factorial) q = q := by
    rw [hc, pow_mul]
    clear hc
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, Module.End.mul_apply, hq, ih]
  have row_op_closed := (end_iterate_subgroup_membership (S.base_tag_true σ) Ψ.H hH (G'' g).factorial (x - q)).1 hxq
  have key : (S.base_tag_true σ ^ (G'' g).factorial) x - x =
      (S.base_tag_true σ ^ (G'' g).factorial) (x - q) - (x - q) := by
    rw [map_sub, q_in_span_2]
    abel
  rw [key]
  exact Ψ.H.sub_mem row_op_closed hxq

end valuation_height_bounds_3.derivation_height_main
