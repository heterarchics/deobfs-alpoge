import Proofs.galois_span_factorization
import Proofs.exp_submodule_coordinates

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
open NormedSpace (exp)

theorem mid : idempotent_exists := fun D U y₁ h y hy => by
  obtain ⟨Y, m, p, rfl⟩ := exists_exponential_coordinates h.1 (sub_implies_lie_sub h.2.1) (ad_real_span_closure h.2.2) hy.1 hy.2
  have h1 := X_mem_domain_of_L h.1
  have s2 := left_mult_involution h1.1
  have swap_flag : ∀ Z, eigenvector_equation D.L y₁ Z → left_mult_conjugation D.L y₁ * exp (ad D.L ℝ Z) = exp (-ad D.L ℝ Z) * left_mult_conjugation D.L y₁ := fun Z q =>
    calc _ = left_mult_conjugation D.L y₁ * (exp (ad D.L ℝ Z) * left_mult_conjugation D.L y₁) * left_mult_conjugation D.L y₁ := by rw [mul_assoc, mul_assoc, s2, mul_one]
      _ = _ := by rw [(q.ex h1).2.1, ← mul_assoc, s2, one_mul]
  have submonoid_element_is_nonsingular : uniformly_expressible_family D (left_mult_conjugation D.L y₁) := ⟨⟨isUnit_det_of_right_inverse s2, left_mult_matrix_is_invertible h1.1⟩, fun x hx => by
    obtain ⟨Z, -, q, rfl⟩ := exists_exponential_coordinates (V := ⊤) h.1 (fun _ _ _ _ => trivial) (fun _ _ => trivial) hx trivial
    rw [mulVec_mulVec, swap_flag Z q, ← mulVec_mulVec, left_inverse_on_vector, ← ad_negation_simultaneous_diagonalization_lie]
    exact exp_ad_preserves_set _ h.1⟩
  have scaling_factor_existence := positive_component_mul (exp_ad_preserves_data_structure D Y) submonoid_element_is_nonsingular
  refine ⟨_, scaling_factor_existence, ?_, by rw [← mulVec_mulVec, left_inverse_on_vector], fun x hx => ⟨scaling_factor_existence.2 x hx.1, ?_⟩⟩
  · rw [mul_assoc, ← mul_assoc (left_mult_conjugation D.L y₁), swap_flag Y p, mul_assoc, s2, mul_one, exp_delta_mul_exp_neg_delta]
  have a : left_mult_conjugation D.L y₁ *ᵥ x - y₁ ∈ real_span_lie U := by
    have e : left_mult_conjugation D.L y₁ *ᵥ x - y₁ = left_mult_conjugation D.L y₁ *ᵥ (x - y₁) := by rw [mulVec_sub, left_inverse_on_vector]
    rw [e, left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem hx.2 (Submodule.smul_mem _ _ (ad_real_span_closure h.2.2 _ (ad_real_span_closure h.2.2 _ hx.2)))
  have b : ad D.L ℝ Y *ᵥ left_mult_conjugation D.L y₁ *ᵥ x ∈ real_span_lie U := by
    rw [← sub_add_cancel (left_mult_conjugation D.L y₁ *ᵥ x) y₁, mulVec_add]
    exact add_mem (sub_implies_lie_sub h.2.1 Y m _ a) (ad_apply_stays_in_module h m)
  rw [← mulVec_mulVec, ← sub_add_sub_cancel _ (left_mult_conjugation D.L y₁ *ᵥ x)]
  exact add_mem (ex_maps_to_ball (sub_implies_lie_sub h.2.1 Y m) b) a

end almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
