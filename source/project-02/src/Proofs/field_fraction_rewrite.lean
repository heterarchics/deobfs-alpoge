import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



theorem field_fraction_rewrite {K : Type} [Field K] (s r u cayley_transform_cayley_transform_exponential char_zero_extension η : K) (m k : ℕ)
    (hu : u ≠ 0) (hr : r ≠ 0) (h_smul_eq_2 : cayley_transform_cayley_transform_exponential ≠ 0) (hcz : char_zero_extension ≠ 0) (hη : η ≠ 0) :
    s ^ m / (r ^ m * η ^ k) =
      (u * s) ^ m * ((u * cayley_transform_cayley_transform_exponential ^ k * r) ^ m)⁻¹ * ((cayley_transform_cayley_transform_exponential / char_zero_extension) ^ m * (η / char_zero_extension ^ m)⁻¹) ^ k := by
  rw [inv_div, div_pow, div_mul_div_comm, mul_comm (char_zero_extension ^ m) η,
    mul_div_mul_right _ _ (pow_ne_zero m hcz), div_pow, ← pow_mul]
  field_simp
  ring

theorem implication_chain_10_holds : implication_chain_three_hypotheses := by
  intro _ hU X _ n n' c s r k hc hP y
  obtain ⟨u, ⟨hs, -⟩, ⟨-, j, hj⟩⟩ := hP y
  obtain ⟨t, ht, hto, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := eventually_nhds_iff.mp (hc y)
  set v := u * c y ^ k * r j with frame_derivative_formula
  let O : X.Opens := ⟨t ∩ {z | regular_and_invertible z v} ∩ ⋂ i, {z | u * s i ∈ stalk_image_subring z},
    (hto.inter ((hU X).1 v).2.1).inter (isOpen_iInter_of_finite fun i => ((hU X).1 _).1)⟩
  have cons_le_sum_pairs : v ≠ 0 := hj.1
  have hu0 : u ≠ 0 := by rintro rfl; simp [frame_derivative_formula] at cons_le_sum_pairs
  have hr0 : r j ≠ 0 := by rintro h; simp [frame_derivative_formula, h] at cons_le_sum_pairs
  have h_smul_eq_2 : c y ≠ 0 := by
    intro h; have := (ht y specialization_transfer_preservation_polynomial_evaluation_and_n).1; simp [h] at this
  refine ⟨O, j, ⟨⟨specialization_transfer_preservation_polynomial_evaluation_and_n, ?_⟩, ?_⟩, hr0, ?_⟩
  · simpa [frame_derivative_formula, mul_assoc, mul_comm, mul_left_comm] using hj
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hs
  · rintro z ⟨⟨hzt, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩, hzs⟩ m η i hη
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hzs
    have hcz : c z ≠ 0 := by
      intro h; have := (ht z hzt).1; simp [h] at this
    have h_cc_nonzero : η ≠ 0 := by rintro rfl; simp at hη; exact hη.1 rfl
    rw [field_fraction_rewrite (s i) (r j) u (c y) (c z) η m k hu0 hr0 h_smul_eq_2 hcz h_cc_nonzero]
    refine mul_mem (mul_mem (pow_mem (hzs i) _) ?_)
      (pow_mem (mul_mem (pow_mem (ht z hzt).2.1 _) hη.2.2) _)
    rw [← inv_pow]
    exact pow_mem evaluation_degree_bound_weighted_homogeneity_evaluation_integral.2.2 _

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
