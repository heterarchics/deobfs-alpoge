import Proofs.minkowski_lattice_reduction
import Proofs.house_embedding_norm

namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open InnerProductSpace Module Submodule

theorem lattice_reduction_implies_approximation_algebraic_number_theory_minkowski_3 : lattice_reduction_implies_approximation_algebraic_number_theory_minkowski_2 := by
  intro quadratic_form_bound_diagonal_condition upper lower _ E _ _ n b ρ ρ' hb exists_orthogonal_nilpotent_element h_matrix_identity_2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, h_deformation, h_k_lt_z⟩ := quadratic_form_bound_diagonal_condition E n b hb
  have h_span_eq_4 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), h_deformation, span_span_of_tower]
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ h_k_lt_z fun y hy hy0 hy' => h_matrix_identity_2 y (h_span_eq_4 ▸ hy) hy0 (h_deformation ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have h_lambda_pos : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact exists_orthogonal_nilpotent_element _ (h_deformation ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have ideal_restriction_norm_bound : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ h_k_lt_z ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, height_bound_bilinear, hypothesis_name⟩ := gram_schmidt_integer_bound b₁ (by positivity) homogeneous_poly_norm_bound_variety_ideal_tools ideal_restriction_norm_bound
  set L := span ℤ (Set.range b₁)
  have morphism_evaluation_at_points : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := basis_from_unimodular_transform L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span morphism_evaluation_at_points) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply morphism_evaluation_at_points i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, h_deformation]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := height_bound_bilinear j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := hypothesis_name c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end bounded_height_framework_2.algebraic_number_theory_minkowski
