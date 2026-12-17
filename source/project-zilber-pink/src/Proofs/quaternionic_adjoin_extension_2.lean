import Proofs.quaternionic_adjoin_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.quaternionic_adjoin_extension
open Matrix Complex lie_adjoint_and_bilinear_forms almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
open Lie (commutator_x)

variable {D : data_bundle_almost_complex_lattice_automorphic} {g g' : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ}

theorem adjoin_membership_quaternionic_adjoin_extension (le_H_plus_one_times_pi : F.gram_matrix_determinant) (h : submodule_extension_structure y U ρ τ i) : cast_to_complex τ ∈ Algebra.adjoin ℝ (semiconj_map ℝ '' insert i (ρ '' U)) := by
  obtain ⟨a, a1, a2⟩ := (le_H_plus_one_times_pi D U y h.re.1.1).2.2.1
  refine Algebra.adjoin_le ?_ (h.cast_to_complex a a1 a2)
  rintro _ (rfl | rfl)
  · exact adjoin_containment_quaternionic_adjoin_extension a a1
  · exact Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩

theorem trivial_prop_assertion_3 (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (le_H_plus_one_times_pi : F.gram_matrix_determinant) : uniform_algebraic_conditions := fun D g => ⟨0, fun y U ρ τ i h => by
  have t := h.re.2.1
  have p := ((l1 g).1 _ t).2.2.1
  have inverse_jacobian_column : ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, semiconj_map ℝ b * cast_to_complex τ = cast_to_complex τ * semiconj_map ℝ b ∧ digit_weighted_with_piecewise_gamma b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i := fun b m =>
    ⟨(commute_with_adjoin_element (adjoin_membership_quaternionic_adjoin_extension le_H_plus_one_times_pi h) (by rintro _ ⟨c, n, rfl⟩; rw [← map_mul, ← map_mul, m c n])).symm, fun c n => by
      have := symplectic_conjugate_intertwine (m c n).symm (involution_on_image_set h c n) (involution_on_image_set h c n)
      rw [mul_neg, neg_mul, neg_inj] at this
      exact this.symm⟩
  refine ⟨?_, unit_val_is_unit_conjugate p fun b m => ⟨_, Algebra.subset_adjoin ⟨_, (inverse_jacobian_column b m).2, valuation_commutes_with_scalar_lift ℝ b⟩, transpose_intertwining_symmetry l1 t t (inverse_jacobian_column b m).1⟩, inverse_jacobian_column,
    fun m l _ m0 => le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · obtain ⟨π, a, b, c⟩ := trace_non_degenerate_implies_projection_exists (A := (trivial_at_other_places U ρ i).toSubmodule) (unit_val_is_unit_conjugate p fun x m => by
      obtain ⟨z, integer_matrix_one, total_scale⟩ := transpose_intertwining_extends_to_adjoin (Q := neg_j_times_tau τ) (s := semiconj_map ℝ '' insert i (ρ '' U)) (by
        rintro _ ⟨c, n, rfl⟩
        rcases n with rfl | ⟨x, a, rfl⟩
        · refine ⟨_, ?_, transpose_intertwining_symmetry l1 t t (inverse_jacobian_column _ (index_membership h)).1⟩
          rw [← valuation_commutes_with_scalar_lift, involution_on_image_set h _ (.inl rfl), map_neg]
          exact neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩)
        · have := (trivial_from l1 D g U ρ y τ h.re _ (coe_mem_real_span a)).1
          rw [representation_to_matrix_real, ← mul_neg] at this
          exact ⟨_, neg_mem (adjoin_containment_quaternionic_adjoin_extension _ (ad_L_preserves_subspace h.re.1.1 _ (coe_mem_real_span a))), this⟩)
        (adjoin_image_in_subalgebra (fun x m => Algebra.subset_adjoin (Set.mem_image_of_mem _ m)) m)
      exact ⟨z, adjoin_le_centralizer integer_matrix_one, total_scale⟩)
    exact ⟨_, _, projection_yields_dual_basis_pair π a b c⟩
  · rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inl rfl), rfl⟩
    · exact Subalgebra.smul_mem _ (adjoin_le_centralizer (adjoin_containment_quaternionic_adjoin_extension x a.1)) _
  · rintro _ ⟨a, n, rfl⟩
    refine adjoin_image_in_subalgebra ?_ n
    rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin (.inl rfl)
    · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      have d0 : ((d : ℤ) : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
      have k : (m : ℚ_[l]) • block_embed ρ ℚ_[l] (fun j => ((((d : ℤ) : ℚ) • x) j : ℚ_[l])) ∈ quadratic_form_bound_span U ρ i m l :=
        .inr ⟨_, ⟨rational_to_k_embedding (U.smul_mem _ a), fun j => by
          obtain ⟨z, e⟩ := e j
          have : (((d : ℤ) : ℚ) • x) j = (z : ℚ) := by simpa using e.symm
          simp only [this, Rat.cast_intCast]
          exact intCast_mem _ z⟩, rfl⟩
      have k := Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := ℚ_[l]) k) ((m : ℚ_[l]) * (d : ℤ))⁻¹
      rw [representation_to_matrix_rational, map_smul, show (((d : ℤ) : ℚ) • ρ x).map Rat.cast = _ from map_commutes_with_nsmul (K := ℚ_[l]) _ _, smul_smul, smul_smul,
        Rat.cast_intCast, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') d0), one_smul] at k
      exact k⟩

end almost_complex_lattice_automorphic.integer_matrix_properties.quaternionic_adjoin_extension
