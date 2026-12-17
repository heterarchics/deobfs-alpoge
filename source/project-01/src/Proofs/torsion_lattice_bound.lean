import Proofs.auxiliary_growth_bounds
import Proofs.abelian_lattice_bound

namespace matrix_quadratic_forms_2

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure discriminant_bound_number_field

open private exists_matrix_and_maps_decomposition exists_measure_from_step from Proofs.abelian_lattice_bound

theorem torsion_bound_via_lattice {t : ℕ} {K : galois_stabilizer_spec.field_structure_def} [NumberField K] (A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K)
    (ht : galois_stabilizer_spec.dim A + finrank ℚ K ≤ t) : ∃ (Γ : _) (X : shimura_data_matrix_quadratic_forms (8 * galois_stabilizer_spec.dim A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ auxiliary_factorial_power t ∧
        {P : galois_stabilizer_spec.main_structure_unitary_approximation_setup A | IsOfFinAddOrder P ∧ ∀ s : galois_stabilizer_spec.stabilizer_of_intermediate_field K, s • P = P}.encard ≤ X.greedy_fix.encard := by
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨_, _, X, π, k⟩ := number_field_bracketing_existence (g := galois_stabilizer_spec.dim A) (embed_real_vector A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := exists_matrix_and_maps_decomposition (n := Fin (8 * galois_stabilizer_spec.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, -⟩ := root_of_unity_extension (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have z_sub_x_ne_zero : (8 : ℕ) ≠ 0 := by norm_num
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight (embed_real_vector A) z_sub_x_ne_zero
  obtain ⟨L, _, le₂, neg_log_V2_weight, fix⟩ := torsion_extension_criterion
    ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup (embed_real_vector A))).comp (galois_stabilizer_arithmetic.project_x le₁)) fin
    ((vanishing_ideal_cone_geometry.summand_weight _ (embed_real_vector A) _ z_sub_x_ne_zero).2.le.trans (Nat.pow_le_pow_right z_sub_x_ne_zero.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin).imp fun S k γ => k (galois_stabilizer_arithmetic.project_x le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.make_instance (le₁.trans le₂) fun γ => lift _ ⟨(fix (galois_stabilizer_arithmetic.project_x le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, lattice_span, morphism_evaluation_at_points⟩ := exists_measure_from_step Y
  choose! a ha using k.mvpoly_eq_sum_monomials_from_support
  refine ⟨_, Z, index_nonzero_and_bounded.1, index_nonzero_and_bounded.2.trans (neg_log_V2_weight.trans (Nat.mul_le_mul_left _ (neg_log_V1_weight.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => morphism_evaluation_at_points _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, lattice_span, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end matrix_quadratic_forms_2
