import Proofs.frobenius_valuation_eigenvalue
import Proofs.bounded_field_degree_2
import Proofs.galois_fixed_point_existence
import Proofs.galois_descent_valuation_3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Polynomial data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry map_int_to_rat Eqv OpSubgroupStructure dvd_map)
open Top.galois_span_eigenvectors
open Top (filtration_structure_filtration_weight_decomposition)
open filtration_structure_module_map_teichmuller_2 (is_maximal_toroidal_subalgebra is_toroidal_homomorphism)
theorem strong_nonvanishing_implies_frobenius : strong_implies_main := by
  classical
  intro _ opaque_implication_3 ring_homomorphism_properties_holds sep h_eigen_cond fin good matrix_single S ord D ite_choice
  obtain ⟨k, h_fd_fn, add_order_eq_n_2⟩ := ord D ite_choice
  haveI := h_fd_fn
  obtain ⟨modulus_exponent_shifted, h_fixed_point_3, h_cast_left⟩ := galois_fixed_point_existence k
  refine ⟨modulus_exponent_shifted * D.n.factorial, (S.C D).ζ 3, mul_pos h_fixed_point_3 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf max_bound_bounded_arithmetic_instances_3_2 main_conjunction_third_group_holds => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨scalar_coefficient_map, hIn, hkx⟩ := (good D (S.C D)).2 x (fixed_point_implies_diagonalizable D max_bound_bounded_arithmetic_instances_3_2)
  haveI : FiniteDimensional ℚ scalar_coefficient_map := hIn.2.1
  have h_wf_applied := (S.C D).wf _ x x u main_conjunction_third_group_holds
  rcases Nat.eq_zero_or_pos f with rfl | f_i_nonzero
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).is_Galois_equivariant_pair (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x max_bound_bounded_arithmetic_instances_3_2.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [multiplicative_action_instance], fun N _ i j => by simp⟩
    have h_step_result : (S.C D).is_Galois_equivariant_pair (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at main_conjunction_third_group_holds; exact main_conjunction_third_group_holds
    obtain ⟨hf1, -⟩ := fin D (S.C D) scalar_coefficient_map x hIn M hM.1
    have cg := hf1 _ _ _ m1 h_step_result
    obtain ⟨j, A, e⟩ := eqv_zero_congruent_integers (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show map_int_to_rat (1 : sq_matrix D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, coefficients_realizable_as_mvpolynomials, domain_conditions, hPc⟩ := sep D 𝔱 x max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨N, triangular_action_conditions, hN⟩ := add_order_eq_n_2 𝔱 x δ₀ max_bound_bounded_arithmetic_instances_3_2 hsep
  obtain ⟨-, -, norm_zero_2, -⟩ := h_eigen_cond D x max_bound_bounded_arithmetic_instances_3_2.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (scalar_mul_eq_id_on_fixed_submodule D max_bound_bounded_arithmetic_instances_3_2.1.2.2 hsep.1.2.2)
  haveI : Finite (scaling_factor_existence δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (scaling_factor_existence δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : filtration_structure_filtration_weight_decomposition := k ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀) ⊔ scalar_coefficient_map
  have special_elements : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer fixed_weight_structure ((S.C D).ζ 3)) hζ f
  have h_stabilizer_11 : stabilizer_of_coloring k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : modulus_exponent_shifted ∣ modulus_exponent_shifted * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ modulus_exponent_shifted * D.n.factorial).trans cf
    have h1 : stabilizer_of_coloring k τ := by
      show stabilizer_of_coloring k (v.σ ^ f); rw [hs, pow_mul]; exact (of_lb_and k).pow_mem (h_cast_left v.σ) s
    have h2 : stabilizer_of_coloring (IntermediateField.adjoin ℚ (scaling_factor_existence δ₀)) τ := by
      show stabilizer_of_coloring _ (v.σ ^ f); rw [hs', pow_mul]; exact (of_lb_and _).pow_mem (adjoin_fixed_by_power δ₀ v.σ) s'
    exact le_iff_fixed_field_containment.2 (sup_le (sup_le (le_iff_fixed_field_containment.1 h1) (le_iff_fixed_field_containment.1 h2)) (le_iff_fixed_field_containment.1 (hkx τ u special_elements main_conjunction_third_group_holds)))
  let mk : fixed_weight_structure → ℕ → sq_matrix D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).is_Galois_equivariant_pair σ x x w then h.choose else 1
  have lift_result : ∀ σ, stabilizer_of_coloring k' σ → (S.C D).is_Galois_equivariant_pair σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact main_conjunction_third_group_holds
    · have ex := (opaque_implication_3 D (S.C D) scalar_coefficient_map x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have h_eq2_2 : ∀ σ, (S.C D).is_Galois_equivariant_pair σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact main_conjunction_third_group_holds
    · by_cases ex : ∃ w, (S.C D).is_Galois_equivariant_pair σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have mk_eq_u : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => sign_of_unit_complex (Complex.I * eval b domain_conditions)
  obtain ⟨P, hPb, hPe⟩ := matrix_single D.n N δ₀ wt k' mk triangular_action_conditions hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (scaling_factor_existence δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀))
        (IntermediateField.subset_adjoin ℚ (scaling_factor_existence δ₀) hb)), norm_zero_2 b hb, sign_of_unit_complex_bounded _, by
      obtain ⟨z, hz, hzb⟩ := eigenvalue_existence_galois_descent_and_valuation_bounds δ₀ hb
      show sign_of_unit_complex (Complex.I * eval b⁻¹ domain_conditions) = -sign_of_unit_complex (Complex.I * eval b domain_conditions)
      rw [unit_norm_inverse_is_conjugate (norm_zero_2 b hb)]; exact (ad_imaginary_eigenvalue_sign_relation D max_bound_bounded_arithmetic_instances_3_2.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, scalar_coeff, hE⟩ := fin D (S.C D) scalar_coefficient_map x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (lift_result _ ((of_lb_and k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (lift_result σ' hσ') (lift_result σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (lift_result σ hσ)).2.2.2.1 M' M hM hd, E, scalar_coeff, fun σ hσ => ?_⟩
      rcases h_eq2_2 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : stabilizer_of_coloring k' w.σ := hw.span_implies
      obtain ⟨ψ, hψ, h_psi_alg_map, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (lift_result _ hfw)
      obtain ⟨P', hP'⟩ := coefficients_realizable_as_mvpolynomials ψ hψ
      obtain ⟨-, -, h_result_22, -⟩ := h_eigen_cond D x max_bound_bounded_arithmetic_instances_3_2.1.1 ψ hψ.1.1 hψ.2.1 (scalar_mul_eq_id_on_fixed_submodule D max_bound_bounded_arithmetic_instances_3_2.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ h_psi_alg_map M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := eigenvalue_existence_galois_descent_and_valuation_bounds δ₀ hb
      obtain ⟨e1, e2⟩ := rational_eigenvalue_aeval_membership hP' hz hzb
      exact ⟨h_result_22 _ e2, hψs z _ _ hz (ad_imaginary_eigenvalue_sign_relation D max_bound_bounded_arithmetic_instances_3_2.1.1 hPc hz hzb).1 e1⟩)
    p f v τ h_stabilizer_11 (frobenius_iterate_is_isometry v f_i_nonzero)
  rw [mk_eq_u] at hPe
  have hom := ad_mul_vec_identity hp D.L hPe fun M M0 a => (h_wf_applied.2.2.2.2 M M0 a).1
  have det := nonvanishing_det_from_nonvanishing_evals δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', n_ne_zero, a', ha'⟩ := rational_vector_clear_denominators a
    have mt : cast_vec_int_to_rat a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := fixed_point_under_ad hp hPe a' fun M i M0 => ring_homomorphism_properties_holds D (S.C D) τ x u main_conjunction_third_group_holds a' (ad_apply_rational_scalar_vanishes D max_bound_bounded_arithmetic_instances_3_2 mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 n_ne_zero.ne') this
  obtain ⟨iso, -⟩ := h_eigen_cond D x max_bound_bounded_arithmetic_instances_3_2.1.1 _ hom det (scalar_mul_eq_id_on_fixed_submodule D max_bound_bounded_arithmetic_instances_3_2.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine integrality_of_conjugates_implies_integrality δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp
end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
