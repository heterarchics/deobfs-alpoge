import Proofs.matrix_entry_uniform_bounds
import Proofs.approximation_galois_conclusion
import Proofs.comap_fixed_point_support

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix Polynomial NumberField
open E (vector_field_and_frame_conditions)
open frobenius_lift_framework (is_clearable_by_scaling)
open W (integrality_conditions_main)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
theorem lie_submodule_zeros_reduce_to_smaller_system (hO : lie_adjugation_intertwining.auxiliary_condition_c) (hE : algebra_extension_step) (hA : q_properties) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.prop_step_bound_9_to_20 := by
  rintro hC D R₀ normalized_valuation_ratio_diophantine_approximation_and_valuation h_remaining_16 f_preserves_bound _ h_subfield_le ⟨c_k_in_T, _, hT⟩ ⟨nat_matrix_to_real, _, hR⟩ hf
  have fx : ∀ (F : vector_field_and_frame_conditions) [FiniteDimensional ℚ F] z, (∀ σ : fixed_weight_structure, is_vanishing_on_set F σ (.refl ℂ) → σ z = z) → z ∈ F := fun _ _ _ => analytic_matrix_implicit_function.fixed_by_all_equiv_implies_in_field
  obtain ⟨q₀, _, q0, hC⟩ : ∃ q ≤ fast_growing_bounds_algebraic.A 4 R₀, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : lie_adjugation_intertwining.bounded_integer_separation_property_lie_adjugation_intertwining_2 => h D.n) q := ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, hC D.n⟩
  obtain ⟨⟨sigma_embedding_s_component, _, hD⟩, inverse_jacobian_column, h_lin_indep_8, hB⟩ := hf ((D.n + q₀ + 1) ^ (D.n + q₀ + 1)) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  replace f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation := le_trans f_preserves_bound h_subfield_le
  refine ⟨inverse_jacobian_column, h_lin_indep_8, (((c_k_in_T + 2) * nat_matrix_to_real + 2) * sigma_embedding_s_component + 2) * inverse_jacobian_column + ((c_k_in_T + 2) * nat_matrix_to_real + (((c_k_in_T + 2) * nat_matrix_to_real + 2) * sigma_embedding_s_component + 2) * inverse_jacobian_column) + 1, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun y U B am bounded_of_succ max_bound_bounded_arithmetic_instances_3_2 => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am bounded_of_succ max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨R, q, hq, scaling_factor_existence, dg, real_span_lie⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := root_set_product_with_cyclotomic (minpoly.ne_zero_of_finite ℚ δ) q0 real_span_lie
  obtain ⟨M, derivation_mul_valuation_bound_valuation_quadratic_form_bounds⟩ : ∃ M : vector_field_and_frame_conditions, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, C_times_plus_T_pow, hS⟩, fd, rk, cm⟩ := pair_action_identity (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) scaling_factor_existence.pt.2.1 r2 derivation_mul_valuation_bound_valuation_quadratic_form_bounds
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have h_prim : ζ ∈ M := derivation_mul_valuation_bound_valuation_quadratic_form_bounds ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have h_matrix_prox (j) : matrix_entries_in_field_weight_decomposition_proximity M (R.π j) := fun a c => derivation_mul_valuation_bound_valuation_quadratic_form_bounds ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((scaling_factor_existence.pr j).2.2.1 a c)
  have obtain_laurent := hζ.ne_zero q0.ne'
  have is_integral_zeta_pow (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, alpha_fun, mF⟩ : ∃ F : vector_field_and_frame_conditions, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ filtration_structure_valuation_eval_degree_root_set, inf_le_left, fun _ => Iff.rfl⟩
  have isderm_implies {A : sq_matrix D.n ℂ} (p : matrix_entries_in_field_weight_decomposition_proximity M A) (r : A.map (starRingAut : fixed_weight_structure) = A) : matrix_entries_in_field_weight_decomposition_proximity F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion alpha_fun).toLinearMap (IntermediateField.inclusion alpha_fun).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : fixed_weight_structure) = R.π (R.star_pair_index j) := (scaling_factor_existence.pr j).2.2.2.2.1
  have conjecture_implies_weak_conjecture : cons_bit 𝔱 ≤ cons_bit U := Submodule.span_mono (Set.image_mono le)
  have block_extract_lower_right {a} (m : a ∈ cons_bit U) := invariant_submodule_projection_dichotomy R (fun s p => lie_submodule_from_sub am.2.1 s (conjecture_implies_weak_conjecture p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => h_remaining_16.1 (comp_injective_on_functions Complex.ofRealHom (((almost_complex_lattice_automorphic.L.ad_trivial_kernel D.mem
    (eigenvector_separation fun a => ((R.span_covers_top _ (transform_preserves_nonvanishing_and_bounds_height R le_rfl e.elim)).1 _ (transform_preserves_nonvanishing_and_bounds_height R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (f_comp_zero _).symm))
  obtain ⟨ε, hε, e1, e2, g_inverse_lipschitz⟩ := real_form_eigenvalue_property R D.mem i
  have h_map_ring_hom_eq {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := eigenvector_separation fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have eventually_property_c_at_top (σ : fixed_weight_structure) (g : is_vanishing_on_set F σ (.refl ℂ)) : ε * ε.map σ = ε := (g_inverse_lipschitz _ (map_mulVecLin_commutes σ hε) 1 (by
    have p : (R.π i + R.π (R.star_pair_index i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.existence_of_commuting_projection i).2.1, (R.existence_of_commuting_projection i).2.2.1 _ fun e => by have := matrix_entry_negation_under_involution R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.star_pair_index i)).map σ = R.π i + R.π (R.star_pair_index i) := map_invariant_under_equiv (isderm_implies (A := R.π i + R.π (R.star_pair_index i)) (fun a c => add_mem (h_matrix_prox _ a c) (h_matrix_prox _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, involution_is_involutive_approximation_and_galois_equivariance R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, mul_add, h_map_ring_hom_eq e1, h_map_ring_hom_eq e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (alpha_fun m) σ).1, by
      rw [← (cm z (alpha_fun m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion alpha_fun).toLinearMap) (IntermediateField.inclusion alpha_fun).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← eventually_property_c_at_top σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, factorial_power_bound_inductive_growth_and_conjugacy_bounds, double_map_cancel, orthogonal_symmetry D (map_mulVecLin_commutes σ hε) hε, eventually_property_c_at_top σ g,
        eventually_property_c_at_top σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (eventually_property_c_at_top _ equiv_refl_approximation_and_galois_equivariance)
    (fun z => (R.existence_of_commuting_projection i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (commuting_element_diagonalizes R (fun s _ => c s) i).2.imp (g_inverse_lipschitz ω c)
  have vector_x {A : sq_matrix D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ cons_bit 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : is_integer_matrix_shimura_heights_and_zariski_topology q A := fun a c => by
    rw [decompose_linear_map R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (matrix_rank_sum_bound (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((is_integral_zeta_pow _).sub isIntegral_one).mul ((scaling_factor_existence.pr j).2.1 a c)
  have : ∀ j, ∃ A : algebraic_group_decomposition D₁.n, (D₁.Hom D₁ A.1 ∧ is_clearable_by_scaling (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ matrix_int_cast ℚ b.ι *ᵥ a = matrix_int_cast ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ matrix_int_cast ℚ b.ι *ᵥ a = matrix_int_cast ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ cons_bit U) := fun j => by
    obtain ⟨ν, n1, shift_two⟩ : ∃ ν, (R.z j ∉ cons_bit U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ cons_bit U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ cons_bit U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (rank_le_dim R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (lie_submodule_from_sub am.2.1)
          (fun k m => (block_extract_lower_right (map_le_map_mulVecLin starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← map_submodule_by_linear, (R.existence_of_commuting_projection k).2.1, ← f_comp_zero (starRingAut : fixed_weight_structure)]; exact mt (comp_injective_on_functions _) (R.existence_of_commuting_projection k).1
    obtain ⟨t, g, t1, t2⟩ := exists_group_element_eigenvalue R ν obtain_laurent
    have trans_basis_subset : ∀ s ∈ cons_bit U, t.1 *ᵥ s = s := fun s m => transform_preserves_nonvanishing_and_bounds_height R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (block_extract_lower_right m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (shift_two k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [decompose_linear_map R t1 t2]
      refine isderm_implies (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem h_prim _) (one_mem _)) (h_matrix_prox k a c)
      · rw [Matrix.map_add _ (map_add _), identity_map_ofReal]
        refine congrArg _ ((map_sum (starRingAut : fixed_weight_structure).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (involution_is_involutive_approximation_and_galois_equivariance R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, matrix_entry_negation_under_involution, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ cons_bit U, map_ofReal_formula A.1 *ᵥ map_ofReal_formula (matrix_int_cast ℚ b.ι) *ᵥ s = map_ofReal_formula (matrix_int_cast ℚ b.ι) *ᵥ s := fun s m => vector_equality_from_jprime b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, left_cancel_J_mul_Jprime, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← (group_G_membership.1 g).2 _ hε, ← equiv_inv_left_cancel σ s, ← map_submodule_by_linear, ← map_submodule_by_linear,
        ← mulVec_mulVec, trans_basis_subset _ (map_le_map_mulVecLin σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ integrality_conditions_main C w = map_ofReal_formula C *ᵥ (Complex.ofRealHom ∘ w) :=
      (map_submodule_by_linear _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have Y_main := b.quarter_min.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, Y_main, ?_⟩)).2.2, rank_condition_from_galois_data b u scaling_factor_existence.pt.2.1 (vector_x t1 t2)
      (vector_x (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => stabilizer_membership.1 (inv_mem (stabilizer_membership.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => comp_injective_on_functions (Rat.castHom ℂ) (by rw [map_submodule_by_linear, map_submodule_by_linear]; exact fU _ (rational_cast_mem_iff.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [comp_injective_on_functions Complex.ofRealHom (x := integrality_conditions_main A.1 (integrality_conditions_main _ y)) (y := integrality_conditions_main _ y) (by
        rw [rc, rc]
        exact fU _ (almost_complex_lattice_automorphic.L.lie_algebra_galois_descent.2 fun φ => almost_complex_lattice_automorphic.L.toR_mem_span_toR.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ obtain_laurent), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * map_ofReal_formula (matrix_int_cast ℚ b.ι) = ε := left_cancel_J_mul_Jprime b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [map_submodule_by_linear] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (commuting_element_diagonalizes R (fun s m => by rw [(group_G_membership.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have quarter_min := b.quarter_min.2.2.1
  have h1 := nat_poly_bound_growth_bound_predicates le_rfl hq
  have covering_property_fast_growing_bounds_algebraic := b.quarter_min.2.1
  refine ⟨D₁, matrix_int_cast ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.quarter_min.1, n1, ⟨quarter_min.1.imp fun _ p => ⟨p.1, p.2.1.trans covering_property_fast_growing_bounds_algebraic, p.2.2⟩, quarter_min.2⟩,
    scale_submodule h1 (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates h1 (hD M F S q rk C_times_plus_T_pow alpha_fun hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => rational_cast_mem_iff.1 ?_⟩,
    coprime_with_N_implies_in_set b hE hA hε⟩
  have m := transform_preserves_nonvanishing_and_bounds_height R conjecture_implies_weak_conjecture fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := height_inv_inv_le quarter_min.2.1
  refine transform_preserves_nonvanishing_and_bounds_height R conjecture_implies_weak_conjecture fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← identity_map_ofReal (Rat.castHom ℂ), ← hI, factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← mulVec_mulVec]
  refine (congrArg _ (vector_equality_from_jprime b fun σ => ?_)).trans (mulVec_zero _)
  have := (block_extract_lower_right (map_le_map_mulVecLin σ m) j).resolve_right n
  rw [map_submodule_by_linear, mulVec_mulVec, ← (commuting_element_diagonalizes R (fun s _ => map_mulVecLin_commutes σ hε s) j).1, ← left_cancel_J_mul_Jprime b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.comap_divisibility_bound
open Matrix almost_complex_lattice_automorphic.Z.OpSubgroupStructure etale_subring_valuation
open almost_complex_lattice_automorphic.transfer_structure_congruence (set_antitone_in_M action_inv_right)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (action_composition_group_action_height_bounds_2 gl_rep_one)
open almost_complex_lattice_automorphic.H (map_submodule_by_linear)
open W (integrality_conditions_main)
open matrix_quadratic_form_bounds.F (theta_specialization)
theorem divisibility_growth_bound_from_algebraic_data (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (ch : group_action_analytic_solution.domain_topology_conditions) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (re : eigenvalue_transfer_property) (fin2_to_int_embedding : base_case_zero_polys) (S : zeta_measure_structure) :
    fast_growing_bounds_algebraic.galois_descent_iterated_bounds.prop_step_bound_10_to_30 S := by
  rintro D n normalized_valuation_ratio_diophantine_approximation_and_valuation cr f_preserves_bound iterate_pred _ ⟨c₁, _, ta⟩ ⟨c₂, _, r, z, coefficient_true_branch⟩
  have s_iota_equals_s_e_iota : W.irreducibility_and_nonzero D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.exists_decomposition.1
  obtain ⟨w₀, E₀, -⟩ := (coefficient_true_branch D 1 ((transpose_relation D.L ℤ).det.natAbs + 3) 3 s_iota_equals_s_e_iota (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (one_one_id y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  have det_pow_le_fast : ((transpose_relation D.L ℤ).det.natAbs + 3 + 2) ^ c₂ ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation := by
    have := fast_growing_bounds_algebraic.gl_scaling_invariance.det_natAbs_bound_lie_algebra_determinant_bounds_3 f_preserves_bound iterate_pred
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  generalize ((transpose_relation D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀ det_pow_le_fast
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.derivation_as_end D ^ 2, by
    have := (le_self_add.trans E₀.pos.2.2.2.2).trans det_pow_le_fast
    have := iterate_pred.1
    have := (fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.le_dim D).trans this
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun y U B M₀ a d max_bound_bounded_arithmetic_instances_3_2 m0 ad_J_is_idempotent_cubed => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, quarter_min, sz, triangular_action_conditions, ht, hU, ex⟩ := ta y U B a d max_bound_bounded_arithmetic_instances_3_2
  obtain rfl : U = polynomial_nat_bounded_by_power ι τ := Submodule.ext fun v => (hU v).trans fixed_points_iff_every_element_fixes.symm
  obtain ⟨w, E, -⟩ := (coefficient_true_branch D₁ ι (X + 3) 3 s₁ (by omega) ⟨quarter_min.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, quarter_min.2.1, quarter_min.2.2.1, quarter_min.2.2.2.1,
    quarter_min.2.2.2.2.1.trans (by push_cast; omega), quarter_min.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, ring_int_embedding, re⟩ := re D D₁ ι X X s_iota_equals_s_e_iota s₁ quarter_min
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have block_matrix_type : 3 ∣ M := hM ▸ ad_J_is_idempotent_cubed.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := mul_e2_eq_self D M M0 block_matrix_type
  obtain ⟨K, G⟩ := existence_of_k_zero_for_base b
  have A := al D M _ θ 𝒯 M0 block_matrix_type b
  have I := fun j => equiv_bounded_iff (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.tag_of M, ∃ β ∈ D₁.tag_of 3, τ j * int_vec_to_rat γ = int_vec_to_rat β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := galois_image_membership (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (unit_in_set_implies_coprime g)
    obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (unit_mul_closed (unit_mul_closed (I j) (group_element_gives_hom g)) (inv_unit_closed (I j))) s1 s2
    exact ⟨β, bound_iterated, by rw [k_leq_R_bound, nonsing_inv_mul_cancel_right _ _ (det_unit_of (I j))]⟩
  obtain ⟨T, u, v⟩ := special_set_as_common_zeros I l cn c E block_matrix_type
  have im := quarter_min.2.2.2.1
  have up : ∀ β ∈ D.tag_of M, ∃ β₁ ∈ D₁.tag_of 3, (∀ x, integrality_conditions_main ι (multiplicative_action_instance β x) = multiplicative_action_instance β₁ (integrality_conditions_main ι x)) ∧ ∀ j, ∃ ε ∈ D₁.tag_of 3, ∀ x,
      map_submodule_by_linear D₁ (τ j) (multiplicative_action_instance β₁ x) = multiplicative_action_instance ε (map_submodule_by_linear D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 block_matrix_type β g
    refine ⟨β₁, set_antitone_in_M block_matrix_type p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← of_scalar_gamma, ← of_scalar_gamma]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.rat_det_mul _ _).symm.trans ((congrArg map_to_real_x q).trans (L.rat_det_mul _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← of_scalar_gamma, ← of_scalar_gamma, ← transitivity_of, t.2, transitivity_of]
  have h := membership_comap_iff.1 a.2.2
  have ws := (p_lifts_to_ring quarter_min.2.2.1 I a.1 (im y a.1) h).2
  have matrix_int_cast : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (integrality_conditions_main ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ integrality_conditions_main ι x ∈ definable_by_bounded_degree_polynomials τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (ring_int_embedding x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
  rw [show jet_universe_contains_special_set (D.tag_of M) (D.shifted_set ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact scaled_sum_in_lattice g n.1)
    fun y n => element_in_closure ⟨n, L.mem_real_span_top⟩] at t1 t2
  replace t2 : matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) D.X = W.derivation_as_end D := by rw [t2, data_bundle_almost_complex_lattice_automorphic.product_height, inf_eq_right.2 fun _ _ => L.mem_real_span_top]; rfl
  obtain ⟨-, -, -, w_is_grade_zero, wd⟩ := E.pos
  refine fun k => separates_monotone (fin2_to_int_embedding _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (set_antitone_in_M block_matrix_type) _ (set_antitone_in_M block_matrix_type) (ex M M0 block_matrix_type) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (subset_reverses_with_subgroup_order (set_antitone_in_M ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.strong_implies_weak_condition a)).2,
      ⟨(A _ _ (L.strong_implies_weak_condition a)).1, ?_⟩, fun W ⟨sigma_mem_W_iff, le⟩ ge => ?_⟩, element_in_closure m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.uniform_bound_product_norm y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, subset_reverses_with_subgroup_order (set_antitone_in_M block_matrix_type) (E₀.theta_specialization a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (matrix_int_cast _).2 ⟨scaled_sum_in_lattice g n.1, im _ (scaled_sum_in_lattice g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, action_composition_group_action_height_bounds_2, action_inv_right]⟩
  · haveI : Countable (sq_matrix D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (gl_int D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := finsupp_of_tuple unit_shift_lemma p2 b.model sigma_mem_W_iff ((Set.to_countable {γ : Fin s → gl_int D₁.n | (∀ j, γ j ∈ D₁.tag_of 3) ∧
        ∃ y ∈ D.X, ∀ j, map_submodule_by_linear D₁ (int_vec_to_rat (γ j) * τ j) (integrality_conditions_main ι y) = integrality_conditions_main ι y}).image fun γ => jet_universe_contains_special_set (D.tag_of M)
          {y ∈ D.X | ∀ j, map_submodule_by_linear D₁ (int_vec_to_rat (γ j) * τ j) (integrality_conditions_main ι y) = integrality_conditions_main ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := p_lifts_to_ring quarter_min.2.2.1 (fun j => unit_mul_closed (group_element_gives_hom (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.strong_implies_weak_condition p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (matrix_int_cast y).1 (le n)
      choose γ g e using q
      have : ∀ j, map_submodule_by_linear D₁ (int_vec_to_rat (γ j)⁻¹ * τ j) (integrality_conditions_main ι y) = integrality_conditions_main ι y := fun j => by rw [transitivity_of, e, of_scalar_gamma, action_inv_right]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, element_in_closure ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (element_in_closure (element_in_universe_set a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨scaled_sum_in_lattice u n'.1, fun j => ?_⟩, by rw [action_composition_group_action_height_bounds_2, action_inv_right]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, map_submodule_by_linear D₁ (int_vec_to_rat (γ j) * τ j) y = y → multiplicative_action_instance (β₁ * γ j) (map_submodule_by_linear D₁ (τ j) y) = multiplicative_action_instance β₁ y := fun y a => by
      rw [action_composition_group_action_height_bounds_2, ← of_scalar_gamma (γ j), ← transitivity_of, a]
    rw [q, t2, action_separates_elements t1 (mul_mem p (g j)) (matvec_mem_S (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have h_zero_set_cover : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.comap_divisibility_bound
