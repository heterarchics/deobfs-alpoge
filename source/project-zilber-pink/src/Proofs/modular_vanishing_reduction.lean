import Proofs.conjugate_commutation_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
open Matrix data_bundle_almost_complex_lattice_automorphic
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat is_clearable_by_scaling)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p n : ℕ}
theorem prime_modular_vanishing (hp : p.Prime) (h3 : 3 < p) {Φ : sq_matrix n ℚ} {z : vec_2 n ℚ} {a : sq_matrix n (contraction_like_map p)}
    (h : ∀ M, OpSubgroupStructure p M → ∃ v, p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p v) a ∧ (Φ * v) *ᵥ z = 0) : (semiconj_map p Φ * a) *ᵥ combined_param p z = 0 := by
  let Z : sq_matrix n ℚ := .of fun i _ => z i
  obtain ⟨d, A, d0, -, e⟩ := integral_clearing_denominators (p := p) ∅ one_pos (α := Φ) nofun
  obtain ⟨d', A', h_finrank_nonneg_2, -, e'⟩ := integral_clearing_denominators (p := p) ∅ one_pos (α := Z) nofun
  rw [Nat.cast_one, one_smul] at e e'
  have : ((d * d' : ℕ) : contraction_like_map p) • (semiconj_map p Φ * a * semiconj_map p Z) = 0 := prime_gt_three_implies_equal hp h3 fun M l => equiv_iff_valuation.2 fun q => by
    obtain ⟨v, c, k⟩ := h M l
    have := ((rho_quotient_smul_compat ⟨A, e.symm⟩).mul (equiv_iff_valuation.1 c q).symm one_pos.le (norm_nonneg _)).mul (rho_quotient_smul_compat ⟨A', e'.symm⟩) (by positivity) one_pos.le
    rwa [one_mul, mul_one, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, mul_sub, sub_mul, ← map_preserves_multiplication_p_adic_valuation_galois_2, ← map_preserves_multiplication_p_adic_valuation_galois_2,
      show Φ * v * Z = 0 from Matrix.ext fun i j => congrFun k i, map_eq_cast_ring_hom_map 0, map_zero, smul_sub, smul_zero] at this
  exact funext fun i => funext fun q => norm_le_zero_iff.1 ((iff_exists_scaled (r := 0) (mul_pos d0 h_finrank_nonneg_2)).1 (congruence_respects_equality this fun _ _ => by simp) i i)
theorem eigenvalue_fixed_point_block_matrix_adjugate_and_integrality {t θ N y} (h : section_retraction_structure D t θ N) (e : ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0) : matrix_degree_bounded.transpose_2 θ y = y := by
  have f := fun a => (pow_one θ ▸ (h.2.2 1 one_pos).2 a).2
  by_cases z : cast_vec_int_to_rat t = 0
  · exact fixed_point_eigenvalue_one (mem_real_span_top y) fun a _ => f a (by rw [z, L.ad_zero_simultaneous_diagonalization_lie, zero_mulVec])
  have k : ∀ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat t)}, ∃ c : ℚ, matrix_degree_bounded.transpose_2 α y = c • y ∧ α *ᵥ cast_vec_int_to_rat t = c • cast_vec_int_to_rat t := fun α m => by
    induction m using Algebra.adjoin_induction with
    | mem x m =>
      rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, bounded_lattice_approximation.ad_real_commutes_with_coe] at e
      exact ⟨0, m ▸ e.trans (zero_smul _ _).symm, m ▸ (L.ad_self_zero _).trans (zero_smul _ _).symm⟩
    | algebraMap r => exact ⟨r, funext fun i => by simp [matrix_degree_bounded.transpose_2, algebraMap_eq_diagonal, diagonal_map, mulVec_diagonal, Rat.smul_def],
        by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨c + d, by rw [add_smul, ← a, ← b, matrix_degree_bounded.transpose_2, Matrix.map_add _ Rat.cast_add, add_mulVec]; rfl, by rw [add_mulVec, add_smul, a', b']⟩
    | mul x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨d * c, by rw [hom_composition_action, b, mul_smul, ← a]; exact mulVec_smul _ _ _, by rw [← mulVec_mulVec, b', mulVec_smul, a', mul_smul]⟩
  obtain ⟨c, a, b⟩ := k θ h.2.1
  rw [a, smul_left_injective ℚ z (b.symm.trans ((f _ (L.ad_self_zero _)).trans (one_smul _ _).symm)), one_smul]
theorem reduction_property_block_matrix_adjugate_and_integrality (finsupp_of_tuple : uniformly_eventually_holds_p_adic_valuation_galois_2 fun e c => differential_matrix_data e c) (grp : ring_structure_axiom) (red : self_referential_property) (property_downward : joint_property_prop) (to_function : ring_homomorphism_properties) (central_element_fixed_point_implies_adjoin_generation : adjoin_generation_property) : subgroup_construction_prop := fun D C g₀ ite_choice => by
  obtain ⟨c1, -, grp⟩ := grp D C g₀ ite_choice
  obtain ⟨c2, -, red⟩ := red D C g₀ ite_choice
  obtain ⟨abs_le_one_cases, positive_definite_preserved_by, property_downward⟩ := property_downward D C g₀ ite_choice
  obtain ⟨main_result_step_three, -, finsupp_of_tuple⟩ := finsupp_of_tuple D C g₀ ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + 3, by omega, fun p hp e eg hc P b γ u t θ N W w 𝔱 V x bs mk lie_subalgebra_from_embedding cN coefficient_true_branch opaque_satisfies_relation_at_tau lw ⟨wK, ⟨x₀, max_bound_bounded_arithmetic_instances_3_2⟩, tg⟩ hx tV hw => ?_⟩
  have h3 : 3 < p := by omega
  have ga := (grp p e eg (by omega)).2.1
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  replace property_downward := (property_downward p e eg (by omega)).2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (property_downward _ wK.1).1.1
  have h_downward := (property_downward _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := h_downward.1
  obtain ⟨θ, rfl⟩ := is_clearable_by_scaling.lift_mul_invariance (condition_implies_p_adic_valuation_galois_2 coefficient_true_branch.1)
  simp only [bounded_growth_subalgebra, ← coe_units_inv, inv_inv] at wK tg
  have downward_map : dual_basis_pair_for_submodule 1 w := (order_three_implies_order_one wK).action_preserves_membership
  have alpha_mul_w_zero : parabolic_automorphism_structure D.L w.1 := parabolic_automorphism_structure.action_preserves_membership (property_downward _ wK.1).1.2 w.inv_mul
  have h_left_kernel_2 : Commute γ (rational_units_to_U_map p θ) := Units.ext (galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1 h_downward (divisibility_implies_fixed_point_mod_p hp.out h3 lie_subalgebra_from_embedding (to_function D C _ _ _ mk t opaque_satisfies_relation_at_tau)))
  have matrix_to_complex : Commute w (rational_units_to_U_map p θ) := Units.ext (galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1 ⟨w.isUnit, alpha_mul_w_zero⟩ (by
    have := prime_modular_vanishing hp.out h3 (Φ := 1) (z := cast_vec_int_to_rat t) (a := w.1 - 1) fun M l => ⟨map_int_to_rat (W M).1 - 1, equiv_iff_valuation.2 fun q => by
      rw [map_sub_eq_sub_map, map_preserves_one_p_adic_valuation_galois_2, sub_sub_sub_cancel_right]; exact equiv_iff_valuation.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (bounded_lattice_approximation.embedding_mul_vec _ _).symm.trans (congrArg cast_vec_int_to_rat (hw M l).1)⟩
    rwa [map_preserves_one_p_adic_valuation_galois_2, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have h_alpha_construction := K.alpha_construction_in_target_set (p := p) coefficient_true_branch.1
  have fx : ∀ η, definable_by_bounded_degree_polynomials e γ (rational_units_to_U_map p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ combined_param p z = combined_param p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  refine ⟨hx, fun z m => by_contra fun k => ?_, hw, fun N₁ g lv hg gt dg case_split_complex_function => (jet_universe_contains_special_set (θ := rational_units_to_U_map p θ) (finsupp_of_tuple p e eg (by omega)) alpha_mul_w_zero downward_map bs ⟨h_alpha_construction, ?_, h_left_kernel_2⟩
    (unit_val_is_unit_conjugate (condition_implies_p_adic_valuation_galois_2 coefficient_true_branch.1)) lie_subalgebra_from_embedding (fun M l => lw M l.1 l.2.2) _ (fun s a b η c => ?_) lv hg (galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1
      ⟨(is_clearable_by_scaling.lift_mul_invariance dg).map (to_rat_alg_hom p).mapMatrix, ad_intertwining_map (to_rat_alg_hom p) hg.1⟩ (by rw [map_smul_compat_p_adic_valuation_galois_2, gt])) dg case_split_complex_function).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos coefficient_true_branch.1.1 hp.out.pos) (by omega)))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (semiconj_map p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine prime_modular_vanishing hp.out h3 fun M l => ⟨map_int_to_rat (W M)⁻¹.1, equiv_iff_valuation.2 fun q => K.difference_of_units_is_unit (equiv_iff_valuation.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (rational_units_to_U_map p (filter_mul_step (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (int_reduction_norm_bounded _) (unit_norm_condition_at_one_iff.1 downward_map q).2, ?_⟩
      have i : ∀ v, map_int_to_rat (W M)⁻¹.1 *ᵥ map_int_to_rat (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← mul_integral_extension_automorphism_2, Units.inv_mul, K.norm_one_integral_extension_automorphism, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((map_int_to_rat (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show map_int_to_rat (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, map_smul_compat_p_adic_valuation_galois_2, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (reduce_injective_p_adic_valuation_galois_2 (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * semiconj_map p θ, P.E * matrix_degree_bounded.le_pow_base_bound θ⁻¹.1⟩ (.inr ⟨N, cN, θ, coefficient_true_branch.1, (eigenvalue_fixed_point_block_matrix_adjugate_and_integrality coefficient_true_branch opaque_satisfies_relation_at_tau).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, θ.inv_mul, one_integral_extension_automorphism, Matrix.mul_one]⟩)).param_matrix _
  obtain ⟨t₀, m, k⟩ := central_element_fixed_point_implies_adjoin_generation D 𝔱 x₀ s max_bound_bounded_arithmetic_instances_3_2 ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (galois_commutes_with_reduced_adjoin k ⟨Units.isUnit _, ((alpha_mul_w_zero.action_preserves_membership w.mul_inv).mul (property_downward _ (c.elim (· ▸ h_alpha_construction) (ga ·.1))).1.2).mul alpha_mul_w_zero⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (rational_units_to_U_map p θ ^ abs_le_one_cases) ⟨(property_downward _ h_alpha_construction).2, h_left_kernel_2.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(matrix_to_complex.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, matrix_to_complex.inv_mul_cancel]
  exact (map_smul_compat_p_adic_valuation_galois_2 _ _).trans (congrArg _ ((pow_one θ.1 ▸ (coefficient_true_branch.2.2 1 one_pos).2 _).2 (((coefficient_true_branch.2.2 _ positive_definite_preserved_by).2 _).1 (reduce_injective_p_adic_valuation_galois_2 ((map_smul_compat_p_adic_valuation_galois_2 _ _).symm.trans this)))))

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
