import Proofs.approx_preservation
import Proofs.centralizer_intertwining

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive.S
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.M
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element height_growth_structure)
open matrix_determinant_diophantine_approximation (map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs)
open LT.A (fixed_weight_structure transcendental_witness)
open Top.U (p_adic_val map_int_poly_to_rat)
open fast_growing_bounds_algebraic.basis_existence_decomposition (separable_property bounded_coefficient_growth sc_algebraic_structure_property bounded_by_power_of_scheme smooth_implies_smooth_alt r_le_f_r f_preserves_bound iterate_preserves_bound up k_leq_R_bound limit_coordinate_one algebraic_element_preserved_forward height_of_map_injective height_mul_basis_existence_decomposition height_sub_basis_existence_decomposition height_neg_basis_existence_decomposition height_finset_prod_basis_existence_decomposition height_dot_product strong_pred_mul_left sup_norm_finset_sum_matrix adjoint_mult_preserves_integrality property_iff diag_bound_mono)
open fast_growing_bounds_algebraic.basis_existence_decomposition.approximation_preservation_maps
open fast_growing_bounds_algebraic.tower_exp_and_integral_bounds (denominator_monotone zero_bounded_tower_exp_and_integral_bounds alpha_k_is_integer property_preserved_under_inverse mv_poly_height_bound_mono)
theorem growth_condition_transfer {𝔉 𝔊 : ℕ → ℕ} (hg : separable_property 𝔉 𝔊) (ln : bounded_coefficient_growth 𝔉) : fast_growing_bounds_algebraic.basis_existence_decomposition.jet_uniqueness_up_to_twist 𝔊 :=
    fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M N₀ H H' φ φ' J' h_approx_field h_move_result twist_data U U' e b₀ ci cm sβ R' R u r => by
  obtain ⟨u, h_val_order, h_disjoint_sum, g_at_base⟩ := u
  have l := r_le_f_r hg.1 N₀
  have := index_type_nonempty R
  obtain ⟨K, γ, α, δ, k⟩ := main_structure_holds M
  obtain ⟨e', (r' : point_satisfies_conditions β _ e')⟩ := k.f.exists_rational_commutant (indicator_in_subalgebra U')
  have q := quadratic_form_indicator r'
  obtain ⟨e1, e2, -⟩ := k.idempotent_commutation_properties r'
  obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := u.sub
  obtain ⟨Ψ, embed_to_r_vector, hΨ⟩ := existence_of_rational_polynomial_solution hg.1 (f_preserves_bound hg.1 b₀) (ci.trans l) k.f (cm.trans l) (sβ.mono l) (indicator_nnreal_module_map_teichmuller hg.1 b₀ ln k.f cm sβ)
    ((K_d_leq_m k.f).trans (cm.trans l)) fun p q => ⟨(h_disjoint_sum p q).1.trans l, fun w => ((h_disjoint_sum p q).2 w).trans (Int.ofNat_le.2 l)⟩
  have property_embedding_monotone_in_R := fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (hg.iterate_le_g_r N₀ 2) (rational_vector_intertwining hg.1 b₀ ln ci k.f cm sβ (X := linear_map_lift U') (diagonal_matrix_approximation_preservation_maps b₀ fun p => by
    split_ifs; exacts [limit_coordinate_one b₀, zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b₀)]) r')
  extract_lets Γ at g_at_base
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : fixed_weight_structure) Y, Γ (block_diag σ Y) = block_diag σ (Γ Y) := fun σ Y => by simp only [Γ, ← map_eq_mapMatrix, map_aeval_composition]
  clear_value Γ
  refine ⟨e', mapMatrix_injective ((mapMatrix_mul _ _).trans (k.f.ext (q.mul (quadratic_form_indicator r)) q fun _ => ?_)), fun b y => ?_, trivial_conjunction_from_prop (fun w₀ => ⟨⟨e1, e2, Q_with_boundary_implies_membership k R q fun t => by
    rwa [mapMatrix_fixes_lie_rep_solution_2], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => commutation_with_idempotent_element k R q u.iso, w₀.2.imp fun _ => And.right⟩)
    ⟨property_embedding_monotone_in_R, Ψ, fun i j => mv_poly_height_bound_mono (embed_to_r_vector i j) (hg.iterate_le_g_r N₀ 8), fun g G hG s1 s2 cancellation_mod_three existence_bound_nat_param iterated_ack_right_bound => ?_⟩⟩
  · rw [linear_map_lift, linear_map_lift, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := membership_implies_existence_of_Q k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, mapMatrix_symm_left_inv, mapMatrix_fixes_lie_rep_solution_2] using congrArg (block_diag σ) (triple_product_of_t_minus_one_is_zero _ (y σ))
  · simpa only [map_mul, filter_add_step, mapMatrix_symm_left_inv, mapMatrix_fixes_lie_rep_solution_2, map_zero, RingEquiv.symm_symm] using congrArg (block_diag σ)
      (k.f.inj ((f_subadditivity_property k x).mul q) .integrable_zero_2 y σ.symm)
  obtain ⟨X, v⟩ := existence_of_Q_under_idempotent_condition k q s2 cancellation_mod_three
  have eval_all_zero := hΨ g X v
  rw [← hG] at eval_all_zero
  have y := fun t => g_at_base.2 (block_diag (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, mapMatrix_fixes_lie_rep_solution_2] using congrArg (block_diag (K.s t).symm)
      (k.f.inj (v.mul (Q.one_2.sub_2 q)) (Q.one_2.sub_2 q) s2 (K.s t))) (commutation_of_U_C_U_with_X k R q v cancellation_mod_three t) (determinant_one_under_adjoin_condition k v existence_bound_nat_param t) (k.f.spec v iterated_ack_right_bound _)
  simp only [o] at y
  have s := transpose_psi_relation_under_Gamma k R v eval_all_zero s1 o fun t => (y t).2.2.2
  have R₁ : algebraic_conditions D J E h ν 𝔪 (ρ ∘ₗ (map_ofReal_formula (1 : sq_matrix D.n ℚ)).mulVecLin) := by
    rw [show map_ofReal_formula (1 : sq_matrix D.n ℚ) = 1 from Top.U.matrix_map_rat_cast_one, mulVecLin_one, LinearMap.comp_id]; exact M.matrix_int_to_zmod.1
  refine ⟨fun d => k.f.ext eval_all_zero .one_2 fun σ => by rw [k.f.inj v .one_2 d σ, g_at_base.1], k.f.ext' (eval_all_zero.mul q) (v.mul q) fun t => by
    simpa only [map_mul, mapMatrix_symm_left_inv, mapMatrix_fixes_lie_rep_solution_2] using congrArg (block_diag (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    top_divides_y0 k R eval_all_zero s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := membership_implies_existence_of_Q k R b
    exact k.f.ext' (v'.mul eval_all_zero) (eval_all_zero.mul v') fun t => by
      simpa only [map_mul, mapMatrix_symm_left_inv] using congrArg (block_diag (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show map_ofReal_formula (1 : sq_matrix D.n ℚ) = 1 from Top.U.matrix_map_rat_cast_one, one_mulVec] using top_divides_y0 k R₁ eval_all_zero s (fun t => (y t).2.2.1 _
      fun Y b => M.matrix_int_to_zmod.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.matrix_int_to_zmod.1.ran _))) x
end almost_complex_lattice_automorphic.matrix_factorization_inductive.S
