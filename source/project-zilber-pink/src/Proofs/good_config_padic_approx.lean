import Proofs.real_matrix_complex_embedding

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive.S
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.M
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element height_growth_structure)
open matrix_determinant_diophantine_approximation (map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs)
open LT.A (fixed_weight_structure transcendental_witness)
open Top.U (p_adic_val map_int_poly_to_rat)
variable {D : data_bundle_almost_complex_lattice_automorphic} {J : vec_2 D.n ℝ} {E : filtration_structure_filtration_weight_decomposition} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : fixed_weight_structure → ι → ℤ}
  {𝔪 : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)} {ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ}
  {z : sq_matrix m ℝ} {n : fixed_weight_structure → ℤ} {K : normal_basis_data E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : fixed_weight_structure → algebraic_structure_data_centralizer_adjoin_approximation ι} {c : sq_matrix m ℂ}

theorem good_configuration_under_representation_transfer (M : main_structure_graded_algebra_evaluation_complex J E h ν 𝔪 ρ β ϱ ψ a z n) {G G' : algebraic_structure_data_centralizer_adjoin_approximation ι} (o : kl_pair_conditions E h ν 𝔪 G G') (R : algebraic_conditions D J E h ν 𝔪 (matrix_conjugate ρ G G')) :
    main_structure_graded_algebra_evaluation_complex J E h ν 𝔪 (matrix_conjugate ρ G G') (G' * β) ϱ ψ a z n := by
  obtain ⟨K, γ, α, δ, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance, p_adic_quotient_comp⟩ := M.fr
  obtain ⟨i, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  refine ⟨⟨R, M.matrix_int_to_zmod.2⟩, ⟨K, γ * G, α, δ, matrix_product_in_E one_le_two_pow_nat bound_iterated, matrix_product_in_E k_leq_R_bound one_le_I_one, fun t u => ?_, ?_, ?_, ?_, p_adic_quotient_comp⟩, fun j => ?_, fun σ =>
    ⟨(M.integral_matrix_properties σ).1.imp fun c e => ?_, ?_⟩, M.transpose_relation⟩
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), card_le_two_pow_T]
    split_ifs with d
    · rw [d, one_mul, map_eq_mapMatrix, map_eq_mapMatrix, ← map_mul, i', map_one]
    · simp
  · rwa [Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · have : G'ᴴ * diagonal (δ • h) * G' = diagonal (δ • h) := by
      rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
      conv_lhs => rw [← positive_definite_preserved_by, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul, mul_assoc _ G, i, conjTranspose_one, one_mul, mul_one]
    rwa [conjTranspose_mul, Matrix.mul_assoc βᴴ, ← Matrix.mul_assoc _ G', Matrix.mul_assoc βᴴ, this]
  · rw [point_satisfies_conditions, Matrix.mul_assoc, poly_struct_invariance]; simp
  · rw [point_satisfies_conditions, Matrix.mul_assoc, M.t_pow_r_eq j, show matrix_conjugate ρ G G' _ = G' * (ρ (Pi.single j 1) * G) from rfl, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · rw [Matrix.map_mul, Matrix.mul_assoc, e, Matrix.mul_smul]
  · have u : G' * digit_weighted_with_piecewise_gamma (ν σ) = digit_weighted_with_piecewise_gamma (ν σ) * G' := by
      linear_combination (norm := noncomm_ring) i' * digit_weighted_with_piecewise_gamma (ν σ) * G' - G' * digit_weighted_with_piecewise_gamma (ν σ) * i - G' * o.mapped_G_satisfies_condition σ * G'
    rw [Matrix.map_mul, Matrix.mul_assoc, (M.integral_matrix_properties σ).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext p q
    have := congrArg σ (congrFun₂ u p q)
    simp only [digit_weighted_with_piecewise_gamma, ← diagonal_smul, mul_diagonal, diagonal_mul, map_mul, map_intCast, map_apply, Pi.smul_apply,
      smul_eq_mul] at this ⊢
    push_cast
    linear_combination -2 * I * this
theorem adjoin_membership_from_galois_equiv (R : algebraic_conditions D J E h ν 𝔪 ρ) (K : normal_basis_data E) {ω ω' : sq_matrix D.n ℚ} {f f' : ℂ} (b : ∀ x, ρ (map_ofReal_formula ω *ᵥ x) = f • ρ x)
    (b' : ∀ x, ρ (map_ofReal_formula ω' *ᵥ x) = f' • ρ x) (u : f ∈ E) (u' : f' ∈ E) (e : ∀ σ τ : fixed_weight_structure, σ f = τ f → σ f' = τ f') :
    ω' ∈ Algebra.adjoin ℚ {ω} := by
  obtain ⟨p, k⟩ := interpolation_on_finset fun t u => e (K.s t) (K.s u)
  refine hensel_lemma_style (p := p) (ext_iff_mulVec.2 fun x => representation_injective R fun σ => show filter_add_step ρ σ (map_ofReal_formula ω' *ᵥ x) = filter_add_step ρ σ (p.aeval (map_ofReal_formula ω) *ᵥ x) from ?_)
  obtain ⟨t, d⟩ := K.block_to_move_alt σ
  rw [filter_add_step, gal_commutes_with_matrix_mulVec, b', graded_pair_smul, d _ u', ← k, ← d _ u, ← filter_add_step]
  clear k
  induction p using Polynomial.induction_on generalizing x with
  | C w => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, filter_add_step, filter_add_step, star_commutes_with_smul, map_smul, graded_pair_smul,
      σ.apply_symm_apply, Polynomial.eval_C]
  | add p q v w => rw [Polynomial.eval_add, add_smul, v, w, map_add, add_mulVec]; simp only [matrix_representation_expansion, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  | monomial j w v => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, ← v, filter_add_step, filter_add_step, gal_commutes_with_matrix_mulVec, b, graded_pair_smul,
      smul_smul, Polynomial.eval_mul_X]
theorem main_structural_instance (exists_commute : bounded_norm_at_origin_property) (cut : dependence_transfer_lemma) : hypothesis_positive_definite_and_commutation := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M => by
  obtain ⟨K, γ, α, δ, k⟩ := main_structure_holds M
  have R := M.matrix_int_to_zmod.1
  have s := R.mem.2.1.2.2
  have := R.mem.2.1.1
  have := index_type_nonempty R
  obtain ⟨w, zeta_first_n_coords⟩ := k.zeta_first_n_coords
  obtain ⟨-, c1, c2⟩ := exists_commute D J E ι h ν 𝔪 ρ R
  obtain ⟨ω, one_le_I_one, one_le_two_pow_nat⟩ := c2 _ (mul_mem k.al.1 k.al.1) (by rw [star_mul', k.al.2, neg_mul_neg])
  have property_B_monotone_in_R : ∀ σ, conjugate_tau σ α = -σ α := fun σ => (s σ α k.al.1).2.symm.trans (by rw [k.al.2, map_neg])
  refine ⟨fun G G' o => good_configuration_under_representation_transfer M o ((cut D J E ι h ν 𝔪 ρ R).1 G G' o), fun _ => k.f.exists_rational_commutant, fun i j => ⟨mapMatrix_injective ?_, mapMatrix_injective ?_, mapMatrix_injective ?_⟩,
    ⟨mapMatrix_injective ?_, fun d => ?_, mapMatrix_injective ?_, (k.f.minimal_degree_none_coefficient k.al.1 k.pr k.semiconj_map).1, map_r_matrix_injective ?_, ?_, ω, one_le_I_one, fun i => mapMatrix_injective ?_, fun ω' o => ?_⟩,
    fun d => ?_, fun c u v => ?_, k.f.psi_times_exp_j_is_posdef ((ofReal_conj_compatibility ψ).trans k.embed_to_r_vector) k.sd k.q_form_on_scaled_imaginary_element k.sg⟩
  · rw [mapMatrix_sub_x, mapMatrix_mul, mapMatrix_mul, mapMatrix_linear_combination, ← coe_single_eq_algebraMap_single, ← coe_single_eq_algebraMap_single, ← k.p_adic_span_submodule]
    exact congrArg _ (funext fun l => (ad_single_entry_computation i j l).trans (Rat.cast_intCast _).symm)
  · rw [mapMatrix_add_x, mapMatrix_mul, mapMatrix_mul, mapMatrix_transpose, mapMatrix_zero_x, ← coe_single_eq_algebraMap_single, k.ad_L_anticommutes_with]
  · rw [mapMatrix_mul, mapMatrix_mul, ← coe_single_eq_algebraMap_single, k.scaled_matrix k.semiconj_map (k.map_to_real_x _)]
  · rw [show map_ofReal_formula ψᵀ = (map_ofReal_formula ψ)ᴴ from Matrix.ext fun _ _ => (star_ratCast _).symm, show map_ofReal_formula (-ψ) = -map_ofReal_formula ψ from
      Matrix.map_neg _ Rat.cast_neg _, k.embed_to_r_vector, descent_quadratic_form_hermitian, ← add_eq_zero_iff_eq_neg, descent_quadratic_form_add]
    simp only [neighborhood_structure, diagonal_conjTranspose, diagonal_add, Pi.star_apply, k.sd, neg_add_cancel, diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul, Finset.sum_const_zero]
  · have := congrArg det (k.f.inverse_product_galois_spectral_extension (X := fun σ => diagonal fun p => (σ (δ * h p))⁻¹) (Y := fun σ => diagonal fun p => σ (δ * h p))
      fun σ => by simp only [diagonal_mul_diagonal, inv_mul_cancel₀ (k.zero_linear_map σ _), diagonal_one])
    rw [← k.embed_to_r_vector, det_mul, show (map_ofReal_formula ψ).det = _ from ((Rat.castHom ℂ).map_det ψ).symm, d] at this
    simp at this
  · rw [mapMatrix_add_x, mapMatrix_mul, mapMatrix_mul, mapMatrix_transpose, mapMatrix_zero_x, k.embed_to_r_vector]
    exact descent_quadratic_form_anticommutator k.semiconj_map fun σ => by simp [property_B_monotone_in_R]
  · rw [map_add, map_mul, map_mul, ofReal_transpose, ofReal_conj_compatibility, map_zero, k.embed_to_r_vector]
    exact descent_quadratic_form_anticommutator zeta_first_n_coords fun σ => by
      rw [k.f.exp_action_on_X zeta_first_n_coords σ, show (((I * w σ) • (1 : algebraic_structure_data_centralizer_adjoin_approximation ι)).map star)ᵀ = _ from conjTranspose_smul (I * w σ) (1 : algebraic_structure_data_centralizer_adjoin_approximation ι)]; simp
  · obtain ⟨p, e⟩ := k.f.poly_eval_comp k.pr k.semiconj_map zeta_first_n_coords fun t => ⟨_, rfl⟩
    exact hensel_lemma_style (p := p) (e.trans (congrArg (p.aeval ·) (ofReal_conj_compatibility a).symm))
  · rw [mapMatrix_linear_combination, mapMatrix_mul, mapMatrix_mul, ← coe_single_eq_algebraMap_single]
    refine k.f.ext (k.map_to_real_x _) ((k.semiconj_map.mul k.semiconj_map).mul (k.map_to_real_x _)) fun σ => ?_
    rw [show (p_adic_val ℂ fun l => ω l i) = map_ofReal_formula ω *ᵥ Pi.single i 1 from (mulVec_single_one (map_ofReal_formula ω) i).symm, filter_add_step, filter_add_step, gal_commutes_with_matrix_mulVec, one_le_two_pow_nat, graded_pair_smul]
    simp [smul_smul]
  · obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := c1 ω' o
    refine adjoin_membership_from_galois_equiv R K one_le_two_pow_nat l_fixes_vector_c (mul_mem k.al.1 k.al.1) f1 fun σ τ e => ?_
    rw [map_mul, map_mul, mul_self_eq_mul_self_iff, ← property_B_monotone_in_R] at e
    exact e.elim (k.pr _ _ · f f1) fun e => (k.pr _ _ e f f1).trans ((s τ f f1).2.symm.trans (congrArg τ f2))
  · obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := R.mem.2.1.2.1
    have : α = 0 := (smul_eq_zero.1 (k.f.inj k.semiconj_map .integrable_zero_2 ((congrArg map_ofReal_formula d).trans mapMatrix_zero_x) (.refl ℂ))).resolve_right one_ne_zero
    exact k_leq_R_bound (conj_eq_iff_im.1 (k.pr starRingAut (.refl ℂ) (by simp [this]) b bound_iterated))
  · obtain ⟨X, q⟩ := k.int_to_rat_coe (c := map_ofReal_formula c) (by rw [← mapMatrix_mul, u, mapMatrix_mul])
    obtain ⟨p, e⟩ := k.f.poly_eval_comp k.pr k.semiconj_map q fun t => k.scalar_form_under_central_commutation q (fun x => by
      simp only [complex_matrix_linear_combination, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← mapMatrix_mul, v]) _
    exact hensel_lemma_style e
end almost_complex_lattice_automorphic.matrix_factorization_inductive.S
