import Proofs.real_matrix_complex_embedding
import Proofs.lie_algebra_ad_stability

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

open NormedSpace in
theorem exists_fixed_point_exp_decomposition {k : ℕ} {L : structure_alt_jac k} {J y : vec_2 k ℝ} {t : sq_matrix k ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (hy : y ∈ affine_set L J) (b : parabolic_automorphism_structure L t) (s : t * t = 1)
    (u : t *ᵥ J = J) (v : t *ᵥ y = y) : ∃ Y, t *ᵥ Y = Y ∧ y = exp (ad L ℝ Y) *ᵥ J := by
  obtain ⟨Y, p, -, rfl⟩ := (lie_algebra_property_instance _ L J left_kernel_of_one_minus_eps).2.2.2.2.2.1 y hy
  replace p : almost_complex_lattice_automorphic.L.eigenvector_equation L J Y := by
    replace p : (1 + ad L ℝ J ^ 2) *ᵥ Y = 0 := p
    rw [almost_complex_lattice_automorphic.L.eigenvector_equation, left_mult_conjugation, add_mulVec, smul_mulVec, eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans p), one_mulVec]
    module
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie left_kernel_of_one_minus_eps) (p.sym left_kernel_of_one_minus_eps)
  have k : ∀ x, t *ᵥ x = x → Commute t (left_mult_conjugation L x) := fun x e => by
    have := b.left_mult_conjugation s (y := x)
    rw [e] at this
    exact ((congrArg (· * t) this).trans (by rw [mul_assoc, s, mul_one])).symm
  have q := (k _ u).mul_right (k _ v)
  rw [p.e_is_idempotent left_kernel_of_one_minus_eps rfl, (ex_eq_ad_exp c).2, ← map_mul] at q
  have i : Set.InjOn (Real.exp ∘ Neg.neg * Real.exp ∘ Neg.neg) c.s := fun x _ y _ e =>
    neg_injective (Real.exp_injective ((mul_self_inj (Real.exp_pos _).le (Real.exp_pos _).le).1 e))
  have w : Commute t (ad L ℝ Y) := by
    rw [← c.id, c.ext id (Polynomial.aeval _ (Lagrange.interpolate c.s _ id)) fun x m => by
      rw [Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval, Lagrange.eval_interpolate_at_node _ i m],
      ← Polynomial.aeval_algHom_apply]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton ℝ _) q
  exact ⟨Y, ad_L_injective_char_zero left_kernel_of_one_minus_eps (by rw [b.ad_linear_expansion s, w.eq, mul_assoc, s, mul_one]), rfl⟩
theorem double_commutator_identity (R : algebraic_conditions D J E h ν 𝔪 ρ) {U t} (A : local_data_structure_p_adic_valuation_galois_2 ρ (trace_sequence U) t) : t * t = 1 := ext_iff_mulVec.2 fun x => rho_injective_on_vectors R (by
  rw [← mulVec_mulVec, ← matrix_mulVec_coe_commutes, ← matrix_mulVec_coe_commutes, one_mulVec, ← mul_one (ρ _), ← complement_indicator_idempotent U, ← mul_assoc, A, mul_assoc, A, ← mul_assoc, complement_indicator_idempotent,
    one_mul])
theorem rho_commutes_with_fixed_element {U t x} (A : local_data_structure_p_adic_valuation_galois_2 ρ (trace_sequence U) t) (e : map_ofReal_formula t *ᵥ x = x) (σ : fixed_weight_structure) : ρ (σ ∘ x) * linear_map_lift U = linear_map_lift U * ρ (σ ∘ x) :=
  commutation_equivalence.1 (by rw [← A, ← gal_commutes_with_matrix_mulVec, e])
open NormedSpace in
theorem complex_vanishing_condition_from_trace_rank : hypothesis_trace_and_rank_conditions := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M h_move_result U t e N N' lv A iso transpose_J_fromRows_identity r cp iterated_power_tower_bounded_height_finiteness tr => by
  obtain ⟨K, γ, α, δ, k⟩ := main_structure_holds M
  have R := M.matrix_int_to_zmod.1
  have q := quadratic_form_indicator r
  have s := double_commutator_identity R A
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ := k.idempotent_commutation_properties r
  have fx : ∀ x, map_ofReal_formula t *ᵥ x = x → complex_matrix_linear_combination ϱ x * map_ofReal_formula e = map_ofReal_formula e * complex_matrix_linear_combination ϱ x := fun x u => k.f.ext ((k.map_to_real_x x).mul q) (q.mul (k.map_to_real_x x)) fun σ => by
    simpa only [map_mul, mapMatrix_fixes_lie_rep_solution_2] using! congrArg (block_diag σ) (rho_commutes_with_fixed_element A u σ.symm)
  refine ⟨⟨e1, e2, g_inverse_lipschitz, fun x => ⟨fun u => mapMatrix_injective ?_, fun u => rho_injective_on_vectors R ?_⟩⟩, fun c u v => mapMatrix_injective ?_, fun y hy ty => ?_⟩
  · rw [mapMatrix_mul, mapMatrix_mul, mapMatrix_linear_combination, fx _ (by rw [matrix_mulVec_coe_commutes, u])]
  · have : ρ (p_adic_val ℂ x) * linear_map_lift U = linear_map_lift U * ρ (p_adic_val ℂ x) :=
      k.f.inj ((k.map_to_real_x (p_adic_val ℂ x)).mul q) (q.mul (k.map_to_real_x (p_adic_val ℂ x))) (by rw [← mapMatrix_linear_combination, ← mapMatrix_mul, u, mapMatrix_mul]) (.refl ℂ)
    rw [← matrix_mulVec_coe_commutes, ← mul_one (ρ _), ← complement_indicator_idempotent U, ← mul_assoc, A, ← commutation_equivalence.2 this, mul_assoc, complement_indicator_idempotent, mul_one]
  · obtain ⟨X, w⟩ := k.int_to_rat_coe (c := map_ofReal_formula c) (by rw [← mapMatrix_mul, u, mapMatrix_mul])
    have w' := Q.proportional_entries_from (w (.refl ℂ))
    rw [mapMatrix_mul, mapMatrix_mul]
    refine k.f.ext (w'.mul q) (q.mul w') fun σ => ?_
    rw [← mapMatrix_fixes_lie_rep_solution_2 σ U, map_eq_mapMatrix, ← map_mul, ← map_mul]
    refine congrArg _ (cp _ fun Y y b => smul_right_injective _ (two_ne_zero' ℂ) ?_)
    obtain ⟨x, rfl, -⟩ := R.lift Y y
    have g : (2 : ℂ) • ρ x = ∑ l, x l • ρ (p_adic_val ℂ ((1 + t) *ᵥ Pi.single l 1)) := by
      simp only [← matrix_mulVec_coe_commutes, coe_single_eq_id_single]
      refine Eq.trans ?_ (rho_linear_decomposition (ρ ∘ₗ (map_ofReal_formula (1 + t)).mulVecLin) x)
      rw [LinearMap.comp_apply, mulVecLin_apply, mapMatrix_add_x, show map_ofReal_formula (1 : sq_matrix D.n ℚ) = 1 from Top.U.matrix_map_rat_cast_one, add_mulVec, one_mulVec,
        map_add, ← mul_one (ρ (_ *ᵥ x)), ← complement_indicator_idempotent U, ← mul_assoc, A, ← commutation_equivalence.2 b, mul_assoc, complement_indicator_idempotent, mul_one, two_smul]
    simp only [← mul_smul_comm _ (X _), ← smul_mul_assoc _ (ρ x), g, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    have y := k.map_to_real_x (p_adic_val ℂ ((1 + t) *ᵥ Pi.single l 1))
    exact congrArg _ (k.f.inj (w.mul y) (y.mul w) (by
      rw [← mapMatrix_linear_combination, ← mapMatrix_mul, v _ (by rw [mulVec_mulVec, mul_add, s, mul_one, add_comm]), mapMatrix_mul]) (.refl ℂ) :)
  have left_kernel_of_one_minus_eps : J ∈ special_mu_set D.L := connectedComponentIn_subset _ _ R.mem.1
  have ht : parabolic_automorphism_structure D.L (over_morphism_component_properties t) := Top.U.intertwines_ad.bounded_of_le ℝ iso.2.2.1
  obtain ⟨Y, norm_via_algebra_map, rfl⟩ := exists_fixed_point_exp_decomposition left_kernel_of_one_minus_eps ((connectedComponentIn_eq R.mem.1).le hy) ht
    ((Top.U.matrix_map_rat_cast_mul t t).symm.trans (s ▸ Top.U.matrix_map_rat_cast_one)) transpose_J_fromRows_identity ty
  obtain ⟨φ, hφ⟩ : ∃ φ : vec_2 D.n ℝ →ₗ[ℝ] sq_matrix m ℝ, ∀ x, ∑ l, x l • over_morphism_component_properties (ϱ l) = φ x :=
    ⟨Fintype.linearCombination ℝ fun l => over_morphism_component_properties (ϱ l), fun _ => rfl⟩
  have p : ∀ x, real_cast_bound_at_level (φ x) = complex_matrix_linear_combination ϱ (unit_conjugate x) := fun x => by rw [← hφ, approx_sum_type_extend]
  have algebraic_extension_formally_etale : ∀ x, integrality_conditions_main t x = x → φ x * over_morphism_component_properties e = over_morphism_component_properties e * φ x := fun x u => map_r_matrix_injective (by
    rw [map_mul, map_mul, p, ofReal_conj_compatibility, fx _ (by rw [← map_mulVec_2, u])])
  have g1 := exp_conjugation_matrix_version φ (A := ad D.L ℝ Y) (δ := φ Y) fun x => map_r_matrix_injective (by
    rw [map_sub, map_mul, map_mul, p, p, p, mat_vec_mul_commutes_real_embedding, ← ad_complex_lifts_real, k.p_adic_span_submodule])
  have g2 := matrix_intertwines_exp (algebraic_extension_formally_etale Y norm_via_algebra_map).symm
  obtain ⟨w, zeta_first_n_coords⟩ := k.zeta_first_n_coords
  have eta2_over_eta3_cubed := matrix_intertwines_exp (map_r_matrix_injective (by rw [map_mul, map_mul, p, k.scaled_matrix zeta_first_n_coords (k.map_to_real_x _)]) : z * φ Y = φ Y * z)
  have analytic_zeta_polynomial_dependence_result := matrix_intertwines_exp (map_r_matrix_injective (by rw [map_mul, map_mul, ofReal_transpose, map_neg, p, ofReal_conj_compatibility, transpose_neg, neg_mul,
    eq_neg_of_add_eq_zero_right (k.ad_L_anticommutes_with _)]) : over_morphism_component_properties ψ * φ Y = (-φ Y)ᵀ * over_morphism_component_properties ψ)
  have integer_null_vector_existence_result := exp_delta_mul_exp_neg_delta (φ Y)
  have existence_bound_lie_auxiliary := matrix_intertwines_exp ((ht Y).trans (by rw [norm_via_algebra_map]))
  have main_hypotheses_implication_lie_lattice_entry_bounds := exp_delta_mul_exp_neg_delta (ad D.L ℝ Y)
  have secondary_hypotheses_implication := exp_conjugation_formula (L := D.L) Y
  rw [exp_transpose] at analytic_zeta_polynomial_dependence_result
  generalize exp (φ Y) = g, exp (-φ Y) = g', exp (ad D.L ℝ Y) = G, exp (-ad D.L ℝ Y) = G' at g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result existence_bound_lie_auxiliary main_hypotheses_implication_lie_lattice_entry_bounds secondary_hypotheses_implication
  have esymm_small_valuation_identity_gaussian_sum_period_domain := mul_eq_one_comm.1 integer_null_vector_existence_result
  replace g1 : ∀ x, φ (G *ᵥ x) = g * φ x * g' := fun x => by
    linear_combination (norm := noncomm_ring) g * g1 x * g' - integer_null_vector_existence_result * φ (G *ᵥ x) * g * g' - φ (G *ᵥ x) * integer_null_vector_existence_result
  have ge : over_morphism_component_properties e * g' = g' * over_morphism_component_properties e := by linear_combination (norm := noncomm_ring) g' * over_morphism_component_properties e * integer_null_vector_existence_result - esymm_small_valuation_identity_gaussian_sum_period_domain * over_morphism_component_properties e * g' - g' * g2 * g'
  have j : eval2_hom_from_subring ϱ z (G *ᵥ J) = g * eval2_hom_from_subring ϱ z J * g' := by
    rw [eval2_hom_from_subring, eval2_hom_from_subring, hφ, hφ, g1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← eta2_over_eta3_cubed, mul_assoc z, integer_null_vector_existence_result, mul_one]
  have sq : ∀ Z, (g * Z * g') ^ 2 * over_morphism_component_properties e = g * (Z ^ 2 * over_morphism_component_properties e) * g' := fun Z => by
    linear_combination (norm := noncomm_ring) g * Z * esymm_small_valuation_identity_gaussian_sum_period_domain * Z * g' * over_morphism_component_properties e - g * Z * Z * ge
  refine ⟨⟨?_, fun v u v0 => ?_⟩, fun v ⟨x, hx⟩ u => ?_⟩
  · rw [j, sq, show eval2_hom_from_subring ϱ z J ^ 2 * over_morphism_component_properties e = -over_morphism_component_properties e from map_r_matrix_injective (by
      rw [map_mul, map_neg, pow_two, map_mul, ofReal_conj_compatibility]
      refine k.f.ext ((k.q_form_on_scaled_imaginary_element.mul k.q_form_on_scaled_imaginary_element).mul q) q.neg_2 fun σ => ?_
      simp only [digit_weighted_with_piecewise_gamma, linear_map_lift, ← diagonal_smul, diagonal_mul_diagonal, diagonal_neg]
      congr; funext l
      split_ifs with d
      · rcases iterated_power_tower_bounded_height_finiteness σ l d with b | b <;> simp [b] <;> linear_combination I_mul_I
      · simp), mul_neg, neg_mul, ← g2, mul_assoc, integer_null_vector_existence_result, mul_one]
  · rw [j, ← mul_assoc, ← mul_assoc, analytic_zeta_polynomial_dependence_result, mul_assoc, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mul_assoc,
      ← mulVec_mulVec]
    have b := descent_quadratic_form_mul (K := K) (Y := fun σ => diagonal fun p => σ (δ * h p)) k.q_form_on_scaled_imaginary_element .one_2
    simp only [transpose_one, one_mul, digit_weighted_with_piecewise_gamma, ← diagonal_smul, diagonal_mul_diagonal, ← k.embed_to_r_vector, ← ofReal_conj_compatibility, ← map_mul real_cast_bound_at_level] at b
    refine k.f.positive_definiteness b (fun d => v0 (by rw [← one_mulVec v, ← integer_null_vector_existence_result, ← mulVec_mulVec, d, mulVec_zero])) fun σ l d => ?_
    rw [← u, mulVec_mulVec, ← ge, ← mulVec_mulVec, show ofReal ∘ (over_morphism_component_properties e *ᵥ g' *ᵥ v) = _ from mat_vec_mul_commutes_real_embedding _ _, mulVec_mulVec,
      show (over_morphism_component_properties e).map ofReal = _ from ofReal_conj_compatibility e, q, ← mulVec_mulVec, linear_map_lift, mulVec_diagonal] at d
    have := k.sg σ l
    generalize σ (δ * h l) = x at this ⊢
    rcases iterated_power_tower_bounded_height_finiteness σ l (by_contra fun o => d (by simp [o])) with b | b
    · rw [b, Even.neg_one_zpow ⟨_, rfl⟩] at this
      simpa [b] using this
    · rw [b, Odd.neg_one_zpow ⟨n σ, by ring⟩] at this
      simpa [b, mul_add, show (1 - 2 : ℝ) = -1 by norm_num] using this
  obtain ⟨v, rfl, v1, v2⟩ : ∃ v₀, G *ᵥ v₀ = v ∧ integrality_conditions_main t v₀ = v₀ ∧ ad D.L ℝ J *ᵥ ad D.L ℝ J *ᵥ v₀ = -v₀ := by
    have i := mul_eq_one_comm.1 main_hypotheses_implication_lie_lattice_entry_bounds
    have b : G *ᵥ ad D.L ℝ J *ᵥ G' *ᵥ x = v := by rw [secondary_hypotheses_implication.commutator_x, mulVec_mulVec x G, main_hypotheses_implication_lie_lattice_entry_bounds, one_mulVec]; exact hx
    refine ⟨_, b, ?_, by rw [mulVec_mulVec (G' *ᵥ x), mulVec_mulVec (G' *ᵥ x), ← pow_three, left_kernel_of_one_minus_eps.1, neg_mulVec]⟩
    generalize ad D.L ℝ J *ᵥ G' *ᵥ x = v₀ at b
    have := congrArg (G' *ᵥ ·) (show over_morphism_component_properties t *ᵥ v = v from u)
    rwa [← b, mulVec_mulVec v₀ (over_morphism_component_properties t), existence_bound_lie_auxiliary, ← mulVec_mulVec, mulVec_mulVec _ G', mulVec_mulVec _ G', i, one_mulVec,
      one_mulVec] at this
  rw [hφ, g1, sq, trace_mul_cycle, esymm_small_valuation_identity_gaussian_sum_period_domain, one_mul, show (g * φ v * g') ^ 2 = g * φ v ^ 2 * g' by
    linear_combination (norm := noncomm_ring) g * φ v * esymm_small_valuation_identity_gaussian_sum_period_domain * φ v * g', trace_mul_cycle, esymm_small_valuation_identity_gaussian_sum_period_domain, one_mul]
  refine ofReal_injective ?_
  rw [ofReal_mul, ofReal_mul, ← ofReal_trace, ← ofReal_trace, pow_two, map_mul, map_mul, p, ofReal_conj_compatibility, k.f.trace (((k.map_to_real_x _).mul (k.map_to_real_x _)).mul q),
    k.f.trace ((k.map_to_real_x _).mul (k.map_to_real_x _)), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  generalize K.s l = σ
  have := congrArg σ (tr _ (lv.tag_of σ _ (R.ran (σ.symm ∘ unit_conjugate v)) (fun p q d => ?_) (rho_commutes_with_fixed_element A (by rw [← map_mulVec_2, v1]) _).symm))
  · simpa only [map_mul, map_natCast, ← mapMatrix_trace, mapMatrix_fixes_lie_rep_solution_2] using! this
  have b := congrArg (fun x => ρ (σ.symm ∘ unit_conjugate x) p q) v2
  rw [show σ.symm ∘ unit_conjugate (-v) = -(σ.symm ∘ unit_conjugate v) from funext fun _ => by simp [unit_conjugate]] at b
  simp only [mat_vec_mul_commutes_real_embedding, ← ad_complex_lifts_real, star_commutes_with_ad_mul_vec, R.eigenvalue_equation_for_P_e, digit_weighted_with_piecewise_gamma, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul, map_neg,
    Matrix.neg_apply] at b
  have i : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ d (by
    push_cast; linear_combination ρ (σ.symm ∘ unit_conjugate v) p q * (ν σ q - ν σ p) ^ 2 * i - b))
end almost_complex_lattice_automorphic.matrix_factorization_inductive.S
