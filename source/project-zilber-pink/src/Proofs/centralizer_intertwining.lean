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

theorem lift_concat (R : algebraic_conditions D J E h ν 𝔪 ρ) {Y : fixed_weight_structure → algebraic_structure_data_centralizer_adjoin_approximation ι} (d : δ ≠ 0) (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → Y σ = Y τ)
    (b : ∀ σ, block_diag σ.symm (Y σ) ∈ 𝔪) (s : ∀ σ, (Y (conjugate_tau σ))ᵀ * (diagonal fun p => σ (δ * h p)) +
      (diagonal fun p => σ (δ * h p)) * Y σ = 0) : ∃ x, ∀ σ, filter_add_step ρ σ x = Y σ := by
  have cm := R.mem.2.1
  have := cm.1
  obtain ⟨F, _, hF⟩ := exists_real_form E
  obtain ⟨K⟩ := nonempty_finite_dim_rational_structure F
  choose x u v using fun σ => R.lift _ (b σ)
  refine ⟨∑ t, K.s t ∘ x (K.s t), fun σ => ?_⟩
  obtain ⟨t, a⟩ := K.block_to_move_alt σ
  have c : ∀ σ τ x, (∀ x ∈ E, σ x = τ x) → filter_add_step ρ σ x = filter_add_step ρ τ x := fun σ τ x k => by simp only [matrix_representation_expansion, map_eq_on_E (R.matrix_eq_entrywise _) k]
  have y : filter_add_step ρ (K.s t) (K.s t ∘ x (K.s t)) = Y (K.s t) := by rw [filter_add_step, star_right_inverse, u, mapMatrix_symm_left_inv]
  rw [show filter_add_step ρ σ _ = ∑ t, filter_add_step ρ σ (K.s t ∘ x (K.s t)) by
    simp only [matrix_representation_expansion, Finset.sum_apply, Finset.sum_smul]; exact Finset.sum_comm, Finset.sum_eq_single
    (f := fun t => filter_add_step ρ σ (K.s t ∘ x (K.s t))) t (fun t' _ n =>
      (congrArg (block_diag σ) ((v _ ((K.s t').trans σ.symm)).resolve_left fun k => n (normal_basis_data.relation_B_unique fun w m =>
        (σ.symm_apply_eq.1 (k w ((hF w).1 m).1 ((hF w).1 m).2)).trans (a w m)))).trans (map_zero _)) (by simp)]
  rcases transcendental_witness.iterate_R_ge_two (σ := K.s t) (ρ := σ) cm fun b u v => (a b ((hF b).2 ⟨u, v⟩)).symm with k | k
  · rw [c _ _ _ k, e _ _ k, y]
  · rw [c σ (conjugate_tau (K.s t)) _ k, e σ (conjugate_tau (K.s t)) k]
    have := add_right_cancel ((y ▸ anticommutation_relation_lie_rep_solution R δ (K.s t) (K.s t ∘ x (K.s t))).trans (s (K.s t)).symm)
    refine Matrix.ext fun p q => mul_right_cancel₀ ((K.s t).map_ne_zero_iff.2 (mul_ne_zero d (R.mem.2.2.2 p).2.2)) ?_
    simpa only [mul_diagonal, transpose_apply] using congrFun₂ this q p
section
variable (k : hensel_lift_structure J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {H : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {J' : vec_2 H.n ℝ} {h_move_result : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)}
  (R : algebraic_conditions H J' E h ν h_move_result (ρ ∘ₗ (map_ofReal_formula φ).mulVecLin))
include k
theorem f_subadditivity_property (x) : Q β (fun σ => filter_add_step (ρ ∘ₗ (map_ofReal_formula φ).mulVecLin) σ x) (complex_matrix_linear_combination ϱ (map_ofReal_formula φ *ᵥ x)) := (k.map_to_real_x _).congr fun σ => by
  rw [filter_add_step, filter_add_step, gal_commutes_with_matrix_mulVec]; rfl
theorem predicate_propagation_by_agreement (u : Q β X c) {P : fixed_weight_structure → algebraic_structure_data_centralizer_adjoin_approximation ι → Prop} (e : ∀ σ τ Y, (∀ x ∈ E, σ x = τ x) → P τ Y → P σ Y)
    (b : ∀ t, P (K.s t) (X (K.s t))) (σ) : P σ (X σ) := by
  obtain ⟨t, d⟩ := K.block_to_move_alt σ
  rw [k.f.fromBlocks_2 u, map_eq_on_E k.f.graded_alg_hom_iterated d, map_eq_on_E k.f.entropy_bound_m d, ← k.f.fromBlocks_2 u]
  exact e _ _ _ d (b t)
include R
theorem membership_implies_existence_of_Q (b : c ∈ commutes_with_all_tovs ϱ a φ) : ∃ X, Q β X c ∧ ∀ σ, main_structure_valuation_subgroup_factorization h_move_result (block_diag σ.symm (X σ)) :=
  (k.int_to_rat_coe b.1).imp fun _ q => ⟨q, fun σ => (bottom_iff_le_closure R).2 fun x => k.f.inj (q.mul (f_subadditivity_property k x)) ((f_subadditivity_property k x).mul q) (b.2 x) σ⟩
theorem Q_with_boundary_implies_membership (q : Q β X c) (b : ∀ t, main_structure_valuation_subgroup_factorization h_move_result (block_diag (K.s t).symm (X (K.s t)))) : c ∈ commutes_with_all_tovs ϱ a φ :=
  ⟨(k.scaled_matrix k.semiconj_map q).symm, fun x => k.f.ext' (q.mul (f_subadditivity_property k x)) ((f_subadditivity_property k x).mul q) fun t => (bottom_iff_le_closure R).1 (b t) x⟩
theorem top_divides_y0 {G : sq_matrix m ℂ} (q : Q β X G) (s : Gᵀ * map_ofReal_formula ψ * G = map_ofReal_formula ψ)
    (b : ∀ t, ∃ G', G' * block_diag (K.s t).symm (X (K.s t)) = 1 ∧ ∀ Y ∈ h_move_result, block_diag (K.s t).symm (X (K.s t)) * Y * G' ∈ h_move_result) (x) :
    ∃ x', G * complex_matrix_linear_combination ϱ (map_ofReal_formula φ *ᵥ x) = complex_matrix_linear_combination ϱ (map_ofReal_formula φ *ᵥ x') * G := by
  choose W bound_iterated k_leq_R_bound using b
  obtain ⟨G', X', q', e⟩ := k.f.exists_extending fun t => block_diag (K.s t) (W t)
  have i := k.f.ext' (q'.mul q) .one_2 fun t => by simpa only [map_mul, mapMatrix_symm_left_inv, map_one, e] using congrArg (block_diag (K.s t)) (bound_iterated t)
  have i' := mul_eq_one_comm.1 i
  have it := congrArg transpose i'
  have u := (q.mul (f_subadditivity_property k (φ := φ) x)).mul q'
  have w := k.ad_L_anticommutes_with (map_ofReal_formula φ *ᵥ x)
  rw [transpose_mul, transpose_one] at it
  have y : (G * complex_matrix_linear_combination ϱ (map_ofReal_formula φ *ᵥ x) * G')ᵀ * map_ofReal_formula ψ * 1 + 1ᵀ * map_ofReal_formula ψ * (G * complex_matrix_linear_combination ϱ (map_ofReal_formula φ *ᵥ x) * G') = neighborhood_structure β (fun _ => 0) K := by
    rw [transpose_mul, transpose_mul, transpose_one, show neighborhood_structure β (fun _ => 0) K = 0 by simp [neighborhood_structure]]
    generalize complex_matrix_linear_combination ϱ (map_ofReal_formula φ *ᵥ x) = r at w
    linear_combination (norm := noncomm_ring) G'ᵀ * w * G' + G'ᵀ * rᵀ * s * G' - G'ᵀ * rᵀ * Gᵀ * map_ofReal_formula ψ * i' + G'ᵀ * s * r * G' -
      it * map_ofReal_formula ψ * G * r * G'
  rw [k.embed_to_r_vector, descent_quadratic_form_mul .one_2 u, descent_quadratic_form_mul u .one_2, descent_quadratic_form_add] at y
  have cg : ∀ σ τ : fixed_weight_structure, (∀ x ∈ E, σ x = τ x) → _ = _ := fun σ τ d => (k.f.fromBlocks_2 u σ).trans ((by
    rw [map_eq_on_E k.f.graded_alg_hom_iterated d, map_eq_on_E k.f.entropy_bound_m d] : _ = _).trans (k.f.fromBlocks_2 u τ).symm)
  have := index_type_nonempty R
  refine (lift_concat R (δ := δ) (left_ne_zero_of_mul (k.zero_linear_map (.refl ℂ) (Classical.arbitrary ι))) cg (predicate_propagation_by_agreement k u
    (P := fun σ Y => block_diag σ.symm Y ∈ h_move_result) (fun σ τ Y d y => ?_) fun t => by
      simpa only [map_mul, e, filter_add_step, mapMatrix_symm_right_inv] using k_leq_R_bound t _ (R.ran _)) fun σ => ?_).imp fun x' v => by
    rw [k.f.ext (f_subadditivity_property k x') u v, mul_assoc _ G', i, mul_one]
  · obtain ⟨w, y, -⟩ := R.lift _ y
    rw [← mapMatrix_symm_left_inv τ Y, ← y, ← star_right_inverse τ w, ← filter_add_step, matrix_representation_expansion]
    simp only [← map_eq_on_E (R.matrix_eq_entrywise _) d, ← matrix_representation_expansion]
    rw [filter_add_step, mapMatrix_symm_right_inv]; exact R.ran _
  · obtain ⟨t, d⟩ := K.block_to_move_alt σ
    have := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) y
    rw [cg _ _ d, cg (conjugate_tau σ) (conjugate_tau (K.s t)) fun x m => congrArg star (d x m), funext fun p => d _ (k.lifted_point_value p)]
    simpa only [k.f.conjugate_embedding_identity, mul_one, transpose_one, one_mul] using this
variable {U : Finset ι} {e g : sq_matrix m ℂ} (q : Q β (fun _ => linear_map_lift U) e)
include q
theorem commutation_with_idempotent_element (u : ∀ σ C, main_structure_valuation_subgroup_factorization h_move_result C → linear_map_lift U * C * linear_map_lift U * digit_weighted_with_piecewise_gamma (ν σ) = digit_weighted_with_piecewise_gamma (ν σ) * (linear_map_lift U * C * linear_map_lift U)) (y : c ∈ commutes_with_all_tovs ϱ a φ) :
    e * c * e * complex_matrix_linear_combination ϱ (unit_conjugate J) = complex_matrix_linear_combination ϱ (unit_conjugate J) * (e * c * e) := by
  obtain ⟨w, zeta_first_n_coords⟩ := k.zeta_first_n_coords
  obtain ⟨X, v, y⟩ := membership_implies_existence_of_Q k R y
  replace v := (q.mul v).mul q
  have b := k.f.ext (v.mul k.q_form_on_scaled_imaginary_element) (k.q_form_on_scaled_imaginary_element.mul v) fun σ => by
    have := congrArg (block_diag σ) (u σ _ (y σ))
    simp only [map_mul, mapMatrix_symm_left_inv, mapMatrix_fixes_lie_rep_solution_2, mapMatrix_fixes_lie_rep_solution_3] at this
    generalize linear_map_lift U * X σ * linear_map_lift U = Y at this
    ext p p'
    replace this := congrFun₂ this p p'
    simp only [digit_weighted_with_piecewise_gamma, ← diagonal_smul, mul_diagonal, diagonal_mul, Pi.smul_apply, smul_eq_mul] at this ⊢
    push_cast; linear_combination -2 * I * this
  rw [eval2_hom_from_subring, two_smul, map_add, map_add, approx_sum_type_extend, mul_add, add_mul, k.scaled_matrix zeta_first_n_coords v, add_left_inj, mul_add, add_mul, ← two_smul ℂ,
    ← two_smul ℂ] at b
  exact smul_right_injective _ two_ne_zero b
theorem commutation_of_U_C_U_with_X (v : Q β X g) (s : ∀ c ∈ commutes_with_all_tovs ϱ a φ, e * c * e * g = g * (e * c * e)) (t C) (y : main_structure_valuation_subgroup_factorization h_move_result C) :
    linear_map_lift U * C * linear_map_lift U * block_diag (K.s t).symm (X (K.s t)) = block_diag (K.s t).symm (X (K.s t)) * (linear_map_lift U * C * linear_map_lift U) := by
  obtain ⟨c, X', v', b⟩ := k.f.exists_extending (Pi.single t (block_diag (K.s t) C))
  have := s c (Q_with_boundary_implies_membership k R v' fun t' => by
    rw [b]
    obtain rfl | d := eq_or_ne t' t
    · rwa [Pi.single_eq_same, mapMatrix_symm_right_inv]
    · rw [Pi.single_eq_of_ne d, map_zero]; exact fun _ _ => by rw [zero_mul, mul_zero])
  replace v' := (q.mul v').mul q
  simpa only [map_mul, b, Pi.single_eq_same, mapMatrix_symm_right_inv, mapMatrix_fixes_lie_rep_solution_2] using congrArg (block_diag (K.s t).symm)
    (k.f.inj (v'.mul v) (v.mul v') this (K.s t))
omit R in
theorem existence_of_Q_under_idempotent_condition (s2 : g * (1 - e) = 1 - e) (s : ∀ c ∈ commutes_with_all_tovs ϱ a φ, e * c * e * g = g * (e * c * e)) : ∃ X, Q β X g := by
  have e1 := k.f.ext (q.mul q) q fun _ => indicator_idempotent_lie_rep_solution U
  have g_inverse_lipschitz := k.scaled_matrix k.semiconj_map q
  have c1 := s 1 ⟨by rw [one_mul, mul_one], fun _ => by rw [one_mul, mul_one]⟩
  have c2 := s _ ⟨rfl, fun x => k.scaled_matrix k.semiconj_map (k.map_to_real_x _)⟩
  rw [mul_one, e1] at c1
  rw [mul_assoc e, g_inverse_lipschitz, ← mul_assoc e, e1] at c2
  exact k.int_to_rat_coe (by linear_combination (norm := noncomm_ring) s2 * map_ofReal_formula a - map_ofReal_formula a * s2 - c2 + map_ofReal_formula a * c1 - g_inverse_lipschitz * g + g_inverse_lipschitz)
omit R q in
theorem determinant_one_under_adjoin_condition (v : Q β X g) (s : ∀ p ∈ Algebra.adjoin ℂ {map_ofReal_formula a}, p * p = p → (1 - p + p * g).det = 1) (t) :
    (block_diag (K.s t).symm (X (K.s t))).det = 1 := by
  obtain ⟨p, b⟩ := k.f.poly_eval_comp k.pr k.semiconj_map (k.f.mk' (c := γ.map (K.s t) * β.map (K.s t)) fun t' => ⟨if t' = t then 1 else 0, by
    rw [← Matrix.mul_assoc, k.f.f_preserves_bound]; split_ifs with d <;> simp [d]⟩) fun t' => ⟨if t' = t then 1 else 0, by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (β.map _), k.f.f_preserves_bound, k.f.f_preserves_bound]; split_ifs <;> simp_all⟩
  have := s _ (by rw [b]; exact Polynomial.aeval_mem_adjoin_singleton ℂ _) (show γ.map (K.s t) * β.map (K.s t) * _ = _ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), k.f.one_2, Matrix.one_mul])
  rw [k.f.det v] at this
  exact ((K.s t).symm.toRingHom.map_det (X (K.s t))).symm.trans (by rw [this, map_one])
omit q in
theorem transpose_psi_relation_under_Gamma {G : sq_matrix m ℂ} {Γ : algebraic_structure_data_centralizer_adjoin_approximation ι → algebraic_structure_data_centralizer_adjoin_approximation ι} (v : Q β X g) (eval_all_zero : Q β (fun σ => Γ (X σ)) G) (s : gᵀ * map_ofReal_formula ψ * g = map_ofReal_formula ψ)
    (o : ∀ (σ : fixed_weight_structure) Y, Γ (block_diag σ Y) = block_diag σ (Γ Y)) (y : ∀ t g', g'ᵀ * diagonal h * block_diag (K.s t).symm (X (K.s t)) = diagonal h →
      (Γ g')ᵀ * diagonal h * block_diag (K.s t).symm (Γ (X (K.s t))) = diagonal h) : Gᵀ * map_ofReal_formula ψ * G = map_ofReal_formula ψ := by
  rw [k.embed_to_r_vector, descent_quadratic_form_mul v v] at s
  rw [k.embed_to_r_vector, descent_quadratic_form_mul eval_all_zero eval_all_zero]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun Y : algebraic_structure_data_centralizer_adjoin_approximation ι => (β.map (K.s t))ᴴ * Y * β.map (K.s t)) ?_
  have b := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) s
  have d : (diagonal fun p => K.s t (δ * h p)) = K.s t δ • block_diag (K.s t) (diagonal h) := by
    rw [mapMatrix_diagonal, ← diagonal_smul]; exact congrArg _ (funext fun p => map_mul _ _ _)
  have := index_type_nonempty R
  have tr : ∀ (σ : fixed_weight_structure) (Y : algebraic_structure_data_centralizer_adjoin_approximation ι), block_diag σ Yᵀ = (block_diag σ Y)ᵀ := fun _ _ => rfl
  simp only [k.f.conjugate_embedding_identity, d, mul_smul_comm, smul_mul_assoc] at b ⊢
  have := congrArg (block_diag (K.s t)) (y t (block_diag (K.s t).symm (X (conjugate_tau (K.s t)))) (by
    simpa only [map_mul, mapMatrix_symm_right_inv, tr] using congrArg (block_diag (K.s t).symm) (smul_right_injective _ (left_ne_zero_of_mul
      ((map_mul _ _ _).symm.trans_ne (k.zero_linear_map (K.s t) (Classical.arbitrary ι)))) b)))
  simp only [o, map_mul, tr, mapMatrix_symm_left_inv] at this
  rw [this]
end
theorem map_aeval_composition (σ : fixed_weight_structure) (Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ)) (Y : algebraic_structure_data_centralizer_adjoin_approximation ι) :
    Ψ.map (MvPolynomial.aeval fun i => Y.map σ i.1 i.2) = (Ψ.map (MvPolynomial.aeval fun i => Y i.1 i.2)).map σ := by
  ext p q
  simpa only [Matrix.map_apply, RingHom.coe_coe] using (aeval_eigenvalue_map (σ : ℂ →+* ℂ) (fun i => Y i.1 i.2) (Ψ p q)).symm
theorem teichm_ller_lift : jet_uniqueness_up_to_twist := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M H H' φ φ' J' h_approx_field h_move_result twist_data U U' e R' R u r => by
  obtain ⟨K, γ, α, δ, k⟩ := main_structure_holds M
  obtain ⟨e', (r' : point_satisfies_conditions β _ e')⟩ := k.f.exists_rational_commutant (indicator_in_subalgebra U')
  have q := quadratic_form_indicator r'
  obtain ⟨e1, e2, -⟩ := k.idempotent_commutation_properties r'
  obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := u.sub
  obtain ⟨h_val_order, g_at_base⟩ := u.ext
  obtain ⟨Ψ, hΨ⟩ := k.f.exists_rational_matrix_polynomial_lift h_val_order
  extract_lets Γ at g_at_base
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : fixed_weight_structure) Y, Γ (block_diag σ Y) = block_diag σ (Γ Y) := fun σ Y => by simp only [Γ, ← map_eq_mapMatrix, map_aeval_composition]
  clear_value Γ
  refine ⟨e', mapMatrix_injective ((mapMatrix_mul _ _).trans (k.f.ext (q.mul (quadratic_form_indicator r)) q fun _ => ?_)), fun b y => ?_, ⟨e1, e2, Q_with_boundary_implies_membership k R q fun t => by
    rwa [mapMatrix_fixes_lie_rep_solution_2], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => commutation_with_idempotent_element k R q u.iso, Ψ, fun g G hG s1 s2 cancellation_mod_three existence_bound_nat_param iterated_ack_right_bound => ?_⟩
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
