import Proofs.symplectic_block_embedding
import Proofs.symplectic_aeval_spectrum
import Proofs.kronecker_submatrix_hom
import Proofs.matrix_ring_homomorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series hiding map_ofReal_formula over_morphism_component_properties cast_vec_int_to_rat
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar)
open W.matrix_determinant_and_nullspace integer_matrix_properties
open Polynomial (aeval)
variable {g G r : ℕ} {τ τ' : triplet_structure g} (ε : Fin G ≃ Fin g × Fin r)

theorem operator_product_decomposition (hτ : τ ∈ symm_implies g) (y : fin_g_coproduct G → ℂ) : base_scale_factor (evaluate_group_homomorphism_at_point ε ℂ τ) y = ∏ k, base_scale_factor τ (definable_x (exp_decay_factor ε) y k) := by
  let e : (Fin G → ℤ) ≃ (Fin r → Fin g → ℤ) := ⟨definable_x ε, fun n i => n (ε i).2 (ε i).1, fun n => by ext; simp [definable_x],
    fun n => by ext; simp [definable_x]⟩
  simp only [base_scale_factor]
  rw [← (product_of_summable_series _ fun k => term_series_abs_summable hτ (definable_x (exp_decay_factor ε) y k)).2, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [term, ← ex_sum_to_prod, dot_product_decomposition_integer_matrix_properties ε, slice_commutes_with_matrix_vec_mul, Finset.sum_add_distrib, Finset.sum_div]
  rfl
theorem tau_product_decomposition (hτ : τ ∈ symm_implies g) (M : ℕ) (c : separating_model_data G M) : rational_theta_series M (evaluate_group_homomorphism_at_point ε ℂ τ) c = ∏ k, rational_theta_series M τ (definable_x (exp_decay_factor ε) c k) := by
  simp only [rational_theta_series, eval_monomial_eq_theta, operator_product_decomposition ε hτ]
  rfl
theorem equiv_diagonal_matrix {ι κ μ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [CommRing R]
    (e : μ ≃ ι × κ) (A : Matrix ι ι R) : evaluate_group_homomorphism_at_point e R A = reindex_family_via_equiv_structure_transfer_via_reindexing e R (diagonal fun _ => A) := by
  ext i j
  rw [alg_hom_kronecker_submatrix_entry, block_matrix_ring_equiv_apply, diagonal_apply]
  split_ifs <;> rfl
theorem det_power (A : triplet_structure g) : (evaluate_group_homomorphism_at_point ε ℂ A).det = A.det ^ r := by
  rw [det_D_as_real_eq_real_det, det_submatrix_equiv_self, det_kronecker]
  simp

def linear_map_lift (τ : triplet_structure g) : matrix_over g ℂ := fromBlocks 0 τ 0 1
theorem block_embedding_intertwining {X : matrix_over g ℂ} {W : triplet_structure g} (h : X * extract_row_from_torus τ = extract_row_from_torus τ' * W) : X * linear_map_lift τ = linear_map_lift τ' * fromBlocks 0 0 0 W := by
  rw [linear_map_lift, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← extract_row_from_torus, h, extract_row_from_torus, fromRows_mul, fromRows_zero, Matrix.mul_zero,
    ← fromRows_zero, fromCols_fromRows_eq_fromBlocks, linear_map_lift, fromBlocks_multiply]
  simp
theorem block_embedding_converse {X Y : matrix_over g ℂ} (h : X * linear_map_lift τ = linear_map_lift τ' * Y) : X * extract_row_from_torus τ = extract_row_from_torus τ' * Y.toBlocks₂₂ := by
  rw [linear_map_lift, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← extract_row_from_torus, ← fromBlocks_toBlocks Y, linear_map_lift, fromBlocks_multiply,
    ← fromCols_fromRows_eq_fromBlocks, fromCols_ext_iff] at h
  rw [h.2, extract_row_from_torus, fromRows_mul]
  simp
theorem commutes_block_embedding (τ : triplet_structure g) : evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℂ (linear_map_lift τ) = linear_map_lift (evaluate_group_homomorphism_at_point ε ℂ τ) := by rw [linear_map_lift, fromBlocks_commutes_with_map, map_zero, map_one, linear_map_lift]
theorem preserves_intertwining {X : matrix_over g ℂ} {W : triplet_structure g} (h : X * extract_row_from_torus τ = extract_row_from_torus τ' * W) :
    evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℂ X * extract_row_from_torus (evaluate_group_homomorphism_at_point ε ℂ τ) = extract_row_from_torus (evaluate_group_homomorphism_at_point ε ℂ τ') * evaluate_group_homomorphism_at_point ε ℂ W := by
  have := congrArg (evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℂ) (block_embedding_intertwining h)
  rw [map_mul, map_mul, commutes_block_embedding, commutes_block_embedding, fromBlocks_commutes_with_map] at this
  exact block_embedding_converse this
theorem left_cancellation_symplectic_block_embedding {W W' : triplet_structure g} (h : extract_row_from_torus τ * W = extract_row_from_torus τ * W') : W = W' := by
  simpa [extract_row_from_torus, fromRows_mul] using congrArg toRows₂ h
theorem rational_conjugation_uniqueness {α : matrix_over g ℚ} {Δ : triplet_structure g} (h : map_ofReal_formula α * extract_row_from_torus τ = extract_row_from_torus τ' * Δ) (h0 : Δ.det ≠ 0) :
    mobius_transform_matrix_quadratic_form_bounds α τ = τ' ∧ (map_ofReal_formula α).toBlocks₂₁ * τ + (map_ofReal_formula α).toBlocks₂₂ = Δ := by
  rw [← fromBlocks_toBlocks (map_ofReal_formula α), extract_row_from_torus, extract_row_from_torus, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul] at h
  refine ⟨?_, h.2⟩
  change ((map_ofReal_formula α).toBlocks₁₁ * τ + (map_ofReal_formula α).toBlocks₁₂) * ((map_ofReal_formula α).toBlocks₂₁ * τ + (map_ofReal_formula α).toBlocks₂₂)⁻¹ = _
  rw [h.1, h.2, mul_nonsing_inv_cancel_right _ _ h0.isUnit]
theorem symplectic_transpose_intertwining (h : τ.IsSymm) (h' : τ'.IsSymm) {X : matrix_over g ℂ} {Λ : triplet_structure g} (e : tau_matrix τ' * X = Λ * tau_matrix τ) :
    -(J (Fin g) ℂ * Xᵀ * J (Fin g) ℂ) * extract_row_from_torus τ' = extract_row_from_torus τ * Λᵀ ∧ ∃ W : triplet_structure g, X * extract_row_from_torus τ = extract_row_from_torus τ' * W := by
  have k : ∀ σ : triplet_structure g, σ.IsSymm → J (Fin g) ℂ * (tau_matrix σ)ᵀ = extract_row_from_torus σ := fun σ h => by
    rw [tau_matrix, transpose_fromCols, J, fromBlocks_mul_fromRows, extract_row_from_torus, transpose_neg, h.eq]
    simp
  refine ⟨?_, (X * extract_row_from_torus τ).toRows₂, ?_⟩
  · rw [← k _ h', ← Matrix.mul_assoc, neg_mul, mul_assoc, J_squared, mul_neg, neg_neg, mul_one, Matrix.mul_assoc,
      ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc, k _ h]
  · have : tau_matrix τ' * (X * extract_row_from_torus τ) = 0 := by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, tau_matrix, extract_row_from_torus, fromCols_mul_fromRows]
      simp
    generalize X * extract_row_from_torus τ = Y at this ⊢
    rw [← fromRows_toRows Y, tau_matrix, fromCols_mul_fromRows, Matrix.one_mul, neg_mul, add_neg_eq_zero] at this
    refine Eq.trans ?_ (fromRows_mul _ _ _).symm
    rw [Matrix.one_mul, ← this, fromRows_toRows]

theorem index_type_constructor (F F' : matrix_over g ℤ) (hF : F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ)) (d0 : F'.det ≠ 0) {Λ W : triplet_structure g}
    (h1 : torus_fourier_theta_series.map_ofReal_formula F' * extract_row_from_torus τ' = extract_row_from_torus τ * Λ) (h2 : torus_fourier_theta_series.map_ofReal_formula F * extract_row_from_torus τ = extract_row_from_torus τ' * W) (h3 : (Λ * W).det ≠ 0)
    (T : sq_matrix r (Polynomial ℤ)) {q : ℕ} (hq : 0 < q) (t1 : Tᵀ = T) (t2 : (T * T).map (aeval (F' * F)) = diagonal fun _ => q ^ 2 • (F' * F)) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, (∀ i j, (α i j).den ∣ q * F'.det.natAbs) ∧ mobius_transform_matrix_quadratic_form_bounds α (evaluate_group_homomorphism_at_point ε ℂ τ) = evaluate_group_homomorphism_at_point ε ℂ τ' ∧
      (Λ.det ^ r * ((map_ofReal_formula α).toBlocks₂₁ * evaluate_group_homomorphism_at_point ε ℂ τ + (map_ofReal_formula α).toBlocks₂₂).det) ^ 2 = (Λ * W).det ^ r := by
  have bound_iterated : torus_fourier_theta_series.map_ofReal_formula (F' * F) * extract_row_from_torus τ = extract_row_from_torus τ * (Λ * W) := by
    rw [map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have f1 : F * J (Fin g) ℤ = J (Fin g) ℤ * F'ᵀ := by
    simp only [hF, transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, ← mul_assoc,
      J_squared, one_mul]
  have k_leq_R_bound : F' * F * J (Fin g) ℤ = J (Fin g) ℤ * (F' * F)ᵀ := by
    rw [transpose_mul, mul_assoc, f1, ← mul_assoc, ← mul_assoc, hF, neg_mul, mul_assoc _ (J _ _), J_squared, mul_neg, neg_neg,
      mul_one]
  obtain ⟨U, hU⟩ : ∃ U, U = reindex_family_via_equiv_structure_transfer_via_reindexing (exp_decay_factor ε) ℤ (T.map (aeval (F' * F))) := ⟨_, rfl⟩
  have u1 : U * U = (q : ℤ) ^ 2 • evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℤ (F' * F) := by
    rw [hU, ← map_mul, ← Matrix.map_mul, t2, ← equiv_diagonal_matrix, ← map_smul, ← Nat.cast_pow, natCast_zsmul]
  have double_submodule_via_product : J (Fin G) ℤ * Uᵀ = U * J (Fin G) ℤ := by
    have : Uᵀ = reindex_family_via_equiv_structure_transfer_via_reindexing (exp_decay_factor ε) ℤ (T.map (aeval (F' * F)ᵀ)) := by
      ext i j
      rw [hU, transpose_apply, block_matrix_ring_equiv_apply, block_matrix_ring_equiv_apply, map_apply, map_apply, ← aeval_matrix_transpose, transpose_apply, ← transpose_apply T, t1]
    rw [this, hU, ← J_matrix_commutes_with_map ε, equiv_diagonal_matrix, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, aeval_intertwining k_leq_R_bound]
  obtain ⟨Y, triple_product_of_t_minus_one_is_zero⟩ : ∃ Y : triplet_structure G, torus_fourier_theta_series.map_ofReal_formula U * extract_row_from_torus (evaluate_group_homomorphism_at_point ε ℂ τ) = extract_row_from_torus (evaluate_group_homomorphism_at_point ε ℂ τ) * Y := by
    refine ⟨_, block_embedding_converse (Y := reindex_family_via_equiv_structure_transfer_via_reindexing (exp_decay_factor ε) ℂ (T.map (aeval (fromBlocks 0 0 0 (Λ * W))))) ?_⟩
    have : torus_fourier_theta_series.map_ofReal_formula U = reindex_family_via_equiv_structure_transfer_via_reindexing (exp_decay_factor ε) ℂ (T.map (aeval (torus_fourier_theta_series.map_ofReal_formula (F' * F)))) := by
      ext i j
      rw [hU, torus_fourier_theta_series.int_matrix_to_complex_entry, block_matrix_ring_equiv_apply, block_matrix_ring_equiv_apply, map_apply, map_apply, ← torus_fourier_theta_series.int_matrix_to_complex_entry, aeval_ring_hom_commutes_symplectic_block_embedding]
    rw [this, ← commutes_block_embedding, equiv_diagonal_matrix, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, aeval_intertwining (block_embedding_intertwining bound_iterated)]
  have u4 : Y * Y = (q : ℂ) ^ 2 • evaluate_group_homomorphism_at_point ε ℂ (Λ * W) := left_cancellation_symplectic_block_embedding (τ := evaluate_group_homomorphism_at_point ε ℂ τ) (by
    rw [← Matrix.mul_assoc, ← triple_product_of_t_minus_one_is_zero, Matrix.mul_assoc, ← triple_product_of_t_minus_one_is_zero, ← Matrix.mul_assoc, ← map_mul, u1, torus_fourier_theta_series.numerator_map_smul, alg_hom_kronecker_submatrix_int_to_complex, Matrix.smul_mul,
      preserves_intertwining ε bound_iterated, Matrix.mul_smul]
    norm_cast)
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have d1 : (F'.det : ℂ) ≠ 0 := by exact_mod_cast d0
  have p_adic_prime_nonzero : (evaluate_group_homomorphism_at_point ε ℂ Λ).det ≠ 0 := by rw [det_power]; exact pow_ne_zero _ (left_ne_zero_of_mul (det_mul Λ W ▸ h3))
  have e1 : (Λ.det ^ r * ((q : ℂ)⁻¹ • ((evaluate_group_homomorphism_at_point ε ℂ Λ)⁻¹ * Y)).det) ^ 2 = (Λ * W).det ^ r := by
    rw [← det_power ε, ← det_mul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ p_adic_prime_nonzero.isUnit, sq, ← det_mul, smul_mul_smul_comm, u4,
      smul_smul, ← det_power ε]
    congr 1
    convert one_smul ℂ _
    field_simp
  obtain ⟨a1, a2⟩ := rational_conjugation_uniqueness (α := ((q * F'.det : ℤ) : ℚ)⁻¹ • omega_is_good (evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℤ F'.adjugate * U)) (τ := evaluate_group_homomorphism_at_point ε ℂ τ)
    (τ' := evaluate_group_homomorphism_at_point ε ℂ τ') (Δ := (q : ℂ)⁻¹ • ((evaluate_group_homomorphism_at_point ε ℂ Λ)⁻¹ * Y)) (by
      rw [numerator_map_smul, integral_map_commutes_with_reduction, map_mul, Matrix.smul_mul, Matrix.mul_assoc, triple_product_of_t_minus_one_is_zero, ← mul_nonsing_inv_cancel_left _ Y p_adic_prime_nonzero.isUnit,
        ← Matrix.mul_assoc (extract_row_from_torus _), ← preserves_intertwining ε h1, ← alg_hom_kronecker_submatrix_int_to_complex, ← Matrix.mul_assoc, ← Matrix.mul_assoc (torus_fourier_theta_series.map_ofReal_formula _), ← map_mul, ← map_mul,
        adjugate_mul, map_smul, map_one, torus_fourier_theta_series.numerator_map_smul, map_one, nonsing_inv_mul_cancel_left _ _ p_adic_prime_nonzero.isUnit, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
      congr 1
      generalize F'.det = d at d1
      push_cast
      field_simp) (fun h0 => pow_ne_zero r h3 (by rw [← e1, h0]; simp))
  refine ⟨_, SymplecticGroup.mem_iff.2 ?_, fun i j => ?_, a1, a2 ▸ e1⟩
  · have : evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℤ F'.adjugate * U * J (Fin G) ℤ * (evaluate_group_homomorphism_at_point (exp_decay_factor ε) ℤ F'.adjugate * U)ᵀ = (q * F'.det : ℤ) ^ 2 • J (Fin G) ℤ := by
      rw [transpose_mul, ← mul_assoc, mul_assoc _ _ Uᵀ, double_submodule_via_product, ← mul_assoc, mul_assoc _ U U, u1, ← J_matrix_commutes_with_map ε, alg_hom_kronecker_submatrix_transpose, ← map_smul, ← map_mul,
        ← map_mul, ← map_mul, ← map_smul, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, f1, mul_assoc, ← transpose_mul, adjugate_mul, transpose_smul,
        transpose_one, mul_smul_comm, mul_one, smul_smul, smul_smul]
      congr 2
      ring
    have n0 : ((q * F'.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (Int.natCast_ne_zero.2 hq.ne') d0
    rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← intEmbed_symplectic_form, ← intEmbed_transpose, ← int_to_rat_mul, ← int_to_rat_mul, this, int_to_rat_smul,
      smul_smul, smul_smul, Int.cast_pow]
    convert one_smul ℚ _
    field_simp
  · rw [Matrix.smul_apply, omega_is_good, map_apply, smul_eq_mul, ← div_eq_inv_mul, Rat.intCast_div_eq_divInt]
    simpa [Int.natAbs_mul] using Int.natCast_dvd.1 (Rat.den_dvd _ (q * F'.det))

theorem lift_map_ring_equiv_compat : predicate_b_implies_predicate_c := fun coefficient_true_branch cf g => by
  obtain ⟨c₀, r, height_zero_real, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, coefficient_true_branch⟩ := coefficient_true_branch (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, coefficient_true_branch⟩ := coefficient_true_branch M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3), fun τ hτ τ' hτ' φ N B Λ hB ⟨phi_is_nonzero, ⟨q₀, q0, h_adjoint_rel, hq⟩, first_coord_increases, homogeneous_dynamical_system⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : omega_is_good F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := symplectic_transpose_intertwining hτ.1 hτ'.1 (X := torus_fourier_theta_series.map_ofReal_formula F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← integral_map_commutes_with_reduction, hF, numerator_map_smul, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : torus_fourier_theta_series.map_ofReal_formula F' * extract_row_from_torus τ' = extract_row_from_torus τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ
    obtain ⟨-, delta_x_expansion_sum, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ' hτ'
    have c1 : torus_fourier_theta_series.over_morphism_component_properties F * cast_to_complex τ = cast_to_complex τ' * torus_fourier_theta_series.over_morphism_component_properties F := by rw [← toR_map_int_cast, hF, toR_map_smul, smul_mul_assoc, mul_smul_comm, homogeneous_dynamical_system]
    have c2 : neg_j_times_tau τ * torus_fourier_theta_series.over_morphism_component_properties (F' * F) = (torus_fourier_theta_series.over_morphism_component_properties F)ᴴ * neg_j_times_tau τ' * torus_fourier_theta_series.over_morphism_component_properties F := by
      rw [neg_j_times_tau, neg_j_times_tau, ← eq_neg_of_add_eq_zero_left i_two_ge_one, ← eq_neg_of_add_eq_zero_left delta_x_expansion_sum, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, scalar_extension_of_symplectic_form, int_to_real_matrix_transpose]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have f_i_nonzero : (torus_fourier_theta_series.over_morphism_component_properties F).det ≠ 0 := by
      rw [← toR_map_int_cast, hF, toR_map_smul, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [phi_is_nonzero, q0.ne']
    obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := spec inv_gamma_mul_eq_one (c2 ▸ delta_eq_difference.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 f_i_nonzero.isUnit))) x (by convert hx using 2; exact ofReal_conj_compatibility _)
    refine ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma.trans ?_⟩
    have : (omega_is_good (F' * F)).trace = q₀ ^ 2 * transformed_trace_formula φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, int_to_rat_smul, int_to_rat_mul, int_to_rat_mul, int_to_rat_mul, intEmbed_transpose, intEmbed_symplectic_form, hF, transformed_trace_formula]
      simp
      ring
    rw [← toR_map_int_cast, gaussian_sum_period_domain.T.toR_preserves_trace, this]
    have : (q₀ : ℚ) ^ 2 * transformed_trace_formula φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left first_coord_increases (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have snoc_extend : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := sp x hx
    exact ⟨fun h => by simp [h] at matrix_left_inverse, by rwa [← abs_re_eq_norm.2 matrix_right_inverse, abs_of_pos matrix_left_inverse]⟩
  obtain ⟨d1, -, d2⟩ := det_nonzero_integral_bounded_by_spectrum _ _ snoc_extend subset_rfl
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ := det_nonzero_integral_bounded_by_spectrum _ (((q₀ : ℂ) • Λ)ᵀ * W) snoc_extend fun x hx => by
    obtain ⟨v, v0, boolean_component_weight⟩ := span_covers_top.1 hx
    refine span_covers_top.2 ⟨extract_row_from_torus τ *ᵥ v, fun h => v0 (funext fun i => by simpa [extract_row_from_torus] using congrFun h (.inr i)), ?_⟩
    change torus_fourier_theta_series.map_ofReal_formula (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, boolean_component_weight, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := index_type_constructor ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ symm_implies g, ∀ i : separating_model_data g M, rational_theta_series M (evaluate_group_homomorphism_at_point ε ℂ σ) (fun j => i (exp_decay_factor ε j).1) = rational_theta_series M σ i ^ r := fun σ h i => by
    rw [tau_product_decomposition ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [definable_x])
  obtain ⟨-, t, t0, ht⟩ := (coefficient_true_branch _ (tau_membership_and_trace_preservation ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [tau_product_decomposition ε hτ, Finset.prod_mul_distrib] using
        height_prod_le Finset.univ _ (fun _ => B) fun k _ => hs (definable_x (exp_decay_factor ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((map_ofReal_formula α).toBlocks₂₁ * evaluate_group_homomorphism_at_point ε ℂ τ + (map_ofReal_formula α).toBlocks₂₂).det = Δ at a_le_t_minus_invR_times_J_with_Q ht
  rw [det_transpose, det_smul, Fintype.card_fin] at a_le_t_minus_invR_times_J_with_Q
  have triangular_action_conditions : (0 : ℝ) ≤ N := N.cast_nonneg
  have c0_prime_bound : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans c0_prime_bound
  have h_zero_set_cover : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have extract_witness_from_existential_bounded_field_degree_framework : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have integer_matrix_one : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have total_scale := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have power_p_minus_one_in_closure : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (poly_eval_comp _ _ c0_prime_bound)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) total_scale) (r.cast_nonneg (α := ℝ))]
    have four_vector_interleave := (pow_le_pow_left₀ (by positivity) power_p_minus_one_in_closure c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have convexity_bound := h_zero_set_cover.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (poly_eval_comp _ _ c0_prime_bound)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) four_vector_interleave
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) height_zero_real
  have delta_ne_zero : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← a_le_t_minus_invR_times_J_with_Q, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => bounded_root height_zero_real (by positivity) (mono ?_ extract_witness_from_existential_bounded_field_degree_framework)⟩
  · rw [h, zero_pow height_zero_real.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, delta_ne_zero, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ)) (height_bound_for_power q₀ (g * r)) ?_) (ht (.inr fun j => i (exp_decay_factor ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h_adjoint_rel.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)
  · convert mul (bounded_root (B := (g * r : ℕ) * (N ^ 3 : ℕ)) two_pos (by positivity)
      (a_le_t_minus_invR_times_J_with_Q.symm ▸ mono (pow ⟨e2, fun σ => (g_inverse_lipschitz σ).trans (nat_pow_le_exp _ _)⟩ r) ?_))
      (ht (.inl fun j => i (exp_decay_factor ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · rw [Fintype.card_fin, Nat.cast_mul, mul_left_comm, mul_assoc]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
