import Proofs.galois_action_degeneracy
import Proofs.adjoint_weight_decomp

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S
open matrix_quadratic_form_bounds (matrix_over anti_commutes_with_J symm_implies cast_to_complex inverse_sq_list triplet_structure)
open theta_series_lie_algebra (submodule_of_sub make_tuple seminorm_axioms is_product_function neighborhood_structure)
variable {n g r : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {D : theta_structure_torus_fourier_theta_series n} {ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ} {τ : triplet_structure g} {x y : vec_2 n ℝ} {a : matrix_over g ℝ}

theorem posdef_trace_positive {ι κ : Type} [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} (h : Q.PosDef) {V : Matrix ι κ ℝ} (z : V ≠ 0) :
    0 < (Vᵀ * Q * V).trace := by
  obtain ⟨j, c⟩ : ∃ j, V.col j ≠ 0 := by_contra fun c => z (Matrix.ext fun i j => congrFun (not_not.1 fun q => c ⟨j, q⟩) i)
  rw [Matrix.mul_assoc]
  exact Finset.sum_pos' (fun j _ => h.posSemidef.dotProduct_mulVec_nonneg (V.col j)) ⟨j, Finset.mem_univ j, h.dotProduct_mulVec_pos c⟩
theorem central_element_is_zero (h : anti_commutes_with_J a) (c : ∀ b, anti_commutes_with_J b → a * b = b * a) : a = 0 := eigenvector_separation fun u => by
  have j := J_squared (Fin g) ℝ
  have e := c (vecMulVec u u * J (Fin g) ℝ) (by simp [anti_commutes_with_J, J_transpose, mul_assoc])
  have e' : a * vecMulVec u u + vecMulVec u u * aᵀ = 0 := by
    rw [anti_commutes_with_J] at h
    linear_combination (norm := noncomm_ring) (a * vecMulVec u u + vecMulVec u u * aᵀ) * j - e * J (Fin g) ℝ - vecMulVec u u * h * J (Fin g) ℝ
  have := congrArg (fun A => u ⬝ᵥ A *ᵥ a *ᵥ u) e'
  simp only [add_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    zero_mulVec, dotProduct_zero, dotProduct_mulVec u aᵀ, vecMul_transpose] at this
  have p : ∀ w : matrix_quadratic_form_bounds.fin_g_coproduct g → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain q | q := mul_eq_zero.1 (show (a *ᵥ u) ⬝ᵥ (a *ᵥ u) * (u ⬝ᵥ u) = 0 by
    nlinarith [mul_nonneg (p (a *ᵥ u)) (p u), mul_self_nonneg (u ⬝ᵥ a *ᵥ u)]) <;> simp [dotProduct_self_eq_zero.1 q]
theorem block_decomp_corner_entry (c : ℝ) (a : matrix_over g ℝ) : submodule_of_sub c a (0 : is_product_function g r ℝ) 0 =
    reindex (theta_series_lie_algebra.g_inverse_lipschitz g r) (theta_series_lie_algebra.g_inverse_lipschitz g r) (fromBlocks a 0 0 (fromBlocks (-c • 1) 0 0 (c • 1))) := by simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2]
theorem transpose_antisymmetry {q a' : matrix_over g ℝ} (e : aᵀ * q = -(q * a')) (c : ℝ) :
    (submodule_of_sub c a (0 : is_product_function g r ℝ) 0)ᵀ * reindex (theta_series_lie_algebra.g_inverse_lipschitz g r) (theta_series_lie_algebra.g_inverse_lipschitz g r) (fromBlocks q 0 0 1) =
      -(reindex (theta_series_lie_algebra.g_inverse_lipschitz g r) (theta_series_lie_algebra.g_inverse_lipschitz g r) (fromBlocks q 0 0 1) * submodule_of_sub (-c) a' 0 0) := by
  simp only [block_decomp_corner_entry, transpose_submatrix, reindex_apply, submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective j <;> simp [e]
def tau_membership_condition (ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ) (τ : triplet_structure g) (y : vec_2 n ℝ) : Prop := τ ∈ symm_implies g ∧ rank_in_subset ρ ℝ y = submodule_of_sub 0 ((2 : ℝ)⁻¹ • cast_to_complex τ) 0 0
namespace rho_structure
variable (P : rho_structure 𝔲 D ρ)
include P
theorem four_point_cayley_matrix {Q : matrix_over (g + r) ℝ} (h : Q.PosDef) : ∃ H : sq_matrix n ℝ, H.PosDef ∧
    ∀ x x', (rank_in_subset ρ ℝ x)ᵀ * Q = -(Q * rank_in_subset ρ ℝ x') → (ad D.L ℝ x)ᵀ * H = -(H * ad D.L ℝ x') := by
  obtain ⟨H, e⟩ : ∃ H : sq_matrix n ℝ, ∀ u v, u ⬝ᵥ H *ᵥ v = ((rank_in_subset ρ ℝ u)ᵀ * Q * rank_in_subset ρ ℝ v * Q⁻¹).trace :=
    ⟨of fun i j => ((map_int_poly_to_rat ℝ (ρ (Pi.single i 1)))ᵀ * Q * map_int_poly_to_rat ℝ (ρ (Pi.single j 1)) * Q⁻¹).trace, fun u v => by
      simp only [as_sum_smul, transpose_sum, transpose_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, dotProduct, mulVec, of_apply,
        smul_eq_mul, mul_comm (v _)]⟩
  have s : Qᵀ = Q := h.1
  have s' : Q⁻¹ᵀ = Q⁻¹ := h.inv.1
  have i := mul_nonsing_inv Q h.det_pos.ne'.isUnit
  have i' := mul_eq_one_comm.1 i
  refine ⟨H, PosDef.of_dotProduct_mulVec_pos ((conjTranspose_eq_transpose_of_trivial _).trans (matrix_bilinear_form_injective fun u v => ?_)) fun u z => ?_,
    fun x x' q => matrix_bilinear_form_injective fun u v => ?_⟩
  · rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, e, e, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, s, s']
    rw [trace_mul_comm, mul_assoc _ Q]
  · let f := reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := g + r) (n := g + r))
    have := LT.A.trace_nonneg_from_posdef (Q := f Q) (A := f (rank_in_subset ρ ℝ u)) (B := f (-(Q⁻¹ * (rank_in_subset ρ ℝ u)ᵀ * Q))) (h.submatrix finSumFinEquiv.symm.injective)
      (by rw [show (f (rank_in_subset ρ ℝ u))ᵀ = f (rank_in_subset ρ ℝ u)ᵀ from rfl, ← map_mul, ← map_mul, ← map_neg, mul_neg, neg_neg, ← mul_assoc, ← mul_assoc, i,
        one_mul]) fun c => z (P.rho_map_injective ((f.map_eq_zero_iff.1 c).trans (map_zero _).symm))
    rw [← map_mul, show ∀ A, (f A).trace = A.trace from fun A => Equiv.sum_comp finSumFinEquiv.symm fun i => A i i, mul_neg, trace_neg,
      neg_neg_iff_pos, mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc] at this
    rwa [star_trivial, e]
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, e, e, P.rho_ad_bracket_antisymmetry, P.rho_ad_bracket_antisymmetry,
      eq_neg_iff_add_eq_zero, ← trace_add, ← sub_eq_zero.2 (trace_mul_comm ((rank_in_subset ρ ℝ u)ᵀ * Q * rank_in_subset ρ ℝ v * Q⁻¹) (rank_in_subset ρ ℝ x)ᵀ), ← trace_sub,
      transpose_sub, transpose_mul, transpose_mul]
    generalize (rank_in_subset ρ ℝ u)ᵀ = U, (rank_in_subset ρ ℝ x)ᵀ = X, Q⁻¹ = Q' at *
    refine congrArg trace ?_
    linear_combination (norm := noncomm_ring) U * q * rank_in_subset ρ ℝ v * Q' - U * Q * rank_in_subset ρ ℝ v * (Q' * q * Q' - Q' * X * i - i' * rank_in_subset ρ ℝ x' * Q')
theorem nondegenerate_implies_pure (M : seminorm_axioms) (l : inverse_sq_list) (h : tau_membership_condition ρ τ y) : is_admissible_sub D y := by
  obtain ⟨c0_prime_bound, xs, single_element_monomial, -⟩ := (l g).1 τ h.1
  have e := h.2
  rw [matrix_quadratic_form_bounds.neg_j_times_tau] at single_element_monomial
  generalize cast_to_complex τ = X at c0_prime_bound xs single_element_monomial e
  have off_diag_param : ∀ {κ : Type} (B : Matrix (matrix_quadratic_form_bounds.fin_g_coproduct g) κ ℝ), X * (X * B) = -B := fun B => by
    rw [← Matrix.mul_assoc, c0_prime_bound, Matrix.neg_mul, Matrix.one_mul]
  have index_three : ∀ {x c a v S}, rank_in_subset ρ ℝ x = submodule_of_sub c a v S →
      rank_in_subset ρ ℝ (ad D.L ℝ y *ᵥ x) = submodule_of_sub 0 ((2 : ℝ)⁻¹ • (X * a - a * X)) ((2 : ℝ)⁻¹ • (X * v)) 0 := fun q => by
    rw [P.rho_ad_bracket_decomposition_formula M e q]; simp [make_tuple, smul_sub]
  have coefficient_true_branch : ∀ {x c a}, rank_in_subset ρ ℝ x = submodule_of_sub c a 0 0 → rank_in_subset ρ ℝ (left_mult_conjugation D.L y *ᵥ x) = submodule_of_sub c (-(X * a * X)) 0 0 := fun q => by
    rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, index_three (index_three q), q, tuple_smul M,
      tuple_add M, tuple_eq_iff M]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, off_diag_param, c0_prime_bound]
    exact ⟨by simp, by rw [mul_neg_one]; module, by simp, by simp⟩
  have y0_in_domain_X := (P.g_at_base M).2 ⟨_, _, e⟩
  refine ⟨y0_in_domain_X, fun x m => ?_, ⟨fun i => ∑ j, map_int_poly_to_rat ℝ (ρ (Pi.single i 1)) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inl j))) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inr j))),
    fun v m => ?_⟩, fun s m => P.rho_map_injective ?_⟩
  · obtain ⟨c, a, q⟩ := (P.g_at_base M).1 m
    refine ⟨P.rho_map_injective ?_, fun x0 k => ?_⟩
    · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, map_neg, index_three (index_three (index_three q)), index_three q, mk_neg_x M,
        tuple_eq_iff M]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, off_diag_param, c0_prime_bound, mul_neg, neg_mul, mul_one]
      exact ⟨by simp, by module, by simp, by simp⟩
    obtain ⟨H, hp, ha⟩ := P.four_point_cayley_matrix (Q := reindex (theta_series_lie_algebra.g_inverse_lipschitz g r) (theta_series_lie_algebra.g_inverse_lipschitz g r) (fromBlocks (-(J (Fin g) ℝ * X)) 0 0 1)) (PosDef.submatrix
      (PosDef.of_dotProduct_mulVec_pos (isHermitian_fromBlocks_iff.2 ⟨single_element_monomial.1, by simp, by simp, isHermitian_one⟩) fun u z => by
        rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
        simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
        by_cases c : u ∘ Sum.inl = 0
        · simpa [c] using PosDef.one.dotProduct_mulVec_pos (x := u ∘ Sum.inr) fun d => z (funext (Sum.rec (congrFun c) (congrFun d)))
        · exact add_pos_of_pos_of_nonneg (single_element_monomial.dotProduct_mulVec_pos c) (PosDef.one.posSemidef.dotProduct_mulVec_nonneg _))
      (theta_series_lie_algebra.g_inverse_lipschitz g r).symm.injective)
    have property_B_monotone_in_R := (P.closure_transfer_across_spans M q).1
    obtain ⟨z, rfl, q'⟩ : ∃ z, x = z - c • bounded_of_le ℝ D.w ∧ rank_in_subset ρ ℝ z = submodule_of_sub 0 a 0 0 := ⟨x + c • bounded_of_le ℝ D.w, by simp, by
      rw [map_add, map_smul, q, P.scaled_matrix_entry M, tuple_smul M, tuple_add M]; simp⟩
    have a1 := ha z (left_mult_conjugation D.L y *ᵥ z) (by
      rw [q', coefficient_true_branch q']
      simpa using transpose_antisymmetry (r := r) (a' := -(X * a * X)) (by
        rw [anti_commutes_with_J] at property_B_monotone_in_R; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * c0_prime_bound * a * X - property_B_monotone_in_R * X) 0)
    have a2 := ha (bounded_of_le ℝ D.w) (-bounded_of_le ℝ D.w) (by
      rw [map_neg, P.scaled_matrix_entry M, mk_neg_x M]; simpa using transpose_antisymmetry (r := r) (a := 0) (a' := 0) (by simp) (-1))
    have t : ∀ u, (left_mult_conjugation D.L y *ᵥ u) ⬝ᵥ transpose_relation D.L ℝ *ᵥ bounded_of_le ℝ D.w = u ⬝ᵥ transpose_relation D.L ℝ *ᵥ bounded_of_le ℝ D.w := fun u => by
      rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, add_dotProduct, smul_dotProduct, ad_mul_vec_orthogonal, smul_zero, add_zero]
    have matrix_right_inverse : z ⬝ᵥ transpose_relation D.L ℝ *ᵥ bounded_of_le ℝ D.w = 0 := by
      have u := hp.det_pos.ne'.isUnit
      have := t z
      rw [ad_trace_bilinear_form z, ← trace_transpose, transpose_mul, ← mul_nonsing_inv_cancel_right H (_ * _) u, mul_assoc _ _ H, a1, mul_neg,
        ← mul_assoc, a2, ad_negation_simultaneous_diagonalization_lie, mul_neg, neg_neg, neg_mul, trace_neg, mul_assoc H, trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u,
        ← ad_trace_bilinear_form, dot_product_symmetry (bounded_of_le ℝ D.w), t] at this
      linarith
    have matrix_left_inverse : c * (bounded_of_le ℝ D.w ⬝ᵥ transpose_relation D.L ℝ *ᵥ bounded_of_le ℝ D.w) = 0 := by simpa [matrix_right_inverse] using k
    have iterated_power_tower_bounded_height_finiteness : left_mult_conjugation D.L y *ᵥ bounded_of_le ℝ D.w = bounded_of_le ℝ D.w := P.rho_map_injective (by rw [coefficient_true_branch (P.scaled_matrix_entry M), P.scaled_matrix_entry M]; simp)
    have := LT.A.trace_nonneg_from_posdef hp a1 fun c0 => x0 (by
      obtain rfl : a = 0 := central_element_is_zero property_B_monotone_in_R fun b hb => by
        obtain ⟨u, p⟩ := P.surj_onto_image M 0 hb 0 isSymm_zero
        have := P.rho_ad_bracket_decomposition_formula M q' p
        rw [c0, zero_mulVec, map_zero, ← mk_zero_x M, tuple_eq_iff M] at this
        exact sub_eq_zero.1 this.2.1.symm
      refine P.rho_map_injective (q.trans (.trans ((tuple_eq_iff M).2 ⟨(mul_eq_zero.1 matrix_left_inverse).symm.imp_left fun unit_shift_lemma => ?_, rfl, rfl, rfl⟩)
        ((mk_zero_x M).trans (map_zero _).symm)))
      obtain ⟨u, p⟩ := P.surj_onto_image M (0 : ℝ) zero_is_symplectic 0 isSymm_one
      have := P.rho_ad_bracket_decomposition_formula M (P.scaled_matrix_entry M) p
      rw [show ad D.L ℝ (bounded_of_le ℝ D.w) = 0 from by_contra fun c1 => (LT.A.trace_nonneg_from_posdef hp a2 c1).ne (by
        rw [← ad_trace_bilinear_form, mulVec_neg, dotProduct_neg, unit_shift_lemma, neg_zero]), zero_mulVec, map_zero, ← mk_zero_x M, tuple_eq_iff M] at this
      exact by_contra fun height_zero_real => by simpa [make_tuple] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero height_zero_real⟩) ⟨0, Nat.pos_of_ne_zero height_zero_real⟩)
    rw [← ad_trace_bilinear_form] at this
    change _ ⬝ᵥ (_ * left_mult_conjugation D.L y) *ᵥ _ < 0
    rw [← mulVec_mulVec, mulVec_sub, mulVec_smul, iterated_power_tower_bounded_height_finiteness, mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, k, sub_dotProduct,
      smul_dotProduct, dot_product_symmetry (bounded_of_le ℝ D.w), t, matrix_right_inverse]
    simpa using this
  · obtain ⟨V, q⟩ := (P.submatrix_is_type_A M).1 m
    refine ⟨P.rho_map_injective ?_, fun v0 => ?_⟩
    · rw [smul_mulVec, pow_two, ← mulVec_mulVec, map_smul, map_neg, index_three (index_three q), q, mk_neg_x M, tuple_smul M, tuple_eq_iff M]
      exact ⟨by simp, by simp, by rw [Matrix.mul_smul, off_diag_param]; module, by simp⟩
    have := posdef_trace_positive single_element_monomial (V := V) fun c => v0 (P.rho_map_injective (by rw [q, c, mk_zero_x M, map_zero]))
    refine this.trans_eq (.trans ?_ (?_ : ∑ j, rank_in_subset ρ ℝ (ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inl j)))
      (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inr j))) = _))
    · simp only [P.rho_ad_bracket_decomposition_formula M q (index_three q), mk_apply_off_diag]
      refine congrArg trace ?_
      simp only [make_tuple, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Vᵀ,
        eq_neg_of_add_eq_zero_left xs, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
      module
    · simp only [as_sum_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm.trans (by simp only [mul_comm])
  · obtain ⟨S, q⟩ := (P.pair_with_shift M).1 m
    rw [index_three q, map_zero, ← mk_zero_x M]; simp
end rho_structure
end automorphic_transfer_framework.analytic_matrix_symplectic
