import Proofs.lattice_frame_cone
import Proofs.adic_fixed_point_matrix
import Proofs.adjugate_matrix_idempotent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix Complex almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.L
variable {D : data_bundle_almost_complex_lattice_automorphic} {s : approx_condition_A} {E : period_domain_seminorm_axiom_bundle s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q q' : sq_matrix s.s.N ℂ} {x y : vec_2 D.n ℝ}
  {c z : vec_2 s.s.N ℂ}

variable (s) in
theorem h_mu_property : hypothesis_structure_nonzero_weights s.H s.μ ℂ := (⟨s.hH.1.transpose_relation.isUnit, by norm_num, fun i => by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ : hypothesis_structure_nonzero_weights s.H s.μ ℚ).map (Rat.castHom ℂ)
variable (s) in
def c_i_nonzero : vec_2 s.s.N ℂ := I • (h_mu_property s).h
theorem conjugation_properties_of_imaginary_element : triple_nesting_nilpotent s.H.L (c_i_nonzero s) ∧ p_minus (adjoin_matrix s.H.L (c_i_nonzero s)) = matrix_mv_polynomial_entries s.H (-s.μ) ℂ ∧ p_plus (adjoin_matrix s.H.L (c_i_nonzero s)) = matrix_mv_polynomial_entries s.H s.μ ℂ := by
  have t : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1 := fun i => by
    have := abs_le.1 ((h_mu_property s).w i); omega
  rw [triple_nesting_nilpotent, adjoin_matrix, c_i_nonzero, ad_smul_linear_bilinear_symplectic_bounds, hypothesis_structure_nonzero_weights.ad_h_maps_to_mu, smul_smul, I_mul_I, neg_one_smul]
  simp only [p_minus, p_plus, weight_diagonal_matrix, matrix_mv_polynomial_entries, diagonal_neg, diagonal_mul_diagonal, diagonal_sub, diagonal_add, ← diagonal_smul]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg diagonal (funext fun i => ?_) <;> rcases t i with h | h | h <;>
    norm_num [h, dotProduct_neg]
theorem val_adjugate {n : ℕ} (L : structure_alt_jac n) (c : vec_2 n ℂ) : (p_minus (adjoin_matrix L c))ᵀ * transpose_relation L ℂ = transpose_relation L ℂ * p_plus (adjoin_matrix L c) := by
  have a : (adjoin_matrix L c)ᵀ * transpose_relation L ℂ = -(transpose_relation L ℂ * adjoin_matrix L c) := by
    rw [adjoin_matrix, transpose_smul, smul_mul_assoc, ad_transpose_anti_commute, mul_smul_comm, smul_neg]
  rw [p_minus, p_plus, transpose_smul, smul_mul_assoc, mul_smul_comm, transpose_sub, transpose_mul]
  exact congrArg _ (by linear_combination (norm := noncomm_ring) (adjoin_matrix L c)ᵀ * a - a * adjoin_matrix L c - a)
theorem le_R_implies_le_E : p_adic_field_data s.H.L (c_i_nonzero s) z ↔ matrix_mv_polynomial_entries s.H (-s.μ) ℂ *ᵥ z = z := by rw [p_adic_field_data, conjugation_properties_of_imaginary_element.2.1]
theorem norm_equiv_dual_norm {c' : vec_2 s.s.N ℂ} : p_minus (adjoin_matrix s.H.L c') * p_minus (adjoin_matrix s.H.L c) = p_minus (adjoin_matrix s.H.L c) ↔
    p_plus (adjoin_matrix s.H.L c) * p_plus (adjoin_matrix s.H.L c') = p_plus (adjoin_matrix s.H.L c) := by
  simpa only [one_mul, mul_one] using dual_rep (g := 1) (g' := 1) (h_mu_property s).k (val_adjugate _ c) (val_adjugate _ c') (by simp)
theorem up_positive_definite_criterion (tuple_x : triple_nesting_nilpotent s.H.L c) : p_adic_field_data s.H.L (c_i_nonzero s) (c_i_nonzero s - c) ↔ matrix_mv_polynomial_entries s.H (-s.μ) ℂ * p_minus (adjoin_matrix s.H.L c) = p_minus (adjoin_matrix s.H.L c) ∧
    matrix_mv_polynomial_entries s.H s.μ ℂ * p_plus (adjoin_matrix s.H.L c) = matrix_mv_polynomial_entries s.H s.μ ℂ := by
  have pp : ∀ {c}, triple_nesting_nilpotent s.H.L c → ∀ v, p_adic_field_data s.H.L c (p_minus (adjoin_matrix s.H.L c) *ᵥ v) := fun {c} h v => by
    rw [p_adic_field_data, mulVec_mulVec]
    refine congrArg (· *ᵥ v) ?_
    unfold triple_nesting_nilpotent at h
    simp only [p_minus, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← mul_assoc, h]
    module
  rw [← conjugation_properties_of_imaginary_element.2.1, ← conjugation_properties_of_imaginary_element.2.2]
  refine ⟨fun u => ⟨ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.joint_condition_transfer conjugation_properties_of_imaginary_element.1 tuple_x _).2 (pp tuple_x v)),
    norm_equiv_dual_norm.1 (ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.joint_condition_transfer conjugation_properties_of_imaginary_element.1 tuple_x _).1 (pp conjugation_properties_of_imaginary_element.1 v)))⟩,
    fun ⟨a, b⟩ => ?_⟩
  have a' := norm_equiv_dual_norm.1 a
  have b' := norm_equiv_dual_norm.2 b
  have e : ad s.H.L ℂ (I • (c_i_nonzero s - c)) = p_plus (adjoin_matrix s.H.L (c_i_nonzero s)) - p_plus (adjoin_matrix s.H.L c) + (p_minus (adjoin_matrix s.H.L c) - p_minus (adjoin_matrix s.H.L (c_i_nonzero s))) := by
    rw [ad_smul_linear_bilinear_symplectic_bounds, ad_subtractive_simultaneous_diagonalization_lie, smul_sub, ← adjoin_matrix, ← adjoin_matrix]
    simp only [p_minus, p_plus]
    module
  rw [conjugation_properties_of_imaginary_element.2.1] at a b' e
  rw [conjugation_properties_of_imaginary_element.2.2] at a' b e
  have w := fun i => abs_le.1 ((h_mu_property s).w i)
  suffices k : multiplicative_submultiplicative s.H {v | 1 ≤ v ⬝ᵥ s.μ} (ad s.H.L ℂ (I • (c_i_nonzero s - c))) from le_R_implies_le_E.2 (Z_is_fixed_vector (Λ := ⊤) fun i n => ⟨by
    have : 1 ≤ s.H.wt i ⬝ᵥ s.μ := (h_mu_property s).e2_matrix_product k i (mul_ne_zero I_ne_zero n)
    have := w i
    rw [dotProduct_neg]; omega, trivial⟩)
  rw [e]
  refine multiplicative_submultiplicative.add (fun i j n => ?_) fun i j n => ?_
  · have h1 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans (congrArg₂ (· - ·) matroid_structure_entropy_decomposition_determinant_4 a')) i j
    have h2 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans ((congrArg₂ (· - ·) matroid_structure_entropy_decomposition_determinant_4 b).trans (sub_self _))) i j
    generalize matrix_mv_polynomial_entries s.H s.μ ℂ - p_plus (adjoin_matrix s.H.L c) = X at n h1 h2
    simp only [matrix_mv_polynomial_entries, mul_diagonal, diagonal_mul, Matrix.zero_apply] at h1 h2
    have := w i
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
  · have h1 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans (congrArg₂ (· - ·) a matroid_structure_entropy_decomposition_determinant_4)) i j
    have h2 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans ((congrArg₂ (· - ·) b' matroid_structure_entropy_decomposition_determinant_4).trans (sub_self _))) i j
    generalize p_minus (adjoin_matrix s.H.L c) - matrix_mv_polynomial_entries s.H (-s.μ) ℂ = X at n h1 h2
    simp only [matrix_mv_polynomial_entries, mul_diagonal, diagonal_mul, Matrix.zero_apply, dotProduct_neg] at h1 h2
    have := w j
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
theorem unit_equiv_eigenvalue_shift (a : parabolic_automorphism_structure s.H.L q) (e : q * q' = 1) : strict_weight_vanishing s.H s.μ q ↔ p_adic_field_data s.H.L (c_i_nonzero s) (c_i_nonzero s - q *ᵥ c_i_nonzero s) := by
  have e' := mul_eq_one_comm.1 e
  rw [up_positive_definite_criterion (a.tuple_x e conjugation_properties_of_imaginary_element.1), a.adjoin_matrix e, conjugation_equivariance_simultaneous_diagonalization_lie_3 e', conjugation_equivariance_simultaneous_diagonalization_lie_2 e', conjugation_properties_of_imaginary_element.2.1, conjugation_properties_of_imaginary_element.2.2, (h_mu_property s).pred_iff_two_sided_annihilation]
  exact ⟨fun ⟨h, k⟩ => ⟨by rw [← mul_assoc, k], by rw [← mul_assoc, ← mul_assoc, h, mul_assoc, e, mul_one]⟩, fun ⟨h, k⟩ =>
    ⟨by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) k,
      by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) h⟩⟩

variable (E S) in
structure poly_degree_bound_structure : Prop where
  twisted_eval_hom : ∀ z, E *ᵥ S *ᵥ z = z
  idempotent_commutes_with_a : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v
  as : ∀ a z, ad D.L ℂ a *ᵥ S *ᵥ z = S *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z
  ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.embed_right_real y *ᵥ v = 0
theorem faithfulness_of_pairing {v : vec_2 D.n ℂ} (k : ∀ z, z ⬝ᵥ transpose_relation D.L ℂ *ᵥ v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem)
  (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
theorem existence_of_intertwiner (u : Function.Surjective E.mulVec) (idempotent_commutes_with_a : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v)
    (ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.embed_right_real y *ᵥ v = 0) : ∃ S, poly_degree_bound_structure E S := by
  obtain ⟨T, t⟩ : ∃ T : Matrix (Fin D.n) (Fin s.s.N) ℂ, ∀ v z, v ⬝ᵥ transpose_relation D.L ℂ *ᵥ T *ᵥ z = (E *ᵥ v) ⬝ᵥ transpose_relation s.H.L ℂ *ᵥ z :=
    ⟨(transpose_relation D.L ℂ)⁻¹ * (Eᵀ * transpose_relation s.H.L ℂ), fun v z => by
      rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (M_nonsingular D.mem).isUnit, ← mulVec_mulVec, dotProduct_mulVec v,
        vecMul_transpose]⟩
  have as : ∀ a z, ad D.L ℂ a *ᵥ T *ᵥ z = T *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z := fun a z => sub_eq_zero.1 (faithfulness_of_pairing fun v => by
    rw [mulVec_sub, dotProduct_sub, t, ← neg_neg (v ⬝ᵥ _), ← ad_skew_orthogonality, t, idempotent_commutes_with_a, ad_skew_orthogonality, neg_neg, sub_self])
  obtain ⟨R, r⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (E * T).mulVecLin).2 fun z e =>
    (h_mu_property s).ad_injective_via_dot_product fun y => by
      obtain ⟨v, rfl⟩ := u y
      rw [mulVecLin_apply, ← mulVec_mulVec] at e
      refine (t v z).symm.trans ((ad_trace_bilinear_form _ _).trans (isNilpotent_trace_of_isNilpotent
        ⟨2, ext_iff_mulVec.2 fun w => ?_⟩).eq_zero)
      rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie _ w, as, mulVec_neg, as, mulVec_neg, as, e, ad_zero_simultaneous_diagonalization_lie]
      simp)).exists_right_inv
  have l : ∀ z, R *ᵥ E *ᵥ T *ᵥ z = z := fun z => by
    rw [mulVec_mulVec z, mulVec_mulVec, mul_eq_one_comm.1 r, one_mulVec]
  have r' : ∀ z, E *ᵥ T *ᵥ R *ᵥ z = z := fun z => by rw [mulVec_mulVec _ E, mulVec_mulVec, r, one_mulVec]
  exact ⟨T * R, fun z => by rw [← mulVec_mulVec, r'], idempotent_commutes_with_a, fun a z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, as, ← l (_ *ᵥ R *ᵥ z), ← as, idempotent_commutes_with_a, r'], ker⟩
namespace poly_degree_bound_structure
variable (h : poly_degree_bound_structure E S)
include h
theorem property_B_monotone_in_R (z : vec_2 s.s.N ℂ) (v : vec_2 D.n ℂ) : ad D.L ℂ (S *ᵥ z) *ᵥ v = S *ᵥ ad s.H.L ℂ z *ᵥ E *ᵥ v := by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, h.as, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, neg_neg]
theorem property_embedding_monotone_in_R (m : y ∈ D.X) : S *ᵥ E *ᵥ unit_conjugate y = unit_conjugate y := sub_eq_zero.1 (faithfulness_of_pairing fun z => by
  rw [ad_trace_bilinear_form, ad_subtractive_simultaneous_diagonalization_lie, (ext_iff_mulVec.2 fun v => by
    rw [h.property_B_monotone_in_R, ← h.as, eq_comm, ← sub_eq_zero, ← mulVec_sub]
    exact (h.ker _).1 (by rw [mulVec_sub, h.twisted_eval_hom, sub_self]) y m : ad D.L ℂ (S *ᵥ E *ᵥ unit_conjugate y) = ad D.L ℂ (unit_conjugate y)), sub_self,
    mul_zero, trace_zero])
theorem e_fixes_d_vector (a v : vec_2 D.n ℂ) : E *ᵥ p_minus (adjoin_matrix D.L a) *ᵥ v = p_minus (adjoin_matrix s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v ∧
    E *ᵥ p_plus (adjoin_matrix D.L a) *ᵥ v = p_plus (adjoin_matrix s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v := by
  simp only [p_minus, p_plus, adjoin_matrix, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.idempotent_commutes_with_a, and_self]
theorem E_maps_real_basis_to_real_elements (y : vec_2 D.n ℝ) : p_minus (adjoin_matrix s.H.L (E *ᵥ unit_conjugate y)) * E = E * D.filter_add_step y ∧ p_plus (adjoin_matrix s.H.L (E *ᵥ unit_conjugate y)) * E = E * D.pm y := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, via_exponential, pm_via_exponential, h.e_fixes_d_vector, implies_true, and_self]
theorem S_intertwines_norm_operators (a : vec_2 D.n ℂ) (z : vec_2 s.s.N ℂ) : p_minus (adjoin_matrix D.L a) *ᵥ S *ᵥ z = S *ᵥ p_minus (adjoin_matrix s.H.L (E *ᵥ a)) *ᵥ z ∧
    p_plus (adjoin_matrix D.L a) *ᵥ S *ᵥ z = S *ᵥ p_plus (adjoin_matrix s.H.L (E *ᵥ a)) *ᵥ z := by
  simp only [p_minus, p_plus, adjoin_matrix, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.as, and_self]
theorem tuple_x (m : y ∈ D.X) : triple_nesting_nilpotent s.H.L (E *ᵥ unit_conjugate y) := ext_iff_mulVec.2 fun z => by
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (real_vector_in_range (connectedComponentIn_subset _ _ m) : triple_nesting_nilpotent D.L (unit_conjugate y))
  simpa only [adjoin_matrix, smul_mulVec, ← mulVec_mulVec, mulVec_smul, h.idempotent_commutes_with_a, h.twisted_eval_hom] using this
theorem gamma_in_level3_implies_L_property (a : parabolic_automorphism_structure s.H.L q) (e : q * q' = 1) : poly_degree_bound_structure (q * E) (S * q') := by
  refine ⟨fun z => ?_, fun b v => ?_, fun b z => ?_, fun v => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, h.twisted_eval_hom, mulVec_mulVec, e, one_mulVec]
  · simp only [← mulVec_mulVec, h.idempotent_commutes_with_a, a.commutator_x]
  · simp only [← mulVec_mulVec, h.as, (a.action_preserves_membership e).commutator_x]
    rw [mulVec_mulVec _ q', mul_eq_one_comm.1 e, one_mulVec]
  · rw [← h.ker, ← mulVec_mulVec]
    exact map_eq_zero_iff q.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
end poly_degree_bound_structure
theorem complexify_solution_iff (m : y ∈ D.X) : matrix_degree_bounded.Frame s.s y E ↔ (∃ S, poly_degree_bound_structure E S) ∧ p_adic_field_data s.H.L (c_i_nonzero s) (c_i_nonzero s - E *ᵥ unit_conjugate y) := by
  have w_of_WEx_identity : ∀ a, s.H.wt a ⬝ᵥ -s.μ = -1 ↔ s.s.w a = 2 := fun a => by
    have := s.hH.2.2 a; rw [dotProduct_neg, Fin.ext_iff, Fin.val_two]; omega
  have w_is_grade_zero : ∀ a, s.H.wt a ⬝ᵥ s.μ = -1 ↔ s.s.w a = 0 := fun a => by
    have := s.hH.2.2 a; rw [Fin.ext_iff, Fin.val_zero]; omega
  have k : ∀ S, poly_degree_bound_structure E S → (p_adic_field_data s.H.L (c_i_nonzero s) (c_i_nonzero s - E *ᵥ unit_conjugate y) ↔
      ∀ a, (s.s.w a ≠ 2 → E a ᵥ* D.filter_add_step y = 0) ∧ (s.s.w a = 0 → E a ᵥ* D.pm y = E a)) := fun S h => by
    have c : ∀ P Q : sq_matrix s.s.N ℂ, P * E = Q * E ↔ P = Q := fun P Q => ⟨fun e => ext_iff_mulVec.2 fun z => by
      rw [← h.twisted_eval_hom z, mulVec_mulVec (S *ᵥ z), e, mulVec_mulVec (S *ᵥ z)], fun e => by rw [e]⟩
    rw [up_positive_definite_criterion (h.tuple_x m), ← c (_ * p_minus _), ← c (_ * p_plus _), Matrix.mul_assoc, Matrix.mul_assoc, (h.E_maps_real_basis_to_real_elements y).1, (h.E_maps_real_basis_to_real_elements y).2,
      forall_and]
    refine and_congr ?_ ?_ <;> simp only [← Matrix.ext_iff, matrix_mv_polynomial_entries, diagonal_mul, w_of_WEx_identity, w_is_grade_zero] <;>
      refine forall_congr' fun a => ?_ <;> split_ifs with b <;> simp [b, funext_iff, mul_apply', vecMul, eq_comm]
  rw [matrix_degree_bounded.Frame, ← s.hH.2.1]
  refine ⟨fun ⟨a, b, c, _, d⟩ => ?_, fun ⟨⟨S, h⟩, u⟩ => ?_⟩
  · obtain ⟨S, h⟩ := existence_of_intertwiner (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin)
      (a.trans (Module.finrank_fin_fun ℂ).symm))) (fun a v => by rw [mulVec_mulVec, b, mulVec_mulVec]) c
    exact ⟨⟨S, h⟩, (k S h).2 d⟩
  have r : ∀ P : sq_matrix s.s.N ℂ, (P * E).rank = P.rank := fun P => (rank_mul_le_left _ _).antisymm ((congrArg rank
    (ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, ← mulVec_mulVec, h.twisted_eval_hom])).trans_le (rank_mul_le_left _ S))
  refine ⟨by rw [← Matrix.one_mul E, r, rank_one, Fintype.card_fin], fun a => ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, h.idempotent_commutes_with_a, mulVec_mulVec], h.ker, ?_, (k S h).1 u⟩
  obtain ⟨a, b⟩ := (up_positive_definite_criterion (h.tuple_x m)).1 u
  rw [← conjugation_properties_of_imaginary_element.2.2, ← norm_equiv_dual_norm, conjugation_properties_of_imaginary_element.2.1] at b
  rw [← (h.E_maps_real_basis_to_real_elements y).1, r, ((congrArg rank a.symm).trans_le (rank_mul_le_left _ _)).antisymm
      ((congrArg rank b.symm).trans_le (rank_mul_le_left _ _)), ← rank_transpose,
    ← rank_mul_eq_left_of_isUnit_det _ _ (h_mu_property s).k, transpose_sign_identity, rank_mul_eq_right_of_isUnit_det _ _ (h_mu_property s).k, matrix_mv_polynomial_entries, rank_diagonal]
  exact (Fintype.card_congr (s.s.low.trans (Equiv.subtypeEquivRight fun a => by simp [w_is_grade_zero])).symm).trans (Fintype.card_fin _)

variable (E S) in
def lift (q : sq_matrix s.s.N ℂ) : sq_matrix D.n ℂ := S * q * E + (1 - S * E)
theorem lift_mul_vec_decomposition (v : vec_2 D.n ℂ) : lift E S q *ᵥ v = S *ᵥ q *ᵥ E *ᵥ v + (v - S *ᵥ E *ᵥ v) := by
  simp only [lift, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
theorem lift_one_eq_one : lift E S 1 = 1 := by rw [lift, Matrix.mul_one, add_sub_cancel]
theorem poly_degree_bound_structure.lift_spec_x (h : poly_degree_bound_structure E S) (v : vec_2 D.n ℂ) : E *ᵥ lift E S q *ᵥ v = q *ᵥ E *ᵥ v := by
  simp only [lift_mul_vec_decomposition, mulVec_add, mulVec_sub, h.twisted_eval_hom, sub_self, add_zero]
theorem poly_degree_bound_structure.lift_mul_reflection_lift_homomorphism (h : poly_degree_bound_structure E S) : lift E S q * lift E S q' = lift E S (q * q') := ext_iff_mulVec.2 fun v => by
  rw [← mulVec_mulVec, lift_mul_vec_decomposition, h.lift_spec_x, lift_mul_vec_decomposition, lift_mul_vec_decomposition, ← mulVec_mulVec, add_sub_cancel_left]
theorem poly_degree_bound_structure.lift_mem_domain_q_submodule_and_formal_series (h : poly_degree_bound_structure E S) (a : parabolic_automorphism_structure s.H.L q) : parabolic_automorphism_structure D.L (lift E S q) := fun b => ext_iff_mulVec.2 fun v => by
  simp only [← mulVec_mulVec, lift_mul_vec_decomposition, ad_additive_adjoint_structure_constants, ad_subtractive_simultaneous_diagonalization_lie, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, h.as, h.property_B_monotone_in_R, h.idempotent_commutes_with_a,
    h.twisted_eval_hom, a.commutator_x]
  abel
theorem poly_degree_bound_structure.lift_frame_iff (h : poly_degree_bound_structure E S) (f : p_adic_field_data s.H.L (c_i_nonzero s) (c_i_nonzero s - E *ᵥ unit_conjugate y)) (m : y ∈ D.X) (a : parabolic_automorphism_structure s.H.L q) (e : q * q' = 1) :
    x ∈ D.X ∧ matrix_degree_bounded.Frame s.s x (q' * E) ↔ N.is_fixed_point_condition D (lift E S q) y x := and_congr_right fun k => by
  have e' := mul_eq_one_comm.1 e
  have h' := h.gamma_in_level3_implies_L_property (a.action_preserves_membership e) e'
  have c : ∀ z, q *ᵥ q' *ᵥ z = z := fun z => by rw [mulVec_mulVec, e, one_mulVec]
  rw [complexify_solution_iff k, and_iff_right ⟨_, h'⟩, via_exponential]
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have := congrArg (S *ᵥ ·) (a.up e ((u.joint_condition_transfer conjugation_properties_of_imaginary_element.1 (h'.tuple_x k) _).1 (f.sub_2 u)))
    simp only [← mulVec_mulVec, c, ← (h.S_intertwines_norm_operators _ _).1, sub_sub_sub_cancel_left] at this
    rwa [mulVec_sub q, c, mulVec_sub S, h.property_embedding_monotone_in_R k, ← add_zero (S *ᵥ _), ← sub_self (unit_conjugate y), ← congrArg (unit_conjugate y - ·) (h.property_embedding_monotone_in_R m),
      ← lift_mul_vec_decomposition] at this
  · have := (a.action_preserves_membership e).up e' ((h.e_fixes_d_vector _ _).1.symm.trans (congrArg (E *ᵥ ·) u))
    rw [mulVec_sub, h.lift_spec_x, mulVec_sub, mulVec_mulVec _ q' q, e', one_mulVec, mulVec_mulVec] at this
    simpa only [sub_sub_sub_eq, add_sub_add_right_eq_sub, sub_add_cancel, sub_sub, add_sub_cancel] using
      f.sub_2 ((f.joint_condition_transfer conjugation_properties_of_imaginary_element.1 (h.tuple_x m) _).2 ((this.joint_condition_transfer (h'.tuple_x k) (h.tuple_x m) _).1 this))

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
