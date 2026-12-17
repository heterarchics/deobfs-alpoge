import Proofs.transcendence_main_hypotheses
import Proofs.matrix_entry_bounds_3
import Proofs.annihilator_pairing_span
import Proofs.adjoint_reduction_commutation
import Proofs.matrix_eigenvalue_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.eigenvalue_submodule_operator_bound
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.modular_matrix_reduction
variable {D : data_bundle_almost_complex_lattice_automorphic} {W : Submodule ℝ (vec_2 D.n ℝ)} {N : ℝ} {e : sq_matrix D.n ℝ} {w t y : vec_2 D.n ℝ}

structure good_pair_structure_good_pair_approximation (D : data_bundle_almost_complex_lattice_automorphic) (W : Submodule ℝ (vec_2 D.n ℝ)) (N : ℝ) (e : sq_matrix D.n ℝ) : Prop where
  mem : ∀ w, e *ᵥ w ∈ W
  weight_equiv_negation : ∀ w, ∀ z ∈ W, (e *ᵥ w) ⬝ᵥ transpose_relation D.L ℝ *ᵥ z = N * (w ⬝ᵥ transpose_relation D.L ℝ *ᵥ z)
  nd : ∀ w ∈ W, (∀ z ∈ W, w ⬝ᵥ transpose_relation D.L ℝ *ᵥ z = 0) → w = 0
theorem good_pair_structure_good_pair_approximation.span_implies (h : good_pair_structure_good_pair_approximation D W N e) (m : w ∈ W) : e *ᵥ w = N • w := sub_eq_zero.1 (h.nd _ (sub_mem (h.mem w) (W.smul_mem _ m))
  fun _ k => by rw [sub_dotProduct, h.weight_equiv_negation w _ k, smul_dotProduct, smul_eq_mul, sub_self])
theorem good_pair_structure_good_pair_approximation.monotone_sub (h : good_pair_structure_good_pair_approximation D W N e) (k : ∀ z ∈ W, ad D.L ℝ t *ᵥ z ∈ W) : Commute e (ad D.L ℝ t) := ext_iff_mulVec.2 fun z => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_eq_zero.1 (h.nd _ (sub_mem (h.mem _) (k _ (h.mem z))) fun u m => by
    rw [sub_dotProduct, h.weight_equiv_negation _ u m, ad_skew_orthogonality, ad_skew_orthogonality, h.weight_equiv_negation _ _ (k u m), mul_neg, sub_self])
theorem good_pair_structure_good_pair_approximation.coefficient_true_branch (h : good_pair_structure_good_pair_approximation D W N e) (k : ∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) : Commute e (left_mult_conjugation D.L y) :=
  (Commute.one_right e).add_right (((h.monotone_sub k).pow_right 2).smul_right _)
theorem trace_nonneg_for_posdef_intertwining {n : ℕ} {Q M M' : sq_matrix n ℝ} (h : Q.PosDef) (s : Mᵀ * Q = Q * M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', -, e1, e2, -⟩ := q_selfadjoint_factorization (T := 1) h (by rw [transpose_one, one_mul, mul_one])
  have g_inverse_lipschitz := mul_eq_one_comm.1 e1
  have eventually_property_c_at_top : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, g_inverse_lipschitz, transpose_one]
  rw [show (M' * M).trace = ((P' * M * P)ᴴ * (P' * M * P)).trace by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      show Pᵀ * (Mᵀ * P'ᵀ) * (P' * M * P) = P' * (M' * M) * P by
        linear_combination (norm := noncomm_ring) Pᵀ * s * M * P - Pᵀ * Mᵀ * e2 * M * P + Pᵀ * e2 * M' * M * P +
          eventually_property_c_at_top * P' * M' * M * P, trace_mul_cycle, e1, one_mul]]
  exact ⟨(posSemidef_conjTranspose_mul_self _).trace_nonneg, fun z => by
    linear_combination (norm := noncomm_ring) P * trace_conjTranspose_mul_self_eq_zero_iff.1 z * P' - e1 * M * P * P' -
      M * e1⟩
theorem trace_bound_for_ad_product (h : y ∈ special_mu_set D.L) {r : sq_matrix D.n ℝ} (s : rᵀ * neg_j_times_tau D.L y = neg_j_times_tau D.L y * r) (i : r * r = r) (x : vec_2 D.n ℝ) :
    (ad D.L ℝ (left_mult_conjugation D.L y *ᵥ x) * ad D.L ℝ x * r).trace ≤ 0 ∧
      ((ad D.L ℝ (left_mult_conjugation D.L y *ᵥ x) * ad D.L ℝ x * r).trace = 0 → ad D.L ℝ x * r = 0) := by
  have a := left_mult_matrix_is_invertible h.1 (left_mult_conjugation D.L y *ᵥ x)
  rw [trace_norm_weight h] at a
  have k := trace_nonneg_for_posdef_intertwining (M := ad D.L ℝ x * r) (M' := -(r * ad D.L ℝ (left_mult_conjugation D.L y *ᵥ x))) (posDef_simultaneous_diagonalization_lie h) (by
    rw [transpose_mul]
    simp only [neg_j_times_tau] at s ⊢
    linear_combination (norm := noncomm_ring) -(rᵀ * ad_transpose_anti_commute (L := D.L) x * left_mult_conjugation D.L y) - rᵀ * transpose_relation D.L ℝ * a -
      s * ad D.L ℝ (left_mult_conjugation D.L y *ᵥ x))
  rwa [neg_mul, trace_neg, neg_nonneg, neg_eq_zero, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, i, ← mul_assoc] at k

theorem index_type_constructor {U V : nat_le_mul_class D.n} (C_r2_times_combined_plus_T_pow : D.compatible_tau_lie U y) (O_leq_V_subring : D.compatible_tau_lie V y) (le : V ≤ U)
    (id : ∀ x ∈ real_span_lie U, ∀ z ∈ real_span_lie V, ad D.L ℝ x *ᵥ z ∈ real_span_lie V) (pf : D.shift_deriv V = V) {p T : sq_matrix D.n ℝ} {d : ℝ} (triangular_action_conditions : N ≠ 0)
    (d0 : d ≠ 0) (E : good_pair_structure_good_pair_approximation D (real_span_lie U) N e) (P : good_pair_structure_good_pair_approximation D (real_span_lie V) 1 p) (hT : ∀ a b, a ⬝ᵥ transpose_relation D.L ℝ *ᵥ T *ᵥ b =
      d * (ad D.L ℝ (e *ᵥ a) * ad D.L ℝ (e *ᵥ b) * p).trace) : p * T = T ∧ (∀ c, T *ᵥ c = 0 → p *ᵥ c = 0) ∧
    Tᵀ * neg_j_times_tau D.L y = neg_j_times_tau D.L y * T ∧ ∀ μ x, x ≠ 0 → T *ᵥ x = μ • x → |μ| ≤ |d| * N ^ 2 := by
  have h : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ C_r2_times_combined_plus_T_pow.1
  have u := (isUnit_iff_isUnit_det _).2 (M_nonsingular (R := ℝ) h).isUnit
  have l := real_span_mono.2 le
  have c1 := fun a => P.monotone_sub (id _ (E.mem a))
  have c2 := P.coefficient_true_branch (ad_real_span_closure O_leq_V_subring.2.2)
  have abs_le_one_cases := E.coefficient_true_branch (ad_real_span_closure C_r2_times_combined_plus_T_pow.2.2)
  have property_B_monotone_in_R : ∀ a b, a ⬝ᵥ transpose_relation D.L ℝ *ᵥ p *ᵥ b = (p *ᵥ a) ⬝ᵥ transpose_relation D.L ℝ *ᵥ b := fun a b => by
    rw [dot_product_symmetry _ b, ← one_mul (b ⬝ᵥ _), ← P.weight_equiv_negation b _ (P.mem a), dot_product_symmetry (p *ᵥ b), P.weight_equiv_negation a _ (P.mem b), one_mul]
  have ii : p * p = p := ext_iff_mulVec.2 fun a => by rw [← mulVec_mulVec, P.span_implies (P.mem a), one_smul]
  have integer_matrix_one : ∀ a, ad D.L ℝ (e *ᵥ p *ᵥ a) * p = ad D.L ℝ (e *ᵥ a) * p := fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec b, ← mulVec_mulVec b]
    refine sub_eq_zero.1 (P.nd _ (sub_mem (id _ (E.mem _) _ (P.mem b)) (id _ (E.mem _) _ (P.mem b))) fun z m => ?_)
    have k := id _ (l (P.mem b)) z m
    rw [sub_dotProduct, ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie (e *ᵥ a), neg_dotProduct, neg_dotProduct, ad_skew_orthogonality, ad_skew_orthogonality, E.weight_equiv_negation _ _ (l k),
      E.weight_equiv_negation _ _ (l k), P.weight_equiv_negation _ _ k, one_mul, sub_self]
  have t1 : p * T = T := u.mul_left_cancel (matrix_bilinear_form_injective fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, property_B_monotone_in_R, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _),
      ← (c1 b).eq, ← mul_assoc (ad D.L ℝ _), ← mul_assoc (ad D.L ℝ _), integer_matrix_one])
  have t2 : T * p = T := u.mul_left_cancel (matrix_bilinear_form_injective fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _), integer_matrix_one])
  have q_bracket_bound : ∀ a b, a ⬝ᵥ neg_j_times_tau D.L y *ᵥ b = -((left_mult_conjugation D.L y *ᵥ a) ⬝ᵥ transpose_relation D.L ℝ *ᵥ b) := fun a b => by
    rw [neg_j_times_tau, ← commutes_simultaneous_diagonalization_lie h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s : pᵀ * neg_j_times_tau D.L y = neg_j_times_tau D.L y * p := matrix_bilinear_form_injective fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, q_bracket_bound, q_bracket_bound, property_B_monotone_in_R, mulVec_mulVec a p, c2.eq,
      mulVec_mulVec a]
  have g : ∀ x ∈ real_span_lie V, x ⬝ᵥ neg_j_times_tau D.L y *ᵥ T *ᵥ x =
      d * N ^ 2 * -(ad D.L ℝ (left_mult_conjugation D.L y *ᵥ x) * ad D.L ℝ x * p).trace := fun x m => by
    rw [q_bracket_bound, hT, mulVec_mulVec, abs_le_one_cases.eq, ← mulVec_mulVec, E.span_implies (l m), mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, smul_mul_smul_comm,
      smul_mul_assoc, trace_smul, smul_eq_mul]
    ring
  refine ⟨t1, fun c z => P.nd _ (P.mem c) fun x m => ?_, matrix_bilinear_form_injective fun a b => ?_, fun μ x x0 k => ?_⟩
  · have k := g _ (P.mem c)
    rw [mulVec_mulVec c T, t2, z, mulVec_zero, dotProduct_zero] at k
    replace k := (trace_bound_for_ad_product h s ii _).2 (neg_eq_zero.1 ((mul_eq_zero.1 k.symm).resolve_left (mul_ne_zero d0 (pow_ne_zero 2 triangular_action_conditions))))
    refine (toBilin'_apply' _ _ _).symm.trans ((real_span_le_iff (W := LinearMap.ker (toBilin' (transpose_relation D.L ℝ) (p *ᵥ c)))).2
      (fun v a => ?_) m)
    rw [← pf] at a
    induction a using Submodule.span_induction with
    | mem v a =>
      obtain ⟨a, a1, b, -, rfl⟩ := a
      refine (toBilin'_apply' _ _ _).trans (neg_eq_zero.1 ?_)
      rw [← ad_real_mulVec_coe, ← ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, ← one_smul ℝ (int_to_rat_coe a), ← P.span_implies (coe_mem_real_span a1), mulVec_mulVec, k, zero_mulVec, neg_zero,
        zero_dotProduct]
    | zero => exact (show int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero).symm ▸ zero_mem _
    | add v w _ _ a b => exact (coe_add_2 v w).symm ▸ add_mem a b
    | smul r w _ a => exact (show int_to_rat_coe (r • w) = (r : ℝ) • int_to_rat_coe w from funext fun i => Rat.cast_mul _ _).symm ▸
        Submodule.smul_mem _ _ a
  · have k : ∀ a, ad D.L ℝ (e *ᵥ left_mult_conjugation D.L y *ᵥ a) = left_mult_conjugation D.L y * ad D.L ℝ (e *ᵥ a) * left_mult_conjugation D.L y := fun a => by
      rw [mulVec_mulVec, abs_le_one_cases.eq, ← mulVec_mulVec, (left_mult_matrix_is_invertible h.1).ad_linear_expansion (left_mult_involution h.1)]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, q_bracket_bound a, neg_j_times_tau, neg_mulVec, dotProduct_neg,
      ← mulVec_mulVec, dot_product_symmetry, hT, hT, k, k, mul_assoc (_ * ad D.L ℝ (e *ᵥ a)), mul_assoc (_ * ad D.L ℝ (e *ᵥ a)),
      trace_mul_comm (_ * ad D.L ℝ (e *ᵥ a)) (_ * _ * _), mul_assoc _ p, (c2.mul_right (c1 a)).eq]
    simp only [mul_assoc]
  obtain rfl | mu_is_nonzero := eq_or_ne μ 0
  · rw [abs_zero]; positivity
  have a := g x (((real_span_lie V).smul_mem_iff mu_is_nonzero).1 (by rw [← k, ← t1, ← mulVec_mulVec]; exact P.mem _))
  have b := (trace_bound_for_ad_product h s ii x).1
  have c := (trace_bound_for_ad_product h (r := 1 - p) (by rw [transpose_sub, transpose_one, sub_mul, mul_sub, s, one_mul, mul_one])
    (by rw [sub_mul, mul_sub p, ii, one_mul, mul_one, sub_self, sub_zero]) x).1
  have o := (posDef_simultaneous_diagonalization_lie h).dotProduct_mulVec_pos x0
  rw [mul_sub, mul_one, trace_sub, ← ad_trace_bilinear_form, ← neg_eq_iff_eq_neg.2 (q_bracket_bound x x)] at c
  rw [star_trivial] at o
  rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at a
  refine le_of_mul_le_mul_right ?_ o
  rw [← abs_of_pos o, ← abs_mul, a, abs_of_pos o, abs_mul, abs_mul, abs_pow, sq_abs, abs_of_nonneg (neg_nonneg.2 b)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem witt_ideal : lie_ideal_nerette_bound := by
  intro D
  refine ⟨((transpose_relation D.L ℤ).det.natAbs + 3) * D.n, fun U V y N C_r2_times_combined_plus_T_pow O_leq_V_subring le id pf bounded_of_succ => ?_⟩
  obtain ⟨v, predicate_from_base_condition⟩ := transfer_structure_congruence.existence_of_v_under_D bounded_of_succ
  obtain ⟨M, w, nat_poly_bound_growth_bound_predicates⟩ := existence_of_nonsingular_matrix O_leq_V_subring
  have M0 : (M : ℝ) ≠ 0 := (transfer_structure_congruence.bounded_approximation_properties.zeta_eval_pair nat_poly_bound_growth_bound_predicates).ne'
  have E : good_pair_structure_good_pair_approximation D (real_span_lie U) N (int_to_real_matrix_map v) := ⟨transfer_structure_congruence.bounded_approximation_properties.poly_q_is predicate_from_base_condition, fun a _ m => transfer_structure_congruence.bounded_approximation_properties.p_ne_two_jet_integral_uniqueness predicate_from_base_condition a m, nondegenerate_on_span C_r2_times_combined_plus_T_pow⟩
  have P0 : good_pair_structure_good_pair_approximation D (real_span_lie V) M (int_to_real_matrix_map w) := ⟨transfer_structure_congruence.bounded_approximation_properties.poly_q_is nat_poly_bound_growth_bound_predicates, fun a _ m => transfer_structure_congruence.bounded_approximation_properties.p_ne_two_jet_integral_uniqueness nat_poly_bound_growth_bound_predicates a m, nondegenerate_on_span O_leq_V_subring⟩
  have P : good_pair_structure_good_pair_approximation D (real_span_lie V) 1 ((M : ℝ)⁻¹ • int_to_real_matrix_map w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.weight_equiv_negation a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have scaling_factor_existence : ∀ S : sq_matrix D.n ℤ, (int_to_real_matrix_map S * ((M : ℝ)⁻¹ • int_to_real_matrix_map w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (transfer_structure_congruence.bounded_approximation_properties.trace_int_cast_commutes _)
  generalize (M : ℝ)⁻¹ • int_to_real_matrix_map w = p at P scaling_factor_existence
  replace id : ∀ x ∈ real_span_lie U, ∀ z ∈ real_span_lie V, ad D.L ℝ x *ᵥ z ∈ real_span_lie V := ad_real_span_pair_closure fun x a z b => coe_mem_real_span (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : sq_matrix D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (int_to_real_matrix_map v *ᵥ a) * ad D.L ℝ (int_to_real_matrix_map v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ (int_to_real_matrix_map v).mulVecLin) (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ (int_to_real_matrix_map v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (int_to_real_matrix_map v *ᵥ Pi.single i 1) = int_to_real_matrix_map (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [ad_cast_compat]
      exact congrArg _ (funext fun j => by simp [int_to_rat_coe, cast_vec_int_to_rat])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (int_to_real_matrix_map v *ᵥ Pi.single i 1) * ad D.L ℝ (int_to_real_matrix_map v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.span_implies, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (matrix_quadratic_form_bounds.rational_to_real_matrix_lie_algebra.integer_trace_rational _ p _ c (scaling_factor_existence _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have val_D_L : int_to_real_matrix_map (transpose_relation D.L ℤ) = transpose_relation D.L ℝ := rfl
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := index_type_constructor C_r2_times_combined_plus_T_pow O_leq_V_subring le id pf (T := int_to_real_matrix_map ((transpose_relation D.L ℤ).adjugate * of g)) (d := (transpose_relation D.L ℤ).det)
    (transfer_structure_congruence.bounded_approximation_properties.zeta_eval_pair predicate_from_base_condition).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (M_nonsingular D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← val_D_L, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show int_to_real_matrix_map (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (transpose_relation D.L ℤ).adjugate * of g = T, (transpose_relation D.L ℤ).det = d at t1 t2 sum_bounded_by_next_growth opaque_implication_3 ⊢
  have k_leq_R_bound : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, shift_two⟩ := matrix_quadratic_form_bounds.rational_to_real_matrix_lie_algebra.integer_matrix_annihilating_polynomial T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans k_leq_R_bound))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (matrix_quadratic_form_bounds.rational_to_real_matrix_lie_algebra.span_covers_top _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := q_selfadjoint_factorization (posDef_simultaneous_diagonalization_lie (connectedComponentIn_subset _ _ C_r2_times_combined_plus_T_pow.1)) sum_bounded_by_next_growth
      have g_inverse_lipschitz := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have eventually_property_c_at_top := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (int_to_real_matrix_map T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at eventually_property_c_at_top
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, g_inverse_lipschitz, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at eventually_property_c_at_top
      rw [← mul_right_cancel₀ hi eventually_property_c_at_top, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (opaque_implication_3 _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, g_inverse_lipschitz, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, g_inverse_lipschitz, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have implies_four_properties : ∀ k c, int_to_real_matrix_map T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (int_to_real_matrix_map T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, coe_mem_real_span_iff.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [mul_integral_extension_automorphism_2, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.weight_equiv_negation (int_to_rat_coe (cast_vec_int_to_rat (((N' : ℤ) • (1 : sq_matrix D.n ℤ) - T * S) *ᵥ a))) _ (coe_mem_real_span m)
    rw [implies_four_properties k _ (by rw [mul_integral_extension_automorphism_2, mulVec_mulVec, ← map_pow, ← map_mul, shift_two, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      bounded_lattice_approximation.dot_prod_coe_commute, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [cast_vec_int_to_rat])).trans (Rat.cast_eq_zero.1 e.symm)

end almost_complex_lattice_automorphic.H.eigenvalue_submodule_operator_bound
