import Proofs.diophantine_approximation_bound
import Proofs.bounded_exponentiation_dual
import Proofs.matrix_entry_projection_bounds
import Proofs.pair_matrix_bilinear
import Proofs.matrix_congruence_height

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem main_rational_projection_bound : rational_projection_bound := by
  refine fun ι _ _ R₀ hR hκ => ⟨Fintype.card ι ^ 3 + 2, approximation_growth_bounds.le_one_of_le_enum hR (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default), fun E J W X map_aeval_2 hE left_kernel_of_one_minus_eps r st => ?_⟩
  clear hκ hR
  obtain ⟨P, p1, p2⟩ := rational_projection_onto_submodule map_aeval_2 r st
  obtain ⟨f1, f2⟩ := map_aeval_2.eval_2
  have fix : ∀ x ∈ W, rational_to_real_matrix P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (map_aeval_2.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, sigma_ratio E x y = x ⬝ᵥ rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) *ᵥ y := fun x y => by
    rw [sigma_ratio]
    congr 2
  have sk : (rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E))ᵀ = -rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) := (congrArg (fun x => rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator x)) map_aeval_2.perm_congr_left_right).trans (map_neg (rat_matrix_to_real_matrix.comp int_matrix_to_rat_matrix_bilinear_form_shift_operator) E)
  have sq : rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) * rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) = -1 := by
    rw [← coe_matrix_mul, ← int_to_rat_matrix_mul, hE.1]
    exact (map_neg (rat_matrix_to_real_matrix.comp int_matrix_to_rat_matrix_bilinear_form_shift_operator) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) i j| ≤ 1 := fun i j => by
    simp only [rational_to_real_matrix, int_matrix_to_rat_bilinear_form_shift_operator, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * rational_to_real_matrix P = rational_to_real_matrix P * J ∧ ∀ i j, |rational_to_real_matrix P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) = e at *
  generalize rational_to_real_matrix P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have a_le_t_minus_invR_times_J_with_Q : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], a_le_t_minus_invR_times_J_with_Q, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have iterated_double_bound_ackermann_five : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← a_le_t_minus_invR_times_J_with_Q, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [iterated_double_bound_ackermann_five, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, iterated_double_bound_ackermann_five, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := matrix_product_entry_bound_bilinear_form_shift_operator (matrix_product_entry_bound_bilinear_form_shift_operator left_kernel_of_one_minus_eps b) (pos_semidef_entry_bound s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (matrix_product_entry_bound_bilinear_form_shift_operator b left_kernel_of_one_minus_eps l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, map_aeval_2.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have zero_not_in_domain_I := (abs_nonneg _).trans (left_kernel_of_one_minus_eps i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (nat_le_pow_of_two_le_bilinear_form_shift_operator (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

theorem trace_integrality_from_structure_preservation (P : dual_lattice_property) (complex_sum_le : symmetric_maps_and_von_mangoldt_structure) : main_theorem_implication_bounded_height_finiteness := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, box_power, P⟩ := P (ι × ι) _ (hR.E 1) (approximation_growth_bounds.lower_bound_on_T hR hκ)
  rw [approximation_growth_bounds.E_add_cancel] at box_power
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 3) hR (by have := approximation_growth_bounds.up (k := 3) box_power; have := approximation_growth_bounds.T_lower_bound_via_x 3 hκ; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default), ?_⟩
  clear box_power hκ hR
  intro E J θ k _ η X C 𝒪 N' T D hE zero_not_in_domain_I left_kernel_of_one_minus_eps env theta_nonvanishing_bound hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have eta_pos := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, h_finset_exists⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => element_family_pullback_morphism (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (complex_sum_le ι E J θ).2.2.2.1 T
    have ne : element_family_pullback_morphism (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (element_family_pullback_morphism (2 • 1)) W T' ((complex_sum_le ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨element_family_pullback_morphism a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N theta_nonvanishing_bound => by
        obtain ⟨u, curry_pair, hu⟩ := G σ hσ N theta_nonvanishing_bound
        refine ⟨_, (complex_sum_le ι E J θ).2.2.2.2.2 N σ u curry_pair, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((rationalization_mul_compat u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * int_matrix_to_rat_bilinear_form_shift_operator a).trace = z) →
        Dual (mollified_bound E) (𝒪.map φ) (element_family_pullback_morphism (rational_to_real_matrix w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = element_family_pullback_morphism (2 • a) from rfl, conj_rationalization_int_matrix, bilinear_form_trace_identity_bilinear_form_shift_operator complex_sum_le, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.map_aeval_2.pos (evaluate_over_D (element_family_pullback_morphism (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((element_family_pullback_morphism (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := matrix_norm_bound_bilinear_form_shift_operator complex_sum_le hE left_kernel_of_one_minus_eps
      have real_combined_power_bound := nat_le_pow_of_two_le_bilinear_form_shift_operator p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize squared_norm_vector (mollified_bound E) (mollified_bound J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right real_combined_power_bound (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 zero_not_in_domain_I, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) eta_pos, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((h_finset_exists _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((h_finset_exists _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [bilinear_form_trace_identity_bilinear_form_shift_operator complex_sum_le] at hz
      exact ⟨z, by exact_mod_cast hz⟩

theorem self_adjoint_projection_bound_bilinear_form_shift_operator_3 (complex_sum_le : symmetric_maps_and_von_mangoldt_structure) (r1 : good_pair_condition_algebraic_independence_heights_3) : self_adjoint_projection_bound_bilinear_form_shift_operator_2 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, box_power, e1⟩ := main_rational_projection_bound (ι × ι) _ (hR.E 1) (approximation_growth_bounds.lower_bound_on_T hR hκ)
  rw [approximation_growth_bounds.E_add_cancel] at box_power
  refine ⟨c, approximation_growth_bounds.up box_power, fun E J X C map_aeval_2 hE zero_not_in_domain_I left_kernel_of_one_minus_eps env => ?_⟩
  obtain ⟨W, ⟨⟨period_matrix_col0, period_matrix_col1, -⟩, -⟩, h_finset_exists⟩ := env.least
  obtain ⟨P, p1, p2, main_composite_result_height_bounds, primrec2_pair_fst, primrec2_const_second⟩ := e1 _ _ W X ((complex_sum_le ι E J 0).2.1 map_aeval_2) ((complex_sum_le ι E J 0).2.2.1 hE) (fun p q => by
    rw [mollified_bound, blockDiagonal_apply]
    split_ifs
    exacts [left_kernel_of_one_minus_eps _ _, abs_zero.trans_le zero_not_in_domain_I]) period_matrix_col0 period_matrix_col1
  obtain ⟨e, Q, e0, hQ⟩ := rational_matrix_integer_clearing_bilinear_form_shift_operator P
  have fix : ∀ x ∈ C, term_app P x = x := fun x hx => rat_to_real_matrix_injective_bilinear_form_shift_operator (Matrix.ext fun i j =>
    congrFun ((pair_matrix_rational_compat P x).trans (p2 _ ((h_finset_exists _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • term_app P (int_matrix_to_rat_bilinear_form_shift_operator z) = int_matrix_to_rat_bilinear_form_shift_operator (term_app Q z) := fun z => by rw [pair_matrix_int_reduction, ← hQ, vec_mat_smul_left]
  refine ⟨term_app P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((h_finset_exists _).1 (pair_matrix_rational_compat P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := main_composite_result_height_bounds (element_family_pullback_morphism (rational_to_real_matrix x)) (element_family_pullback_morphism (rational_to_real_matrix y))
    rw [← pair_matrix_rational_compat, ← pair_matrix_rational_compat, bilinear_form_trace_identity_bilinear_form_shift_operator complex_sum_le, bilinear_form_trace_identity_bilinear_form_shift_operator complex_sum_le] at this
    exact_mod_cast this
  · convert primrec2_const_second (a, b) (i, j)
    simp [term_app, element_family_pullback_morphism, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : mollified_bound J * rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator Q) = rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator Q) * mollified_bound J := by
      have : rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator Q) = (e : ℝ) • rational_to_real_matrix P := by
        rw [← hQ]
        ext p q
        simp [rational_to_real_matrix]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show mollified_bound J * rational_to_real_matrix P = _ from primrec2_pair_fst]
    have field_extension_valuation_closure : term_app Q 1 = (e : ℤ) • 1 := int_to_rat_matrix_injective (by rw [← int, int_to_rat_matrix_smul, int_to_rat_matrix_one, fix 1 C.one_mem, Int.cast_natCast])
    have adjugate_times_eval : ∀ i j, (e : ℤ) * N ∣ (term_app Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * trace_ball Q j l) i l := by
        rw [show (e : ℤ) • u = u * term_app Q 1 by rw [field_extension_valuation_closure, Matrix.mul_smul, mul_one], mul_apply]
        simp only [pair_matrix_entry_formula, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, pair_matrix_entry_formula, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (trace_ball Q j l) (commutant_slice_commutes c1 j l) i l)
    choose m hm using adjugate_times_eval
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← int_to_rat_matrix_smul]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

theorem lie_subalgebra_diophantine_bound_bilinear_form_shift_operator_3 (c0 : valuation_etale_compatibility) (term_one_x : submodule_diophantine_bound_bilinear_form_shift_operator) (total_scale : submodule_operations_bound) (s_eq_lam : approximation_growth_bounds.lie_algebra_divisibility_approximation_growth_bounds_2) (e2 : grid_pair) (phi_preserves_sum_condition : main_theorem_implication_bounded_height_finiteness) (bounded_rational_projection_from_linear_map : self_adjoint_projection_bound_bilinear_form_shift_operator_2) : lie_subalgebra_diophantine_bound_bilinear_form_shift_operator_2 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨a1, h_beta_le_iterate, term_one_x⟩ := term_one_x ι R₀ hR hκ
  obtain ⟨a2, beta_plus_one_le_iter, total_scale⟩ := total_scale ι R₀ hR hκ
  obtain ⟨c, h_beta_4, s_eq_lam⟩ := s_eq_lam ι R₀ hR hκ
  obtain ⟨a3, eval_rename_sum_exists, phi_preserves_sum_condition⟩ := phi_preserves_sum_condition ι R₀ hR hκ
  obtain ⟨a_le_t_minus_invR_times_J_with_Q, h_a_le_t, bounded_rational_projection_from_linear_map⟩ := bounded_rational_projection_from_linear_map ι R₀ hR hκ
  refine ⟨(a3 + a_le_t_minus_invR_times_J_with_Q + 2) * a2 + (c.factorial + (a3 + (a3 + a_le_t_minus_invR_times_J_with_Q + 2) * a1)) * c, approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 4) hR (by have := approximation_growth_bounds.up (k := 4) h_beta_4; have := approximation_growth_bounds.up (k := 4) h_beta_le_iterate; have := approximation_growth_bounds.up (k := 4) beta_plus_one_le_iter; have := approximation_growth_bounds.up (k := 4) h_a_le_t; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default), ?_⟩
  clear h_beta_4 h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists h_a_le_t hκ hR
  intro E J θ k _ η X 𝔫 q T D hE zero_not_in_domain_I left_kernel_of_one_minus_eps pf mt eval_composed_with_w_nonzero G
  obtain ⟨C, env⟩ := e2 ι E J T.map_aeval_2
  obtain ⟨pr, e, e0, m1, rho_inv_mul_eq_one, implication_chain_14, galois_division_valuation, transfer_integral_closure, galois_analytic_div⟩ := bounded_rational_projection_from_linear_map E J X C T.map_aeval_2 hE zero_not_in_domain_I left_kernel_of_one_minus_eps env
  have q0 := eval_composed_with_w_nonzero.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    setwise_intertwiner_property (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ commuting_intertwiner_property J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := phi_preserves_sum_condition E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE zero_not_in_domain_I left_kernel_of_one_minus_eps env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N theta_nonvanishing_bound => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, curry_pair, u1, primrec_snd_unpair⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.map_aeval_2.teichm_ller_lift curry_pair).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N theta_nonvanishing_bound).1 _ p curry_pair, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (ratio_le_sum_cross | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 ratio_le_sum_cross
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => equiv_conj_mul (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := primrec_snd_unpair y hy
        exact ⟨z, hz, equiv_conj_mul h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear phi_preserves_sum_condition bounded_rational_projection_from_linear_map G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • int_matrix_to_rat_bilinear_form_shift_operator l))ᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * int_matrix_to_rat_bilinear_form_shift_operator a).trace = z := fun l r linear_map_precompose_q hl => integer_trace_preserved_on_closure fun a ha => by
    have poly_f : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos linear_map_precompose_q q0).ne'
    have h_dvd_q : (r : ℤ) ∣ q := by exact_mod_cast linear_map_precompose_q
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (int_matrix_to_rat_bilinear_form_shift_operator a) = int_matrix_to_rat_bilinear_form_shift_operator b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := galois_analytic_div _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((h_dvd_q.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := transfer_integral_closure m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, int_to_rat_matrix_smul, int_to_rat_matrix_smul, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact h_dvd_q.mul_right _
    refine ⟨z, ?_⟩
    rw [implication_chain_14, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (int_matrix_to_rat_bilinear_form_shift_operator l)ᵀ = int_matrix_to_rat_bilinear_form_shift_operator lᵀ from rfl,
      ← int_to_rat_matrix_mul, ← int_to_rat_matrix_mul, int_to_rat_matrix_trace, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (int_matrix_to_rat_bilinear_form_shift_operator x * pr (int_matrix_to_rat_bilinear_form_shift_operator y)).trace = r * z := fun x r linear_map_precompose_q hx y => by
    have poly_f : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos linear_map_precompose_q q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r linear_map_precompose_q fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [implication_chain_14, rho_inv_mul_eq_one _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (int_matrix_to_rat_bilinear_form_shift_operator (-(x * E))ᵀ)ᵀ = int_matrix_to_rat_bilinear_form_shift_operator (-(x * E))ᵀᵀ from rfl, ← int_to_rat_matrix_mul, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have eta_pos := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have ideal_comap_inl : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 ideal_comap_inl hδ ⊢
  have gaussian_sum := main_theorem_dim_one (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + a_le_t_minus_invR_times_J_with_Q)) δ0 m1 rho_inv_mul_eq_one (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((galois_division_valuation i j a b).trans (pow_le_pow_left₀ (by linarith) ideal_comap_inl _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [single_id, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have indexed_family_pullback_along_sigma : ∀ n, (p ^ (a3 + a_le_t_minus_invR_times_J_with_Q) + 2) ^ n ≤ p ^ ((a3 + a_le_t_minus_invR_times_J_with_Q + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + a_le_t_minus_invR_times_J_with_Q) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, discriminant_of_z, hN⟩ := (term_one_x _ _ (by positivity) gaussian_sum).2 env.nd
  have theta_nonvanishing_bound := discriminant_of_z.1
  refine ⟨(total_scale _ (by positivity)).1 _ _ ((indexed_family_pullback_along_sigma a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, denominator_bound_transfer (U := 𝔫.toSubmodule) eval_composed_with_w_nonzero (by positivity)
      (s_eq_lam 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r linear_map_precompose_q x hx h i j => ?_), ?_⟩
  · rw [env.center_submodule]
    exact ((total_scale _ (by positivity)).2.2 _ ⊥ gaussian_sum fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := discriminant_of_z.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r linear_map_precompose_q h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, single_id, trace_single_mul, sub_eq_zero] at this
    rw [rho_inv_mul_eq_one _ hB, trace_mul_comm, ← this] at hz
    simp only [int_matrix_to_rat_bilinear_form_shift_operator, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (nat_le_pow_of_two_le_bilinear_form_shift_operator p2 _) (mul_le_mul hδ (hN.trans (indexed_family_pullback_along_sigma a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end bilinear_form_shift_operator
