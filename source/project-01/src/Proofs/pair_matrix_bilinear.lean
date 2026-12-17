import Proofs.matrix_ring_hom_properties

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def term_app {R : Type} [CommRing R] (P : Matrix (ι × ι) (ι × ι) R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun x := of fun i j => (P *ᵥ element_family_pullback_morphism x) (i, j)
  map_add' x y := by
    ext i j
    exact congrFun (mulVec_add P (element_family_pullback_morphism x) (element_family_pullback_morphism y)) (i, j)
  map_smul' c x := by
    ext i j
    exact congrFun (mulVec_smul P c (element_family_pullback_morphism x)) (i, j)

omit [DecidableEq ι] in
theorem pair_matrix_rational_compat (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : element_family_pullback_morphism (rational_to_real_matrix (term_app P x)) = rational_to_real_matrix P *ᵥ element_family_pullback_morphism (rational_to_real_matrix x) := by
  ext p
  simp [element_family_pullback_morphism, rational_to_real_matrix, term_app, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem pair_matrix_int_reduction (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) : int_matrix_to_rat_bilinear_form_shift_operator (term_app P x) = term_app (int_matrix_to_rat_bilinear_form_shift_operator P) (int_matrix_to_rat_bilinear_form_shift_operator x) := by
  ext i j
  simp [element_family_pullback_morphism, int_matrix_to_rat_bilinear_form_shift_operator, term_app, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem vec_mat_smul_left (c : ℚ) (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : term_app (c • P) x = c • term_app P x := by
  ext i j
  exact congrFun (smul_mulVec c P (element_family_pullback_morphism x)) (i, j)

omit [DecidableEq ι] in
theorem rational_matrix_integer_clearing_bilinear_form_shift_operator (x : Matrix ι ι ℚ) : ∃ (e : ℕ) (z : Matrix ι ι ℤ), 0 < e ∧ (e : ℚ) • x = int_matrix_to_rat_bilinear_form_shift_operator z := by
  classical
  have h : ∀ i j, ∃ z : ℤ, ((∏ p : ι × ι, (x p.1 p.2).den : ℕ) : ℚ) * x i j = z := fun i j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun p : ι × ι => (x p.1 p.2).den) (Finset.mem_univ (i, j))
    refine ⟨m * (x i j).num, ?_⟩
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose z hz using h
  exact ⟨_, of z, Finset.prod_pos fun p _ => Rat.den_pos _, Matrix.ext hz⟩

def trace_ball {R : Type} (P : Matrix (ι × ι) (ι × ι) R) (j' j : ι) : Matrix ι ι R := of fun i' i => P (i', j') (i, j)

omit [DecidableEq ι] in
theorem pair_matrix_entry_formula (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) (i' j' : ι) :
    term_app P x i' j' = ∑ j, (trace_ball P j' j * x) i' j := by
  simp only [term_app, trace_ball, element_family_pullback_morphism, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk,
    of_apply]
  exact Finset.sum_comm

theorem commutant_slice_commutes {J : Matrix ι ι ℝ} {P : Matrix (ι × ι) (ι × ι) ℝ} (h : mollified_bound J * P = P * mollified_bound J) (j' j : ι) :
    J * trace_ball P j' j = trace_ball P j' j * J := by
  ext i' i
  simpa [mollified_bound, trace_ball, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type] using congrFun (congrFun h (i', j')) (i, j)

theorem bounded_rational_projection_from_linear_map (complex_sum_le : symmetric_maps_and_von_mangoldt_structure) (r1 : good_pair_condition_algebraic_independence_heights_3) (e1 : weighted_finsupp_sum_def) : weight_decomposition_proximity := by
  intro ι _ _
  obtain ⟨c, e1⟩ := e1 (ι × ι)
  refine ⟨c, fun E J X C map_aeval_2 hE zero_not_in_domain_I left_kernel_of_one_minus_eps env => ?_⟩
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

end bilinear_form_shift_operator
