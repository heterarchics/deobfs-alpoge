import Proofs.matrix_ring_hom_properties

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cauchy_approximation {R : Type} [CommRing R] (P : Matrix (ι × ι) (ι × ι) R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun x := of fun i j => (P *ᵥ orbit_embedding x) (i, j)
  map_add' x y := by
    ext i j
    exact congrFun (mulVec_add P (orbit_embedding x) (orbit_embedding y)) (i, j)
  map_smul' c x := by
    ext i j
    exact congrFun (mulVec_smul P c (orbit_embedding x)) (i, j)

omit [DecidableEq ι] in
theorem pair_matrix_rational_compat (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : orbit_embedding (map_to_real_x (cauchy_approximation P x)) = map_to_real_x P *ᵥ orbit_embedding (map_to_real_x x) := by
  ext p
  simp [orbit_embedding, map_to_real_x, cauchy_approximation, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem pair_matrix_int_reduction (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) : map_int_to_rat (cauchy_approximation P x) = cauchy_approximation (map_int_to_rat P) (map_int_to_rat x) := by
  ext i j
  simp [orbit_embedding, map_int_to_rat, cauchy_approximation, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem subst_scaling (c : ℚ) (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : cauchy_approximation (c • P) x = c • cauchy_approximation P x := by
  ext i j
  exact congrFun (smul_mulVec c P (orbit_embedding x)) (i, j)

omit [DecidableEq ι] in
theorem rational_finite_set_common_denominator (x : Matrix ι ι ℚ) : ∃ (e : ℕ) (z : Matrix ι ι ℤ), 0 < e ∧ (e : ℚ) • x = map_int_to_rat z := by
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

def reindex_family_via_equiv_structure_transfer_via_reindexing {R : Type} (P : Matrix (ι × ι) (ι × ι) R) (j' j : ι) : Matrix ι ι R := of fun i' i => P (i', j') (i, j)

omit [DecidableEq ι] in
theorem pair_matrix_entry_formula (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) (i' j' : ι) :
    cauchy_approximation P x i' j' = ∑ j, (reindex_family_via_equiv_structure_transfer_via_reindexing P j' j * x) i' j := by
  simp only [cauchy_approximation, reindex_family_via_equiv_structure_transfer_via_reindexing, orbit_embedding, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk,
    of_apply]
  exact Finset.sum_comm

theorem commutant_slice_commutes {J : Matrix ι ι ℝ} {P : Matrix (ι × ι) (ι × ι) ℝ} (h : extract_witness_from_existential_bounded_field_degree_framework J * P = P * extract_witness_from_existential_bounded_field_degree_framework J) (j' j : ι) :
    J * reindex_family_via_equiv_structure_transfer_via_reindexing P j' j = reindex_family_via_equiv_structure_transfer_via_reindexing P j' j * J := by
  ext i' i
  simpa [extract_witness_from_existential_bounded_field_degree_framework, reindex_family_via_equiv_structure_transfer_via_reindexing, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type] using congrFun (congrFun h (i', j')) (i, j)

theorem eventually_property_c_at_top (complex_sum_bounded_by : symmetric_maps_and_von_mangoldt_structure) (r1 : bad_reduction_condition) (e1 : A_succ2_E1) : weight_decomposition_proximity := by
  intro ι _ _
  obtain ⟨c, e1⟩ := e1 (ι × ι)
  refine ⟨c, fun E J X C to_mvpolynomial hE schwarz_form_and_metric_smoothness left_kernel_of_one_minus_eps env => ?_⟩
  obtain ⟨W, ⟨⟨w_of_EE_identity, w_of_WEx_identity, -⟩, -⟩, h_finset_exists⟩ := env.least
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := e1 _ _ W X ((complex_sum_bounded_by ι E J 0).2.1 to_mvpolynomial) ((complex_sum_bounded_by ι E J 0).2.2.1 hE) (fun p q => by
    rw [extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply]
    split_ifs
    exacts [left_kernel_of_one_minus_eps _ _, abs_zero.trans_le schwarz_form_and_metric_smoothness]) w_of_EE_identity w_of_WEx_identity
  obtain ⟨e, Q, e0, hQ⟩ := rational_finite_set_common_denominator P
  have fix : ∀ x ∈ C, cauchy_approximation P x = x := fun x hx => division_uniqueness_mod_q (Matrix.ext fun i j =>
    congrFun ((pair_matrix_rational_compat P x).trans (p2 _ ((h_finset_exists _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • cauchy_approximation P (map_int_to_rat z) = map_int_to_rat (cauchy_approximation Q z) := fun z => by rw [pair_matrix_int_reduction, ← hQ, subst_scaling]
  refine ⟨cauchy_approximation P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((h_finset_exists _).1 (pair_matrix_rational_compat P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := two_pow_le_ack_three (orbit_embedding (map_to_real_x x)) (orbit_embedding (map_to_real_x y))
    rw [← pair_matrix_rational_compat, ← pair_matrix_rational_compat, bilinear_form_trace_identity_bilinear_form_shift_operator complex_sum_bounded_by, bilinear_form_trace_identity_bilinear_form_shift_operator complex_sum_bounded_by] at this
    exact_mod_cast this
  · convert ad_H_is_diagonalizable (a, b) (i, j)
    simp [cauchy_approximation, orbit_embedding, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : extract_witness_from_existential_bounded_field_degree_framework J * map_to_real_x (map_int_to_rat Q) = map_to_real_x (map_int_to_rat Q) * extract_witness_from_existential_bounded_field_degree_framework J := by
      have : map_to_real_x (map_int_to_rat Q) = (e : ℝ) • map_to_real_x P := by
        rw [← hQ]
        ext p q
        simp [map_to_real_x]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show extract_witness_from_existential_bounded_field_degree_framework J * map_to_real_x P = _ from pow_four_le_two_pow]
    have q_bracket_bound : cauchy_approximation Q 1 = (e : ℤ) • 1 := norm_injective (by rw [← int, coe_int_smul_compat, norm_one_integral_extension_automorphism, fix 1 C.one_mem, Int.cast_natCast])
    have dvd_map : ∀ i j, (e : ℤ) * N ∣ (cauchy_approximation Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * reindex_family_via_equiv_structure_transfer_via_reindexing Q j l) i l := by
        rw [show (e : ℤ) • u = u * cauchy_approximation Q 1 by rw [q_bracket_bound, Matrix.mul_smul, mul_one], mul_apply]
        simp only [pair_matrix_entry_formula, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, pair_matrix_entry_formula, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (reindex_family_via_equiv_structure_transfer_via_reindexing Q j l) (commutant_slice_commutes c1 j l) i l)
    choose m hm using dvd_map
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← coe_int_smul_compat]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

end bilinear_form_shift_operator
