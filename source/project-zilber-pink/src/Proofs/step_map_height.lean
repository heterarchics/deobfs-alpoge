import Proofs.degree_height_telescoping
import Proofs.matrix_submodule_map_properties
import Proofs.coprime_matrix_submodule

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace step_map_height_bounds
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub ring_like_structure_on_relation matrix_step_filtration_foundations entropy_decomposition_determinant.euclidean_step_telescoping_bounds

variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem lattice_map_bot_is_bot : A.B.conjugate_tau ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (eigenvalue_scaling_condition_p_adic_valuation_galois_2.equal_measure_and_leq_implies_eq eigenvalue_scaling_condition_p_adic_valuation_galois_2.bottom_is_valid (A.B.approx_dual_basis ℓ ⊥).1 bot_le
    (by rw [(A.B.approx_dual_basis ℓ ⊥).2, eigenvalue_scaling_condition_p_adic_valuation_galois_2.bot_val_is_zero, finite_strict_complete_distance.rank_bot_zero])).symm

theorem step_map_matrix_commute [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring A.F t)) = (A.B.conjugate_tau ℓ S).map t := by
  refine le_antisymm ?_ (padic_valuation_bound_per_level.op_commutes_with A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      matrix_map_int_to_ring A.F (a * b) = matrix_map_int_to_ring A.F a * matrix_map_int_to_ring A.F b := fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : matrix_map_int_to_ring A.F s * matrix_map_int_to_ring A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matrix_map_int_to_ring A.F t * matrix_map_int_to_ring A.F s = matrix_map_int_to_ring A.F (1 - t * s) := by
    rw [← mul,
      ← show matrix_map_int_to_ring A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [sub_map_complement_decomposition h', sub_map_complement_decomposition h, A.B.image_intersection, e, ← top_inf_eq (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 _ ⊥), A.B.image_intersection, lattice_map_bot_is_bot]
  exact inf_le_inf_right _ inf_le_right

theorem step_scaled_bound {z : A.M.F} (hz : A.finite_step_range_condition z) (q : ℕ) (R j : ℝ) :
    (A.filter_add_step ℓ).T.nat_poly_bound_growth_bound_predicates (j * q) (A.B.conjugate_tau ℓ (z.step (R - j))) ≤
      (A.filter_add_step ℓ).T.nat_poly_bound_growth_bound_predicates (R * q) ((A.filter_add_step ℓ).step_function_map ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.conjugate_tau ℓ S ∈ (A.filter_add_step ℓ).T.C Unit := fun S => (A.B.approx_dual_basis ℓ S).1.1
  have lub := ((A.filter_add_step ℓ).range_finite_2 _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, add_apply_2 _ _ (mem _),
    strict_mono_iff _ ((A.filter_add_step ℓ).T.power_in_span _ _ (mem _)) ((A.filter_add_step ℓ).T.pointwise_bound _ ((A.filter_add_step ℓ).step_function_map _).pt.2)]
  refine le_trans ((strict_mono_iff _ (mem _) (mem _)).2 ((A.B.conjugate_tau ℓ).mono step)) ?_
  rwa [A.B.uniform_avg_eq]

theorem map_step_bound {z : A.M.F} (hz : A.finite_step_range_condition z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.conjugate_tau ℓ (singletons_iInf fun j : Fin e => z.step (R - j))).map (row_vector_from_pair (u, u') e) ≤
      (A.filter_add_step ℓ).T.nat_poly_bound_growth_bound_predicates (R * padicValInt ℓ u) ((A.filter_add_step ℓ).step_function_map ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine group_action_preserves_subset (i := ()) fun j => smul_mul_stays_in_submodule (a := u ^ (j : ℕ)) (step_scaled_bound A ℓ hz _ R j ?_) _
  rw [padic_valuation_bound_per_level.eq_inf_indicator] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.conjugate_tau ℓ (z.step (R - j))).1 :=
    sub_map_pi_iff.1 (submodule_inf_mem_iff_submodule_lattice_operations_4.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.B.cross_rel ℓ _ (A.B.approx_dual_basis ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact smul_mem_map_of_mem coord _

variable {A} {k : ℕ} (E : A.B.bounded_matrix_family k) {p : ℤ × ℤ}

theorem nonvanishing_of_coordinate (hp : E.bounded_prime_predicate ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) : linear_form_eval_degree_bound_main_theorems E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((linear_form_eval_degree_bound_main_theorems E v p : ℤ) : A.F) = E.linear_combination_of_evaluations v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [linear_form_eval_degree_bound_main_theorems, matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, E.cast, matrix_map_int_to_ring]
    rw [← cast, h, Int.cast_zero])

theorem map_energy_bound (hp : E.bounded_prime_predicate ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.conjugate_tau ℓ (E.atom_collection e)).map (row_vector_from_pair p e) ≤ (A.filter_add_step ℓ).T.nat_poly_bound_growth_bound_predicates (E.R v * padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p))
      ((A.filter_add_step ℓ).step_function_map ((padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.atom_collection e ≤
      (singletons_iInf fun j : Fin e => (E.z v).step (E.R v - j)).map (matrix_map_int_to_ring A.F (left_J_negation (E.parameterized_level_map v) e)) := by
    rw [show matrix_map_int_to_ring A.F (left_J_negation (E.parameterized_level_map v) e) = left_J_negation (matrix_map_int_to_ring A.F (E.parameterized_level_map v)) e from
      matrix_fn_commutes_with_map (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (sub_map_mono _ ((A.B.conjugate_tau ℓ).mono le)).trans ?_
  rw [step_map_matrix_commute A ℓ (adjugate_matrix_product_is_identity (E.one v) e), sub_map_map_comp, matrix_map_vec_mul]
  exact map_step_bound A ℓ (E.fin v) (nonvanishing_of_coordinate E hp v) _ _ e

variable (A)

theorem matrix_height_inequality {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.conjugate_tau ℓ S).map t ≤ (A.filter_add_step ℓ).T.nat_poly_bound_growth_bound_predicates ϑ n.pt.1) :
    ϑ * finite_strict_complete_distance.theta_log_map (S.map (matrix_map_int_to_ring A.F t)) - A.B.prime_eval_at_point ℓ (S.map (matrix_map_int_to_ring A.F t)) n ≤ (A.B.local_relation_at_prime ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.approx_dual_basis ℓ (S.map (matrix_map_int_to_ring A.F t))
  have low := height_bound_by_scaled_divisor (φ := 0) pure (eval_of_le_member_in_le ϑ n.pt.2) (h.trans_eq (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id _).symm)
    (by rw [neg_zero, shift_zero_eq_id_shift_lift_convexity pure.1]; exact padic_valuation_bound_per_level.op_commutes_with A ℓ t S)
    (padic_valuation_bound_per_level.bilinear_pairing_finite A ℓ (A.dg.summable t S hS))
  have shift := height_shift_by_scaling pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, property_R_monotone_with_params, (A.filter_add_step ℓ).T.rel_zero_of_le (padic_valuation_bound_per_level.op_commutes_with A ℓ t S), ENNReal.toReal_zero] at low
  rw [structure_tate_data.prime_eval_at_point, structure_tate_data.local_relation_at_prime]
  linarith

end step_map_height_bounds

open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub ring_like_structure_on_relation step_map_height_bounds in
theorem main_box_theorem_degree_bound_main_theorems : step_map_height_bounds := by
  intro A k E ℓ p v e hp
  refine matrix_height_inequality A ℓ (padic_valuation_bound_per_level.field_element_membership E e) ((map_energy_bound ℓ E hp v e).trans_eq ?_)
  rw [theory_with_continuous_lub.g_first_coord_via_T, ← add_apply_2 _ _ ((A.filter_add_step ℓ).T.pointwise_bound _ ((A.filter_add_step ℓ).step_function_map _).pt.2), step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, NNReal.coe_natCast]
  congr 1
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
