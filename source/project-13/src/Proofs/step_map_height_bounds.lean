import Proofs.degree_defect_height_bound
import Proofs.matrix_submodule_transform
import Proofs.coprime_matrix_submodule

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace step_map_height_bounds
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation matrix_step_filtration_foundations entropy_decomposition_determinant.euclidean_step_telescoping_bounds

variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem lattice_map_bot_is_bot : A.B.map_stab ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (shifted_submodule_shift.eq_of_le_same_volume shifted_submodule_shift.bot_is_linear_with_zero (A.B.approx_dual_basis ℓ ⊥).1 bot_le
    (by rw [(A.B.approx_dual_basis ℓ ⊥).2, shifted_submodule_shift.bottom_submodule_card_is_zero, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation])).symm

theorem basis_map_commutes_with_matrix_change [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.map_stab ℓ (S.map (matrix_map_int_to_ring A.F t)) = (A.B.map_stab ℓ S).map t := by
  refine le_antisymm ?_ (matrix_submodule_truncation_bounds.op_commutes_with_map A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      matrix_map_int_to_ring A.F (a * b) = matrix_map_int_to_ring A.F a * matrix_map_int_to_ring A.F b :=
          fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : matrix_map_int_to_ring A.F s * matrix_map_int_to_ring A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matrix_map_int_to_ring A.F t * matrix_map_int_to_ring A.F s = matrix_map_int_to_ring A.F (1 - t * s) := by
    rw [← mul,
      ← show matrix_map_int_to_ring A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [sub_map_decomposition h', sub_map_decomposition h, A.B.index_map_matrix, e, ← top_inf_eq (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T _ ⊥), A.B.index_map_matrix,
      lattice_map_bot_is_bot]
  exact inf_le_inf_right _ inf_le_right

theorem step_bound_inequality_step_map_height_bounds {z : A.M.F} (hz : A.finite_step_range_condition z) (q : ℕ) (R j : ℝ) :
    (A.prime_subgroup ℓ).T.power_2 (j * q) (A.B.map_stab ℓ (z.step (R - j))) ≤
      (A.prime_subgroup ℓ).T.power_2 (R * q) ((A.prime_subgroup ℓ).step_function_map ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.map_stab ℓ S ∈ (A.prime_subgroup ℓ).T.C Unit := fun S => (A.B.approx_dual_basis ℓ S).1.1
  have lub := ((A.prime_subgroup ℓ).range_finite_x _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, power_additive_equiv _ _ (mem _),
    shift_le_iff _ ((A.prime_subgroup ℓ).T.power_in_span _ _ (mem _)) ((A.prime_subgroup ℓ).T.pointwise_bound _ ((A.prime_subgroup ℓ).step_function_map _).pt.2)]
  refine le_trans ((shift_le_iff _ (mem _) (mem _)).2 ((A.B.map_stab ℓ).mono step)) ?_
  rwa [A.B.uniform_avg_eq]

theorem step_map_padic_bound {z : A.M.F} (hz : A.finite_step_range_condition z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.map_stab ℓ (singletons_iInf fun j : Fin e => z.step (R - j))).map (pair_to_monomial_matrix (u, u') e) ≤
      (A.prime_subgroup ℓ).T.power_2 (R * padicValInt ℓ u) ((A.prime_subgroup ℓ).step_function_map ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine single_col_in_submodule (i := ()) fun j => submodule_scalar_mul_closure (a := u ^ (j : ℕ)) (step_bound_inequality_step_map_height_bounds A ℓ hz _ R j ?_) _
  rw [matrix_submodule_truncation_bounds.lattice_map_diag] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.map_stab ℓ (z.step (R - j))).1 :=
    sub_comap_pi_mem_iff.1 (submodule_inf_mem_iff_submodule_lattice_operations_3.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.B.cross_rel ℓ _ (A.B.approx_dual_basis ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact submodule_map_smul_matrix_membership coord _

variable {A} {k : ℕ} (E : A.B.bounded_matrix_family k) {p : ℤ × ℤ}

theorem linear_form_nonzero_at_good_point (hp : E.twisted_all_steps_in_complement ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) :
    linear_form_eval_degree_bound_main_theorems E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((linear_form_eval_degree_bound_main_theorems E v p : ℤ) : A.F) = E.linear_2 v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [linear_form_eval_degree_bound_main_theorems, matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, E.cast, matrix_map_int_to_ring]
    rw [← cast, h, Int.cast_zero])

theorem step_map_height_bound_with_vanishing (hp : E.twisted_all_steps_in_complement ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.map_stab ℓ (E.atom_collection e)).map (pair_to_monomial_matrix p e) ≤ (A.prime_subgroup ℓ).T.power_2 (E.R v * padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p))
      ((A.prime_subgroup ℓ).step_function_map ((padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.atom_collection e ≤
      (singletons_iInf fun j : Fin e => (E.z v).step (E.R v - j)).map (matrix_map_int_to_ring A.F (matrix_to_companion_matrix (E.degree_shifted_map v) e)) := by
    rw [show matrix_map_int_to_ring A.F (matrix_to_companion_matrix (E.degree_shifted_map v) e) = matrix_to_companion_matrix (matrix_map_int_to_ring A.F (E.degree_shifted_map v)) e from
      charpoly_map_commute (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (sub_map_mono _ ((A.B.map_stab ℓ).mono le)).trans ?_
  rw [basis_map_commutes_with_matrix_change A ℓ (adjugate_matrix_product_is_identity (E.one v) e), sub_map_map, matrix_map_vec_mul]
  exact step_map_padic_bound A ℓ (E.fin v) (linear_form_nonzero_at_good_point E hp v) _ _ e

variable (A)

theorem main_inequality_padic {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S)
    {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.map_stab ℓ S).map t ≤ (A.prime_subgroup ℓ).T.power_2 ϑ n.pt.1) :
    ϑ * finite_strict_complete_distance.log_cubed_bound (S.map (matrix_map_int_to_ring A.F t)) - A.B.prime_eval_at_point ℓ (S.map (matrix_map_int_to_ring A.F t)) n ≤
        (A.B.local_relation_at_prime ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.approx_dual_basis ℓ (S.map (matrix_map_int_to_ring A.F t))
  have low := limit_upper_bound_shift_lift_convexity (φ := 0) pure (eval_of_le_member_in_le ϑ n.pt.2) (h.trans_eq (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _).symm)
    (by rw [neg_zero, shift_zero_eq_id_shift_lift_convexity pure.1]; exact matrix_submodule_truncation_bounds.op_commutes_with_map A ℓ t S)
    (matrix_submodule_truncation_bounds.bilinear_pairing_finite A ℓ (A.dg.summable t S hS))
  have shift := limit_shift_by_phi pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, top_index, (A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric (matrix_submodule_truncation_bounds.op_commutes_with_map A ℓ t S), ENNReal.toReal_zero] at low
  rw [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime]
  linarith

end step_map_height_bounds

open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation step_map_height_bounds in
theorem local_height_inequality_holds : step_map_height_bounds := by
  intro A k E ℓ p v e hp
  refine main_inequality_padic A ℓ (matrix_submodule_truncation_bounds.to_property_of_E E e) ((step_map_height_bound_with_vanishing ℓ E hp v e).trans_eq ?_)
  rw [theory_with_continuous_lub.via_negation, ← power_additive_equiv _ _ ((A.prime_subgroup ℓ).T.pointwise_bound _ ((A.prime_subgroup ℓ).step_function_map _).pt.2), step_function_structure_entropy_decomposition_determinant.mass_smul,
      NNReal.coe_natCast]
  congr 1
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
