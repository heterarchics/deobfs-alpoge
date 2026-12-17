module
public import Proofs.coprime_matrix_submodule
import Proofs.lattice_step_functions

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace euclidean_step_telescoping_bounds
open matroid_structure_entropy_decomposition_determinant_3 matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub ring_like_structure_on_relation
variable {A : matroid_structure_entropy_decomposition_determinant_3} (ℓ : Nat.Primes)

theorem step_scaled_bound {z : A.M.F} (hz : A.finite_step_range_condition z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (j * q) (A.conjugate_tau ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (R * q) ((A.pl ℓ).step_function_map ((q : ℝ≥0) • z)).pt.1 := by
  set P := A.pl ℓ
  set y : A.M.F := (q : ℝ≥0) • z
  rw [A.uniform_avg_eq]
  have hC : ∀ S, P.conjugate_tau S ∈ P.T.C Unit := fun S => (P.pure S).1
  obtain ⟨hle, hfin⟩ : z.step (R - j) ≤ y.step ((R - j) * q) ∧ (Set.range y.step).Finite := by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨by simp [y, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset], ((Set.finite_singleton ⊥).insert ⊤).subset ?_⟩
      rintro _ ⟨a, rfl⟩
      simp only [y, Nat.cast_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
      split_ifs <;> simp
    · have hs := step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (t := (q : ℝ≥0)) (by exact_mod_cast hq) z
      exact ⟨by rw [hs]; simp [hq], hz.1.subset fun _ ⟨a, h⟩ => ⟨a / q, (hs a).symm.trans h⟩⟩
  have h2 := (strict_mono_iff (R * q) (P.T.power_in_span _ _ (hC _)) (P.T.pointwise_bound Unit (P.step_function_map y).pt.2)).2
    (((strict_mono_iff _ (hC _) (hC _)).2 (P.conjugate_tau.monotone hle)).trans ((P.range_finite_2 y hfin).1 ⟨_, rfl⟩))
  rw [← add_apply_2 _ _ (hC _)] at h2
  convert h2 using 2
  ring

theorem map_step_bound {z : A.M.F} (hz : A.finite_step_range_condition z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.conjugate_tau ℓ (singletons_iInf fun j : Fin e => z.step (R - j))).map (row_vector_from_pair (u, u') e) ≤
      (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (R * padicValInt ℓ u) ((A.pl ℓ).step_function_map ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have house_pow_le_pow_house : ∀ n : ℕ, padicValInt ℓ (u ^ n) = n * padicValInt ℓ u := fun n => by
    have := Fact.mk ℓ.2
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  rw [matroid_structure_entropy_decomposition_determinant_3.eq_inf_indicator]
  rintro _ ⟨x, hx, rfl⟩
  refine euclidean_step_telescoping_bounds.group_action_preserves_subset (i := ()) fun j => euclidean_step_telescoping_bounds.smul_mul_stays_in_submodule (a := u ^ (j : ℕ)) ?_ _
  have hm := euclidean_step_telescoping_bounds.smul_mem_map_of_mem (N := A.conjugate_tau ℓ (z.step (R - j))) (x := fun _ => x j) (by
    simpa [multiplicative_action_instance, ite_smul, (A.pl ℓ).T.mod.one_smul, (A.pl ℓ).T.mod.zero_smul] using
      mem_preimage_iff_x.1 (submodule_inf_mem_iff_submodule_lattice_operations_4.1 hx j (Finset.mem_univ _))) (u ^ (j : ℕ))
  rw [A.cross_rel ℓ _ (A.approx_dual_basis ℓ _).1.1 _ (pow_ne_zero _ hu), house_pow_le_pow_house] at hm
  push_cast at hm
  exact Subtype.coe_le_coe.mpr (step_scaled_bound ℓ hz (padicValInt ℓ u) R j) hm

variable {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}

theorem map_energy_bound (hp : E.bounded_prime_predicate (imag_det_def p)) (v : Fin k) (e : ℕ) :
    (A.conjugate_tau ℓ (E.atom_collection e)).map (row_vector_from_pair p e) ≤ (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).step_function_map ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have hG : E.atom_collection e ≤
      g_S_bound (left_J_negation (E.parameterized_level_map v) e) (singletons_iInf fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [g_S_bound, euclidean_step_telescoping_bounds.map_gl_matrix_embedding, ← E.cast v]
    exact iInf_le _ v
  refine le_trans (sub_map_mono _ ((A.conjugate_tau ℓ).monotone hG)) ?_
  rw [matroid_structure_entropy_decomposition_determinant_3.map_of_inverse ℓ (euclidean_step_telescoping_bounds.adjugate_matrix_product_is_identity (E.one v) e), sub_map_map_comp, matrix_map_vec_mul]
  exact map_step_bound ℓ (E.fin v) (euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v) _ _ e

theorem matrix_height_inequality (d : entropy_structure A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.conjugate_tau ℓ S).map t ≤ (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates ϑ n.pt.1) :
    ϑ * finite_strict_complete_distance.theta_log_map (g_S_bound t S) - A.prime_eval_at_point ℓ (g_S_bound t S) n ≤ A.local_relative_measure ℓ t S := by
  have hP := (A.approx_dual_basis ℓ (g_S_bound t S)).1
  have hX := A.op_commutes_with ℓ t S
  have hn := eval_of_le_member_in_le ϑ n.pt.2
  have key := height_bound_by_scaled_divisor hP hn (φ := 0) (by rwa [ring_like_structure_on_relation.sub_pow_unit_eq_id])
    (by rwa [neg_zero, shift_zero_eq_id_shift_lift_convexity hP.1]) (matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite ℓ (d.summable t S hS))
  rw [ring_like_structure_on_relation.property_R_monotone_with_params, (A.pl ℓ).T.rel_zero_of_le hX, ENNReal.toReal_zero, zero_sub,
    show ϑ = -(-ϑ) by ring, height_shift_by_scaling hP n.pt.2, (A.approx_dual_basis ℓ _).2] at key
  delta matroid_structure_entropy_decomposition_determinant_3.prime_eval_at_point; rw [matroid_structure_entropy_decomposition_determinant_3.local_relative_measure]; linarith

theorem energy_step_inequality (d : entropy_structure A) (hp : E.bounded_prime_predicate (imag_det_def p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).step_mean) * padicValInt ℓ (E.u v p) * finite_strict_complete_distance.theta_log_map (g_S_bound (row_vector_from_pair p e) (E.atom_collection e)) -
      A.prime_eval_at_point ℓ (g_S_bound (row_vector_from_pair p e) (E.atom_collection e)) ((A.pl ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.local_relative_measure ℓ (row_vector_from_pair p e) (E.atom_collection e) := by
  refine matrix_height_inequality ℓ d (matroid_structure_entropy_decomposition_determinant_3.field_element_membership E.tomatrix_step_function_data_structure E.fin e) ?_
  rw [(A.pl ℓ).g_first_coord_via_T, ← add_apply_2 _ _ ((A.pl ℓ).T.pointwise_bound Unit ((A.pl ℓ).step_function_map _).pt.2), step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition]
  convert map_energy_bound ℓ E hp v e using 2
  push_cast
  ring

theorem pairing_log_bound_euclidean_step_telescoping_bounds (u : ℤ) (y z : A.M.F) :
    |A.local_log_bilinear_form ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (p_adic_norm_formula z.is_rat_of * p_adic_norm_formula y.is_rat_of) := by
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h1 := (A.pl ℓ).bilinear_form_bounded_by_norm_times_distance y ((A.pl ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ u : ℝ≥0) • z))
  rw [(A.pl ℓ).dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal] at h1
  rw [matroid_structure_entropy_decomposition_determinant_3.local_log_bilinear_form, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left h1 hl).trans_eq ?_
  push_cast
  ring

end euclidean_step_telescoping_bounds
end entropy_decomposition_determinant
