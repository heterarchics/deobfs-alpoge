module
public import Proofs.sieve_mass_height_bound
public import Proofs.padic_matrix_height_bounds
import Proofs.sublattice_pairing_rel
import Proofs.joint_measure_shifts
import Proofs.lattice_step_functions
import Proofs.step_function_integration_2

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.padic_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub ring_like_structure_on_relation matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

section theory_with_continuous_lub
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {z : step_function_structure_entropy_decomposition_determinant 𝔏}

theorem step_monotone_under_scaling (z : step_function_structure_entropy_decomposition_determinant 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hq, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hq)]

theorem step_range_finite_bound (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.nat_poly_bound_growth_bound_predicates (i * q) (v.conjugate_tau (z.step (R - i))) ≤ v.T.nat_poly_bound_growth_bound_predicates (R * q) (v.step_function_map (q • z)).pt.1 := by
  have hC : ∀ S, v.conjugate_tau S ∈ v.T.C Unit := fun S => (v.pure S).1
  refine ((ring_like_structure_on_relation.strict_mono_iff _ (hC _) (hC _)).2 (v.conjugate_tau.monotone (step_monotone_under_scaling z q (R - i)))).trans ?_
  rw [show (i : ℝ) * q = R * q + -(q * (R - i)) by ring, ring_like_structure_on_relation.add_apply_2 _ _ (hC _)]
  exact (ring_like_structure_on_relation.strict_mono_iff _ (v.T.power_in_span _ _ (hC _)) (v.T.pointwise_bound Unit (v.step_function_map (q • z)).pt.2)).2
    ((v.range_finite_2 (q • z) (step_function_structure_entropy_decomposition_determinant.finite_range_preserved_under_smul hz q)).1 ⟨q * (R - i), rfl⟩)

theorem sub_measure_bound_for_scaled_step {S : v.T.Sub Unit} (hS : v.T.is_admissible_sub S) (z : step_function_structure_entropy_decomposition_determinant 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.step_mean) * q * v.T.rank_in_subset S - (v.T.rel S (v.T.nat_poly_bound_growth_bound_predicates (R * q) (v.step_function_map (q • z)).pt.1)).toReal ≤
      v.T.limit_under_at_top_def S (v.nonunit_iff_valuation_lt_one (q • z)).pt.1 := by
  set 𝔫 := v.T.nat_poly_bound_growth_bound_predicates (R * q) (v.step_function_map (q • z)).pt.1
  have hL : 𝔫 ∈ v.T.L Unit := ring_like_structure_on_relation.eval_of_le_member_in_le _ (v.step_function_map (q • z)).pt.2
  have h := ring_like_structure_on_relation.height_bound_by_scaled_divisor (φ := 0) (X := S ⊓ 𝔫) hS hL
    (by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id]; exact inf_le_right) (by rw [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hS.1]; exact inf_le_left)
    (by rw [distance_structure_entropy_decomposition_determinant.rel_inf_eq_rel]; exact drop_distance_truncation.rel_C_L_finite hS.1 hL)
  rw [drop_distance_truncation.of_le_neg_rel inf_le_left, distance_structure_entropy_decomposition_determinant.rel_inf_eq_rel] at h
  rw [theory_with_continuous_lub.g_first_coord_via_T, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, show v.T.nat_poly_bound_growth_bound_predicates _ _ = v.T.nat_poly_bound_growth_bound_predicates (-((R - z.step_mean) * q)) 𝔫 by
    rw [← ring_like_structure_on_relation.add_apply_2 _ _ (v.T.pointwise_bound Unit (v.step_function_map (q • z)).pt.2)]; ring_nf, ring_like_structure_on_relation.height_shift_by_scaling hS hL]
  linarith
end theory_with_continuous_lub

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem E_map_trunc_le (e n : ℕ) : g_S_bound (trunc ℤ n e) (E.atom_collection e) ≤ (E.make_bound_element e).cons_vector 1 n := by
  unfold g_S_bound matrix_step_filtration_foundations.integral_element_structure.cons_vector
  rw [map_trunc_commutes]
  refine le_trans ?_ (le_iSup _ e)
  rw [matrix_step_filtration_foundations.matrix_fn_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.2 ((E.single_lower_le_upper_bound le_rfl).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_le_preimage_map _ _))

theorem eval_odd_identity_via_good_point (h : E.bounded_prime_predicate (u, 1)) (e : ℕ) : finite_strict_complete_distance.theta_log_map (g_S_bound (ev u e) (E.atom_collection e)) = E.t_pow_r_eq e := by
  unfold g_S_bound; rw [ev_eq]; exact E.eval_odd_identity_via_good_point h e

include d in
theorem per_level_inequality (h₀ : E.bounded_prime_predicate (0, 1)) (hu : u ≠ 0) (hoff : E.bounded_prime_predicate (u, 1)) (fin : A.finite_step_range_condition z) (hz : is_step_function_matrix_step_filtration_foundations z R)
    (e : ℕ) : padicValInt ℓ u * ((E.make_bound_element e).local_energy_density 1 z R - z.step_mean * E.t_pow_r_eq e) -
      2 * R * A.local_relative_measure ℓ (ev 0 e) (E.atom_collection e) ≤
      A.prime_eval_at_point ℓ (g_S_bound (ev u e) (E.atom_collection e)) ((A.pl ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ u : ℝ≥0) • z)) := by
  set q : ℝ≥0 := (padicValInt ℓ u : ℝ≥0)
  have hqr : (q : ℝ) = (padicValInt ℓ u : ℝ) := NNReal.coe_natCast _
  set U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have key := combined_relation_bound (n := 2 * R) (U := U)
    (𝔫 := (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (R * q) ((A.pl ℓ).step_function_map (q • z)).pt.1) ℓ hu
    (fun i j hij => z.anti (sub_le_sub_left (Nat.cast_le.2 hij) _))
    (by simp only [U]; rw [← hz.2.1]; congr 1; push_cast; ring)
    (fun i => by rw [matroid_structure_entropy_decomposition_determinant_3.uniform_avg_eq, ← hqr]; exact step_range_finite_bound (A.pl ℓ) fin.1 q R i)
    (by rw [eval_odd_identity_via_good_point E hoff e, eval_odd_identity_via_good_point E (u := 0) (by exact_mod_cast h₀) e])
    (E_map_trunc_le E e _) (by unfold g_S_bound; rw [shift_eq_X]; exact matrix_step_filtration_foundations.integral_element_structure.iterated_derivation_levitz_rule _ (by simp) _ _)
  have h_measure_bound_3 : A.local_relation_at_prime ℓ (ev 0 e) (E.atom_collection e) ≠ ∞ :=
    matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite ℓ (d.summable _ _ (matroid_structure_entropy_decomposition_determinant_3.field_element_membership E.tomatrix_step_function_data_structure E.fin e))
  have hfin := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_measure_bound_3,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * finite_strict_complete_distance.theta_log_map ((E.make_bound_element e).cons_vector 1 (2 * R)))⟩
  have finrank_eq_3 := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfin (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h_measure_bound_3) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)),
    ENNReal.toReal_natCast, matroid_structure_entropy_decomposition_determinant_3.uniform_avg_eq, matrix_step_filtration_foundations.integral_element_structure.degree_of_group_action _ (by simp), matrix_step_filtration_foundations.matrix_step_function_data_structure.eq_step_submodule_rank_defects,
    ← hqr] at finrank_eq_3
  have hb := sub_measure_bound_for_scaled_step (A.pl ℓ) ((A.pl ℓ).pure (g_S_bound (ev u e) (E.atom_collection e))) z q R
  rw [(A.pl ℓ).h_rank_eq_val, finite_strict_complete_distance.val_unfold, eval_odd_identity_via_good_point E hoff] at hb
  have hcon : reverse_window_sequence z R = singletons_iInf fun j : Fin (2 * R) => U j := rfl
  change _ ≤ (A.pl ℓ).T.limit_under_at_top_def (A.conjugate_tau ℓ (g_S_bound (ev u e) (E.atom_collection e))) ((A.pl ℓ).nonunit_iff_valuation_lt_one (q • z)).pt.1
  rw [matroid_structure_entropy_decomposition_determinant_3.uniform_avg_eq, matrix_step_filtration_foundations.integral_element_structure.local_energy_density, hcon, matrix_step_filtration_foundations.matrix_step_function_data_structure.eq_step_submodule_rank_defects, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, ← hqr]
  push_cast at finrank_eq_3 hb ⊢
  linarith

theorem sum_reindex_interval_to_range (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.is_real_vector : ℤ)) E.is_real_vector, f (E.property_R_monotone_with_params i) =
    ∑ e ∈ Finset.range (2 * E.is_real_vector), f (e + 1) := by
  refine Finset.sum_bij' (fun i _ => (E.is_real_vector - i).toNat) (fun e _ => (E.is_real_vector : ℤ) - e)
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢
  all_goals first | omega | (simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_intCast]; congr 1; omega)

theorem sum_E_formula : ∑ e ∈ Finset.range (2 * E.is_real_vector), E.t_pow_r_eq (e + 1) = E.is_real_vector + ∑ v, (E.z v).step_mean := by
  have h0 : finite_strict_complete_distance.theta_log_map (E.atom_collection 0) = 0 :=
    le_antisymm ((finite_strict_complete_distance.rank_monotone_in_naturals le_top).trans (by simp [finite_strict_complete_distance.rank_top_formula])) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)
  have hl := E.degree_of_module_equals_linear_plus_sum 0
  rw [zero_add] at hl
  refine (Finset.sum_range_sub (fun e => finite_strict_complete_distance.theta_log_map (E.atom_collection e)) _).trans ?_
  simpa [h0, A.mass, Finset.sum_add_distrib, show E.is_real_vector = ∑ v, E.R v from rfl, add_comm] using hl

theorem zero_level (z : A.M.F) (R : ℕ) : (E.make_bound_element 0).local_energy_density 1 z R = 0 := by
  have hrk : (E.make_bound_element 0).rank_in_subset = 0 := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.eq_step_submodule_rank_defects, matrix_step_filtration_foundations.matrix_step_function_data_structure.t_pow_r_eq]
  have h_sum_eq_4 := (E.make_bound_element 0).degree_of_group_action (g := 1) (by simp) (2 * R)
  simp only [matrix_step_filtration_foundations.integral_element_structure.local_energy_density, hrk, mul_zero, sub_zero] at h_sum_eq_4 ⊢
  exact le_antisymm ((finite_strict_complete_distance.rank_monotone_in_naturals inf_le_left).trans h_sum_eq_4.le) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)

theorem stabilizes (hz : is_step_function_matrix_step_filtration_foundations z R) {e : ℕ} (he : 2 * E.is_real_vector < e) : (E.make_bound_element e).local_energy_density 1 z R = z.step_mean := by
  have hb : E.make_bound_element e = matrix_step_filtration_foundations.integral_element_structure.const ⊤ := by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.make_bound_element matrix_step_filtration_foundations.integral_element_structure.const
    congr 1
    funext e'
    rw [E.diag_eq_top_when_large he, matrix_step_filtration_foundations.pi_map_top]
  rw [hb, matrix_step_filtration_foundations.integral_element_structure.local_energy_density, matrix_step_filtration_foundations.integral_element_structure.const_theta_identity _ (by simp), matrix_step_filtration_foundations.integral_element_structure.const_step_size_eq_norm_S, matrix_step_filtration_foundations.pi_map_top, top_inf_eq,
    matrix_step_filtration_foundations.reverse_window_sequence, matrix_step_filtration_foundations.card_pi_unit_eq_sum, Fin.sum_univ_eq_sum_range (fun i => finite_strict_complete_distance.theta_log_map (z.step ((R : ℝ) - i))),
    ← hz.eq_integral_step]
  simp [finite_strict_complete_distance.lift_sum_formula]

theorem operator_sum_decomposition (hz : is_step_function_matrix_step_filtration_foundations z R) : (E.h A.mass).local_energy_density 1 z R =
    ∑ e ∈ Finset.range (2 * E.is_real_vector), (E.make_bound_element (e + 1)).local_energy_density 1 z R - E.is_real_vector * z.step_mean := by
  set c : ℕ → ℝ := fun e => (E.make_bound_element e).local_energy_density 1 z R with hc
  have hae : (fun a : ℝ => c (E.property_R_monotone_with_params a) - if a < 0 then z.step_mean else 0) =ᵐ[volume]
      fun a => c (E.property_R_monotone_with_params a) - if a ≤ 0 then z.step_mean else 0 := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    simp [lt_iff_le_and_ne, show a ≠ 0 from ha]
  rw [show (E.h A.mass).local_energy_density 1 z R = ∫ a, c (E.property_R_monotone_with_params a) - if a ≤ 0 then z.step_mean else 0 from
    integral_congr_ae hae, integral_of_step_function_via_riemann_sum one_pos (r := E.is_real_vector)]
  · have hneg : Finset.filter (fun i : ℤ => (i : ℝ) ≤ 0) (Finset.Ioc (-(E.is_real_vector : ℤ)) E.is_real_vector) =
        Finset.Ioc (-(E.is_real_vector : ℤ)) 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]; omega
    simp only [mul_one, one_mul, Finset.sum_sub_distrib, Finset.sum_ite, hneg, Int.card_Ioc,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, sum_reindex_interval_to_range E c]
    simp [hc]
  · intro a
    simp only [div_one, one_mul, matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_le,
      Int.cast_zero]
  · intro a ha
    have hidx : 2 * E.is_real_vector < E.property_R_monotone_with_params a := by
      have : ⌈a⌉ ≤ -(E.is_real_vector : ℤ) := Int.ceil_le.2 (by push_cast; linarith)
      simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params]; omega
    simp [hc, stabilizes E hz hidx, show a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.is_real_vector]]
  · intro a ha
    have hidx : E.property_R_monotone_with_params a = 0 := by
      have : (E.is_real_vector : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; linarith)
      simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params]; omega
    simp [hc, hidx, zero_level, show ¬ a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.is_real_vector]]

include d in
theorem aggregated_inequality (h₀ : E.bounded_prime_predicate (0, 1)) (hu : u ≠ 0) (hoff : E.bounded_prime_predicate (u, 1)) (fin : A.finite_step_range_condition z) (hz : is_step_function_matrix_step_filtration_foundations z R) :
    padicValInt ℓ u * ((E.h A.mass).local_energy_density 1 z R - z.step_mean * ∑ v, (E.z v).step_mean) -
      2 * R * ∑ e ∈ Finset.range (2 * E.is_real_vector), A.local_relative_measure ℓ (ev 0 (e + 1)) (E.atom_collection (e + 1)) ≤
      (A.pl ℓ).b (E.box_sum_over_finite_set (u, 1)) ((A.pl ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have hI : is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set (u, 1)) E.is_real_vector := E.step_id_on_valid hoff ▸ E.bound_at_infinity hoff.1
  rw [matroid_structure_entropy_decomposition_determinant_3.b_decomposition_as_sum ℓ hI _ (((A.pl ℓ).g_lipschitz_and_bilinear_bound _ z).2.1)]
  have reduce_polynomial_identity_to_S : ∀ i : ℤ, (E.box_sum_over_finite_set (u, 1)).step i = g_S_bound (ev u (E.property_R_monotone_with_params i)) (E.atom_collection (E.property_R_monotone_with_params i)) :=
    fun i => by rw [E.step_map_divisor_eval hoff, g_S_bound, ev_eq]
  simp only [reduce_polynomial_identity_to_S]
  rw [sum_reindex_interval_to_range E fun e => A.prime_eval_at_point ℓ (g_S_bound (ev u e) (E.atom_collection e)) ((A.pl ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ u : ℝ≥0) • z))]
  refine (le_of_eq ?_).trans (Finset.sum_le_sum fun e _ => per_level_inequality d E ℓ h₀ hu hoff fin hz (e + 1))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_E_formula, operator_sum_decomposition E hz]
  ring

end entropy_decomposition_determinant.padic_matrix_height_bounds
