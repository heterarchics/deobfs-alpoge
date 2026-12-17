module

public import Proofs.truncated_binomial_matrix
public import Proofs.eisenstein_lattice_prime_factors
import Proofs.sublattice_pairing_rel
import Proofs.joint_measure_shifts
import Proofs.block_diagonal_submodule

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix ring_like_structure_on_relation

theorem tilted_norm_bound {T : ring_like_structure_on_relation} {S n : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) :
    T.limit_under_at_top_def S n - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  refine le_of_tendsto ((tendsto_meet_expression hS hn).sub_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hP : T.power_2 (-φ) S ⊓ T.o.pow Unit = S := by
    simpa only [shift_zero_eq_id_shift_lift_convexity hS.1, shift_zero_eq_id_shift_lift_convexity pow_in_class] using drop_distance_truncation.inf_absorption hS (neg_nonpos.2 hφ)
  obtain ⟨h1, e1⟩ := meet_join_decomposition_shift_lift_convexity hS hn φ
  obtain ⟨h2, e2⟩ := meet_join_decomposition_shift_lift_convexity hS drop_distance_truncation.zero_mem_L φ
  rw [inf_comm, hP, drop_distance_truncation.self_pair_zero, admissible_lattice_structure_entropy_decomposition_determinant_3.rank_zero_eq_zero] at e2
  have h3 := T.rel_join_contract T.o (n ⊔ S) (T.power_2 (-φ) S)
  rw [sup_assoc, sup_eq_right.2 (hP.symm.le.trans inf_le_left)] at h3
  have h4 := (admissible_lattice_structure_entropy_decomposition_determinant_3.height_diff_eq_rel_diff_unfolded ⟨_, h2⟩ ⟨_, h1⟩).trans_le (sub_le_self _ ENNReal.toReal_nonneg)
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at *
  have := ENNReal.toReal_mono (drop_distance_truncation.rel_transitive_finite (drop_distance_truncation.rel_C_L_finite (T.pointwise_bound _ drop_distance_truncation.zero_mem_L) hn)
    ((T.rel_zero_of_le le_sup_left).trans_ne ENNReal.zero_ne_top)) h3
  linarith
variable {A : matroid_structure_entropy_decomposition_determinant_3} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def energy_vector (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit :=
  (A.pl ℓ).T.power_2 (q * (R₀ - j)) ((A.pl ℓ).step_function_map ((q : ℝ≥0) • y)).pt.1

theorem lattice_element_membership_eisenstein_lattice_construction (q j : ℕ) : energy_vector ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := by
  exact eval_of_le_member_in_le _ ((A.pl ℓ).step_function_map _).pt.2
theorem submodular_difference_identity (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.limit_under_at_top_def (A.stab_preserved_under ℓ S) (energy_vector ℓ q y R₀ j) - (A.pl ℓ).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (energy_vector ℓ q y R₀ j) =
      A.local_weight_at_prime ℓ S ((A.pl ℓ).base_point ((q : ℝ≥0) • y)) + q * ((1 - finite_strict_complete_distance.is_pow_of_succ S) * (R₀ - j - y.step_mean)) := by
  have hN := ((A.pl ℓ).step_function_map ((q : ℝ≥0) • y)).pt.2
  have h := fun t => height_shift_by_scaling (A.approx_dual_basis ℓ S).1 hN (-t)
  have h0 := (A.pl ℓ).f_of_f_is_identity ((q : ℝ≥0) • y)
  simp only [neg_neg, theory_with_continuous_lub.lub_value, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous] at h h0
  rw [energy_vector, local_weight_at_prime, theory_with_continuous_lub.g_first_coord_via_T, h, h, translate_degree_shift _ hN, h0, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (A.approx_dual_basis ℓ S).2]
  push_cast [Fintype.card_unit]; ring
theorem map_bound_by_padic_valuation (hy : A.finite_step_range_condition y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ}
    (hw : u ^ (i - j) ∣ w) :
    (A.stab_preserved_under ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤
      energy_vector ℓ (padicValInt ℓ u) y R₀ j := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  set q := padicValInt ℓ u
  have hq' : q ≠ 0 := by simp [q, padicValInt.eq_zero_iff, hu, hℓ, ℓ.2.ne_one]
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hq'
  have boolean_component_weight := ((padicValInt_dvd_iff_of_ne_one ℓ.2.ne_one (q * (i - j)) w).1
    ((pow_mul (ℓ : ℤ) q (i - j) ▸ pow_dvd_pow_of_dvd (padicValInt_dvd u) _).trans hw)).resolve_left
      hw0
  have hB := (A.approx_dual_basis ℓ (y.step (R₀ - i))).1.1
  have hN := (A.pl ℓ).T.pointwise_bound _ ((A.pl ℓ).step_function_map ((q : ℝ≥0) • y)).pt.2
  have h1 := ((A.pl ℓ).range_finite_x _ (hy.1.subset (Set.range_subset_iff.2 fun a =>
    ⟨_, (step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hq y a).symm⟩))).1 ⟨q * (R₀ - i), rfl⟩
  dsimp only at h1
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hq, NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hq'),
    ← A.uniform_avg_eq] at h1
  rw [A.cross_rel ℓ _ hB w hw0]
  refine (antitone_in_time (s := q * (R₀ - j) + -(q * (R₀ - i))) ?_ hB).trans ?_
  · have := (Nat.cast_le (α := ℝ)).2 boolean_component_weight; push_cast at this
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q),
      (by exact_mod_cast le_tsub_add : (i : ℝ) ≤ (i - j : ℕ) + j)]
  · rw [add_apply_2 _ _ hB, energy_vector]; exact (strict_mono_iff _ ((A.pl ℓ).T.power_in_span_2 _ _ hB) hN).2 h1
theorem member_of_intersection_projection {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x}
    (hx : x ∈ (A.stab_preserved_under ℓ (matrix_step_filtration_foundations.singletons_iInf U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.stab_preserved_under ℓ (U j)).1 := by
  classical
  rw [eq_inf_indicator] at hx
  exact (sub_map_pi_iff (f := fun _ => j)).1 (submodule_inf_mem_iff_submodule_lattice_operations_4.1 hx j (Finset.mem_univ j))
theorem equivariant_map_under_det_one {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.stab_preserved_under ℓ (slope_at_prime (matrix_map_int_to_ring ℚ g) y R₀ e) = (A.stab_preserved_under ℓ (galois_equivariance_basis_repr y R₀ e)).map (matrix_step_filtration_foundations.matrix_from_poly_coeffs g e) := by
  have h : matrix_step_filtration_foundations.matrix_from_poly_coeffs (adjugate g) e * matrix_step_filtration_foundations.matrix_from_poly_coeffs g e = 1 := by
    rw [← matrix_step_filtration_foundations.mul_anti, mul_adjugate, hg, one_smul, matrix_step_filtration_foundations.matrix_fn_identity]
  rw [slope_at_prime, show matrix_step_filtration_foundations.matrix_from_poly_coeffs (matrix_map_int_to_ring ℚ g) e = matrix_map_int_to_ring ℚ (matrix_step_filtration_foundations.matrix_from_poly_coeffs g e) from
    (matrix_step_filtration_foundations.matrix_fn_commutes_with_map (Int.castRingHom ℚ) g e).symm]
  exact map_of_inverse ℓ h _
variable (d : entropy_structure A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ}
  {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem matrix_height_inequality (hΓ : A.sub_module_closure_inductive Γ) (hy : A.finite_step_range_condition y) (hz : A.finite_step_range_condition z) (hR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ slope_at_prime (matrix_map_int_to_ring ℚ g) y R₀ e)
    (top : g_S_bound (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (add_bounded_sub_properties Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * matrix_step_filtration_foundations.matrix_from_poly_coeffs g e) j i)
    (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).base_point ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, sub_mod_rank z R₁ j * (R₀ - j - y.step_mean) ≤
      A.local_relative_measure ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (add_bounded_sub_properties Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) := by
  set q := padicValInt ℓ u
  have h0 := ((A.pl ℓ).g_lipschitz_and_bilinear_bound ((q : ℝ≥0) • y) 0).2.1
  have hX : (A.stab_preserved_under ℓ (add_bounded_sub_properties Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁))).map (fromCols r 1) ≤
      (A.stab_preserved_under ℓ (galois_equivariance_basis_repr y R₀ e)).map (r * matrix_step_filtration_foundations.matrix_from_poly_coeffs g e) ⊔ A.stab_preserved_under ℓ (matrix_step_filtration_foundations.reverse_window_sequence z R₁) := by
    rw [add_bounded_sub_properties, A.sub_module_cond, sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← equivariant_map_under_det_one ℓ hg]
    exact sup_le_sup_right (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ((A.stab_preserved_under ℓ).mono le)) _
  have hs := ((A.pl ℓ).T.relation_sum_bound (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => energy_vector ℓ q y R₀ j ⊔ A.stab_preserved_under ℓ (z.step (R₁ - j))) fun x hx j => by
      obtain ⟨a, ha, b, hb, rfl⟩ := sub_sup_mem_iff.1 (hX hx)
      obtain ⟨c, hc, rfl⟩ := mem_map_iff_exists.1 ha
      exact sub_sup_mem_iff.2 ⟨_, scalar_matrix_membership j (member_of_intersection_projection ℓ hc) fun i => map_bound_by_padic_valuation ℓ hy hu hℓ (dvd j i), _,
        member_of_intersection_projection ℓ hb j, rfl⟩).trans_eq (by rw [← top_equals_T_o ℓ, ← top])
  have hf := finite_implies_measure_finite ℓ (d.summable (fromCols r 1) (add_bounded_sub_properties Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁))
    (good_closed_under_sum_type hΓ (fintype_submodule_property fun _ => hz.2 _)))
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun j _ =>
    tilted_norm_bound (A.approx_dual_basis ℓ _).1 (lattice_element_membership_eisenstein_lattice_construction ℓ _ _)).trans ((ENNReal.toReal_sum
    (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top hf hs))).symm.trans_le (ENNReal.toReal_mono hf hs)))
  rw [theory_with_continuous_lub.b_as_integral_over_steps _ _ hz.1 _ h0, (bounded_at_one_iff.2 hR).integral_equals_finite_sum one_pos
    (fun S => (A.pl ℓ).T.limit_under_at_top_def ((A.pl ℓ).stab_preserved_under S) ((A.pl ℓ).base_point ((q : ℝ≥0) • y)).pt.1)
    (by rw [theory_with_continuous_lub.bot_eq_bot, height_of_bot_is_zero ((A.pl ℓ).base_point _).pt.2])
    (by rw [theory_with_continuous_lub.top_equals_T_o, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id (A.pl ℓ).T.o, height_of_full_pow ((A.pl ℓ).base_point _).pt.2]
        simpa [theory_with_continuous_lub.lub_value] using h0) (r := R₁) (by simp), one_mul]
  simp only [mul_one]
  rw [sum_Ioc_reindex_matrix_submodule_construction_3 R₁ fun a =>
      (A.pl ℓ).T.limit_under_at_top_def ((A.pl ℓ).stab_preserved_under (z.step a)) ((A.pl ℓ).base_point ((q : ℝ≥0) • y)).pt.1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [submodular_difference_identity]
  simp only [sub_mod_rank, local_weight_at_prime, A.uniform_avg_eq]
theorem log_weighted_sum_inequality (hΓ : A.sub_module_closure_inductive Γ) (hy : A.finite_step_range_condition y) (hz : A.finite_step_range_condition z) (hR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ slope_at_prime (matrix_map_int_to_ring ℚ g) y R₀ e)
    (top : g_S_bound (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (add_bounded_sub_properties Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * matrix_step_filtration_foundations.matrix_from_poly_coeffs g e) j i) :
    A.defect_term u z y + Real.log u * ∑ j, sub_mod_rank z R₁ j * (R₀ - j - y.step_mean) ≤ ∑ ℓ ∈ prime_factors_finset_eisenstein_lattice_construction u, Real.log ℓ *
      A.local_relative_measure ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (add_bounded_sub_properties Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) := by
  rw [integral_sum_formula hu, ← log_prime_factorization hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [local_log_bilinear_form, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (matrix_height_inequality ℓ d hΓ hy hz hR hg le top (by exact_mod_cast hu) dvd
    (Int.natCast_dvd_natCast.2 ((prime_divides_iff hu).1 hℓ)))
    (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
end eisenstein_lattice_construction
end entropy_decomposition_determinant
