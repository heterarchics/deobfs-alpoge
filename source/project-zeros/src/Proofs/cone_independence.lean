module
public import Proofs.cone_evaluation_invariance
public import Proofs.independence_factorization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

section rmk_exp_scaling
variable {N : ℕ} {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {Y : product_finite_type → Γ} {joint_eigenvector : product_finite_type → Fin N → Γ}

omit [AddCommGroup Γ] in
theorem cone_independence {T : product_finite_type → Fin N → Γ} (hT : uniform_random_variable T) (k : Fin N) :
    Indep (fun ω => T ω k) (fun ω (j : {j : Fin N // j ≠ k}) => T ω j) :=
  ((indep_pair_iff_probabilistic_independence_bounds_3 (E := fun ω => T ω k) (E' := fun ω (j : {j : Fin N // j ≠ k}) => T ω j)).1
    (indep_equiv_map hT (Equiv.piSplitAt k fun _ => Γ))).2.2

theorem cone_shift_indep (hYW : uniform_random_variable (shifted_pair Y joint_eigenvector)) :
    uniform_random_variable (fun ω j => Y ω + joint_eigenvector ω j) ∧ Indep (fun ω j => Y ω + joint_eigenvector ω j) Y := by
  obtain ⟨-, hW, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hYW
  exact Indep.rel_update hW hi.symm fun y => Equiv.addLeft fun _ => y

theorem cone_single_coord_indep (hYW : uniform_random_variable (shifted_pair Y joint_eigenvector)) (k : Fin N) :
    uniform_random_variable (fun ω => Y ω + joint_eigenvector ω k) ∧ Indep (fun ω => Y ω + joint_eigenvector ω k) joint_eigenvector := by
  obtain ⟨hY, -, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hYW
  exact Indep.rel_update hY hi fun w => Equiv.addRight (w k)

end rmk_exp_scaling

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (η : linear_recurrence_and_polynomial_bounds p W.M) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))

theorem cone_dist_bound {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : product_finite_type → Γ'} {Y : product_finite_type → Γ}
    {joint_eigenvector : product_finite_type → Fin N → Γ} (hYW : uniform_random_variable (shifted_pair Y joint_eigenvector)) (h_one_le_pow_13 : Indep L (shifted_pair Y joint_eigenvector)) {z : W.M.F} (hz : is_nonpositive_on_special_set z)
    (z_not_in_lattice : stabilizer_of_coloring L z) {e : (product_finite_type → Γ) → W.M.F} (he : eqv_and_measurable_structure e) (c : ℝ≥0) (σ : Fin N → equiv_relabeling_as_monodromy_matrix)
    (h_sigma_f_alg_map : ∀ j, loc_action (σ j) L = L) (sigma_y_prime_eq : ∀ j, loc_action (σ j) Y = fun ω => Y ω + joint_eigenvector ω j)
    (h_sigma_eta : ∀ j s', σ j • η.support_pair s' = η.support_pair s') :
    martingale_type_via_monotone_linear_growth.lipschitz_extension s (z ⊞₂ e Y) η - c * inner_product_form (kernel_quotient_path_construction W Y) (e Y) - norm_from_origin (e Y) * dist η (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (c • kernel_quotient_path_construction W joint_eigenvector)) / √(N : ℝ) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension s z η := by
  classical
  obtain ⟨hY, hW, probabilistic_indep⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hYW
  have term_xdirnk : Loc Y := hY.1
  have joint_eigenvector_loc : Loc joint_eigenvector := hW.1
  have hT : uniform_random_variable (fun ω j => Y ω + joint_eigenvector ω j) := (cone_shift_indep hYW).1
  have h_indep_joint : ∀ k : Fin N, Indep (fun ω => Y ω + joint_eigenvector ω k) Y := fun k =>
    (cone_shift_indep hYW).2.mono (fun ω ω' h => congrFun h k) (indep_self Y)
  have h_indep_51 : ∀ k : Fin N, Indep (fun ω => Y ω + joint_eigenvector ω k) joint_eigenvector := fun k => (cone_single_coord_indep hYW k).2
  have hU : ∀ k (h : k < N), Indep (fun ω => Y ω + joint_eigenvector ω ⟨k, h⟩)
      (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + joint_eigenvector ω j.1) := fun k h =>
    (cone_independence hT ⟨k, h⟩).mono (indep_self _) fun ω ω' h' => funext fun j =>
      congrFun h' ⟨j.1, fun hj => by have hj2 := j.2; rw [hj] at hj2; exact lt_irrefl _ hj2⟩
  have h_pair_elim : ∀ k : Fin N, measurable_wrt (fun ω => Y ω + joint_eigenvector ω k) (shifted_pair Y joint_eigenvector) := fun k ω ω' h => by
    have h1 : Y ω = Y ω' := congrArg Prod.fst h
    have h2 : joint_eigenvector ω = joint_eigenvector ω' := congrArg Prod.snd h
    show Y ω + joint_eigenvector ω k = Y ω' + joint_eigenvector ω' k
    rw [h1, h2]
  have h_sigma_6 : ∀ k, σ k • e Y = e (fun ω => Y ω + joint_eigenvector ω k) := fun k => by
    rw [he.eqv (σ k) Y hY, sigma_y_prime_eq k]
  have nonpos_on_set : ∀ k, is_nonpositive_on_special_set (σ k • e Y) := fun k => by
    rw [h_sigma_6 k]; exact he.apply_satisfies _ (cone_single_coord_indep hYW k).1
  have h_stabilizer_fixed_pt_15 : ∀ k, stabilizer_of_coloring (fun ω => Y ω + joint_eigenvector ω k) (σ k • e Y) := fun k => by
    have h := (he.eqv.span_implies hY).smul (σ k)
    rwa [sigma_y_prime_eq k] at h
  have norm_preserved : ∀ k, norm_from_origin (σ k • e Y) = norm_from_origin (e Y) := fun k => by
    have h := smul_preserves_distance (σ k) (e Y) (e Y)
    rw [normed_smul_metric_space.norm_sq_eq_sq_norm, normed_smul_metric_space.norm_sq_eq_sq_norm] at h
    exact (pow_left_inj₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h
  have h_inner_eq : ∀ k, inner_product_form (kernel_quotient_path_construction W (shifted_pair Y joint_eigenvector)) (σ k • e Y) = inner_product_form (kernel_quotient_path_construction W Y) (e Y) := fun k => by
    have hc : kernel_quotient_path_construction W (shifted_pair Y joint_eigenvector) = kernel_quotient_path_construction W (shifted_pair (fun ω => Y ω + joint_eigenvector ω k) joint_eigenvector) := by
      refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · have h1 : Y ω + joint_eigenvector ω k = Y ω' + joint_eigenvector ω' k := congrArg Prod.fst h
        have h2 : joint_eigenvector ω = joint_eigenvector ω' := congrArg Prod.snd h
        rw [h2] at h1
        exact Prod.ext (add_right_cancel h1) h2
      · have h1 : Y ω = Y ω' := congrArg Prod.fst h
        have h2 : joint_eigenvector ω = joint_eigenvector ω' := congrArg Prod.snd h
        exact Prod.ext (show Y ω + joint_eigenvector ω k = Y ω' + joint_eigenvector ω' k by rw [h1, h2]) h2
    rw [hc, normed_smul_metric_space.inner_symm_normed_cone_structure, (indep_conditional_expectation_orthogonality (W := W) (h_indep_51 k) (h_stabilizer_fixed_pt_15 k)).1, ← sigma_y_prime_eq k, ← W_equivariance (σ k) term_xdirnk, smul_preserves_distance,
      normed_smul_metric_space.inner_symm_normed_cone_structure]
  have h_nonpos_smul : ∀ (a : ℝ≥0) {y : W.M.F}, is_nonpositive_on_special_set y → is_nonpositive_on_special_set (a • y) := fun a y hy q hq => by
    rw [normed_smul_metric_space.inner_smul_left_nnreal]; exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (hy q hq)
  have h_radius_ineq : is_nonpositive_on_special_set (0 : W.M.F) := fun q _ => by rw [normed_smul_metric_space.zero_cone_shift_subtraction_properties]
  have stabilizer_fixed_point_13 : ∀ {Δ : Type} (Z : product_finite_type → Δ), stabilizer_of_coloring Z (0 : W.M.F) := fun Z g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  obtain ⟨e', coroot_commutes_with_other_e⟩ : ∃ f : ℕ → W.M.F, ∀ k (h : k < N), f k = σ ⟨k, h⟩ • e Y :=
    ⟨fun k => if h : k < N then σ ⟨k, h⟩ • e Y else 0, fun k h => by simp [h]⟩
  have key : ∀ k, k ≤ N →
      stabilizer_of_coloring (shifted_pair Y joint_eigenvector) (normed_smul_metric_space.average_in_convex_set e' k) ∧
      stabilizer_of_coloring (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + joint_eigenvector ω j.1) (normed_smul_metric_space.average_in_convex_set e' k) ∧
      norm_from_origin (normed_smul_metric_space.average_in_convex_set e' k) ^ 2 = k * norm_from_origin (e Y) ^ 2 ∧
      inner_product_form (kernel_quotient_path_construction W (shifted_pair Y joint_eigenvector)) (normed_smul_metric_space.average_in_convex_set e' k) = k * inner_product_form (kernel_quotient_path_construction W Y) (e Y) ∧
      normed_smul_metric_space.average_in_convex_set (fun i => z ⊞₂ e' i) k = (k : ℝ≥0) • z ⊞₂ normed_smul_metric_space.average_in_convex_set e' k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [normed_smul_metric_space.average_in_convex_set, Nat.cast_zero, zero_mul, normed_smul_metric_space.norm_zero_normed_cone_structure_3, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3,
        normed_smul_metric_space.op_zero_right]
      exact ⟨stabilizer_fixed_point_13 _, stabilizer_fixed_point_13 _, by norm_num, trivial, trivial⟩
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, k_times_index_type_d_bounded_by, choice_cubic_bound⟩ := ih h.le
      have h_div_le_3 : e' k = σ ⟨k, h⟩ • e Y := coroot_commutes_with_other_e k h
      have product_map_prop : stabilizer_of_coloring (shifted_pair Y joint_eigenvector) (e' k) := h_div_le_3 ▸ (h_stabilizer_fixed_pt_15 _).mono (h_pair_elim _)
      show stabilizer_of_coloring (shifted_pair Y joint_eigenvector) (normed_smul_metric_space.average_in_convex_set e' k ⊞₂ e' k) ∧
        stabilizer_of_coloring (fun ω (j : {j : Fin N // (j : ℕ) < k + 1}) => Y ω + joint_eigenvector ω j.1) (normed_smul_metric_space.average_in_convex_set e' k ⊞₂ e' k) ∧
        norm_from_origin (normed_smul_metric_space.average_in_convex_set e' k ⊞₂ e' k) ^ 2 = ((k + 1 : ℕ) : ℝ) * norm_from_origin (e Y) ^ 2 ∧
        inner_product_form (kernel_quotient_path_construction W (shifted_pair Y joint_eigenvector)) (normed_smul_metric_space.average_in_convex_set e' k ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ) * inner_product_form (kernel_quotient_path_construction W Y) (e Y) ∧
        normed_smul_metric_space.average_in_convex_set (fun i => z ⊞₂ e' i) k ⊞₂ (z ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ≥0) • z ⊞₂ (normed_smul_metric_space.average_in_convex_set e' k ⊞₂ e' k)
      refine ⟨(fixed_set_of_cocycle_nonempty_closed _).1.box _ i_two_ge_one _ product_map_prop, ?_, ?_, ?_, ?_⟩
      · refine (fixed_set_of_cocycle_nonempty_closed _).1.box _ (alpha_plus_three_le_two_pow_i_two.mono fun ω ω' h' => funext fun j => ?_) _ ?_
        · exact congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        · rw [h_div_le_3]
          exact (h_stabilizer_fixed_pt_15 _).mono fun ω ω' h' => congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩
      · have h0 : inner_product_form (normed_smul_metric_space.average_in_convex_set e' k) (e' k) = 0 := by
          rw [normed_smul_metric_space.inner_symm_normed_cone_structure, h_div_le_3]
          exact inner_indep_families_zero (hU k h) (nonpos_on_set _) (h_stabilizer_fixed_pt_15 _) alpha_plus_three_le_two_pow_i_two
        rw [normed_smul_metric_space.norm_sq_expansion, index_type_d_lower_bound_one, h0, h_div_le_3, norm_preserved]
        push_cast; ring
      · rw [measure_additive_on_valuation (W := W) hYW i_two_ge_one product_map_prop, k_times_index_type_d_bounded_by, h_div_le_3, h_inner_eq]
        push_cast; ring
      · have hb := normed_smul_metric_space.op_smul_add (k : ℝ≥0) 1 z
        rw [one_smul] at hb
        have hN2 : is_nonpositive_on_special_set ((k : ℝ≥0) • z ⊞₂ z) := by rw [hb]; exact h_nonpos_smul _ hz
        have hp := (pythagorean_indep_families h_one_le_pow_13 (h_nonpos_smul k hz) hz hN2 ((fixed_set_of_cocycle_nonempty_closed L).1.smul _ _ z_not_in_lattice) z_not_in_lattice i_two_ge_one product_map_prop).2.2
        rw [choice_cubic_bound, hp, hb]
        push_cast; rfl
  obtain ⟨h_finite_4, -, hSn, local_smoothness, hbx⟩ := key N le_rfl
  have valuation_bound_submodule_2 : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have term_cyqaoq : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hm : iterative_convex_combination (fun k => z ⊞₂ e' k) (N - 1) = z ⊞₂ (N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N := by
    rw [normed_smul_metric_space.avg_eq_smul_midpoint, show ((N - 1 : ℕ) : ℝ≥0) + 1 = N by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN],
      Nat.sub_add_cancel hN, hbx, normed_smul_metric_space.smul_dist_add, smul_smul, inv_mul_cancel₀ valuation_bound_submodule_2, one_smul]
  have hcon : martingale_type_via_monotone_linear_growth.lipschitz_extension s (z ⊞₂ e Y) η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (z ⊞₂ (N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N) η := by
    rw [← hm]
    have hK : convex_set {w : W.M.F | martingale_type_via_monotone_linear_growth.lipschitz_extension s (z ⊞₂ e Y) η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s w η} := by
      intro a ha b hb t ht
      have ha' : martingale_type_via_monotone_linear_growth.lipschitz_extension s (z ⊞₂ e Y) η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s a η := ha
      have hb' : martingale_type_via_monotone_linear_growth.lipschitz_extension s (z ⊞₂ e Y) η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s b η := hb
      show martingale_type_via_monotone_linear_growth.lipschitz_extension s (z ⊞₂ e Y) η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (convex_comb_preserved a b t) η
      refine le_trans ?_ (martingale_type_via_monotone_linear_growth.sup_norm_continuous η s a b t ht)
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha'), mul_nonneg ht.1 (sub_nonneg.2 hb')]
    refine midpoint_stays_in_convex_set hK (N - 1) fun i hi => ?_
    have hi' : i < N := by omega
    show martingale_type_via_monotone_linear_growth.lipschitz_extension s (z ⊞₂ e Y) η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (z ⊞₂ e' i) η
    have hx : z ⊞₂ e' i = σ ⟨i, hi'⟩ • (z ⊞₂ e Y) := by rw [smul_add_distributive, z_not_in_lattice _ (h_sigma_f_alg_map _), coroot_commutes_with_other_e i hi']
    rw [hx, cone_eval_invariant_under_stabilizer η s (h_sigma_eta _)]
  have h_idempotent_5 : stabilizer_of_coloring (shifted_pair Y joint_eigenvector) ((N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N) := (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ h_finite_4
  have h_remaining_6 : stabilizer_of_coloring (shifted_pair Y joint_eigenvector) (kernel_quotient_path_construction W joint_eigenvector) := (W_Z_satisfies_predicate joint_eigenvector_loc).mono (indep_right Y joint_eigenvector)
  have hdist : dist (z ⊞₂ (N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N) z = norm_from_origin (e Y) / √(N : ℝ) := by
    have h1 := (dist_add_indep_eq h_one_le_pow_13 hz z_not_in_lattice h_idempotent_5 (stabilizer_fixed_point_13 _)).1
    rw [normed_smul_metric_space.op_zero_right] at h1
    rw [h1]
    show norm_from_origin ((N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N) = _
    have hs : norm_from_origin (normed_smul_metric_space.average_in_convex_set e' N) = √(N : ℝ) * norm_from_origin (e Y) := by
      rw [← Real.sqrt_sq (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (normed_smul_metric_space.average_in_convex_set e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)]
    have h_r_le_r_prime : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hr0 : √(N : ℝ) ≠ 0 := fun h0 => term_cyqaoq (by rw [← h_r_le_r_prime, h0, zero_mul])
    rw [normed_smul_metric_space.norm_smul_nnreal, hs, NNReal.coe_inv, NNReal.coe_natCast]
    generalize √(N : ℝ) = r at h_r_le_r_prime hr0 ⊢
    rw [← h_r_le_r_prime]
    field_simp
  have h_w_nonneg_2 : inner_product_form z (kernel_quotient_path_construction W joint_eigenvector) = 0 := inner_indep_families_zero h_one_le_pow_13 hz z_not_in_lattice h_remaining_6
  have h_inner_eq_2 : inner_product_form (z ⊞₂ (N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N) (kernel_quotient_path_construction W joint_eigenvector) = inner_product_form ((N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N) (kernel_quotient_path_construction W joint_eigenvector) := by
    have hp := (pythagorean_indep_families h_one_le_pow_13 hz h_radius_ineq (by rwa [normed_smul_metric_space.op_zero_right]) z_not_in_lattice (stabilizer_fixed_point_13 _) h_idempotent_5 h_remaining_6).2.1
    rwa [normed_smul_metric_space.midpoint_zero_left, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3, zero_add] at hp
  have inner_prod_nonneg : 0 ≤ inner_product_form (kernel_quotient_path_construction W Y) (normed_smul_metric_space.average_in_convex_set e' N) := by
    refine le_trans (le_of_eq ?_) (normed_smul_metric_space.sum_dist_le_dist_midpoint (kernel_quotient_path_construction W Y) e' N)
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    have hi' := Finset.mem_range.1 hi
    rw [coroot_commutes_with_other_e i hi', normed_smul_metric_space.inner_symm_normed_cone_structure]
    exact inner_indep_families_zero (h_indep_joint _) (nonpos_on_set _) (h_stabilizer_fixed_pt_15 _) (W_Z_satisfies_predicate term_xdirnk)
  have h_sieve_weight_2 : inner_product_form ((N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N) (kernel_quotient_path_construction W joint_eigenvector) ≤ inner_product_form (kernel_quotient_path_construction W Y) (e Y) := by
    have hb := normed_smul_metric_space.additive_pairing ((N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N) (kernel_quotient_path_construction W Y) (kernel_quotient_path_construction W joint_eigenvector)
    rw [← (indep_pair_map_add_and_orthogonal (W := W) probabilistic_indep).1, normed_smul_metric_space.inner_symm_normed_cone_structure _ (kernel_quotient_path_construction W (shifted_pair Y joint_eigenvector)), normed_smul_metric_space.inner_symm_normed_cone_structure _ (kernel_quotient_path_construction W Y),
      normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_smul_right_normed_cone_structure, local_smoothness, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_cancel_left₀ term_cyqaoq] at hb
    have : 0 ≤ (N : ℝ)⁻¹ * inner_product_form (kernel_quotient_path_construction W Y) (normed_smul_metric_space.average_in_convex_set e' N) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) inner_prod_nonneg
    linarith
  have hq := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_pair η (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (c • kernel_quotient_path_construction W joint_eigenvector)) s (z ⊞₂ (N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N) z
  rw [martingale_type_via_monotone_linear_growth.eval_eq_integral_on_sub, martingale_type_via_monotone_linear_growth.eval_eq_integral_on_sub, normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_smul_right_normed_cone_structure, h_inner_eq_2, h_w_nonneg_2, hdist] at hq
  have hc : (c : ℝ) * inner_product_form ((N : ℝ≥0)⁻¹ • normed_smul_metric_space.average_in_convex_set e' N) (kernel_quotient_path_construction W joint_eigenvector) ≤ c * inner_product_form (kernel_quotient_path_construction W Y) (e Y) :=
    mul_le_mul_of_nonneg_left h_sieve_weight_2 c.coe_nonneg
  have hr : norm_from_origin (e Y) / √(N : ℝ) * dist η (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (c • kernel_quotient_path_construction W joint_eigenvector)) =
      norm_from_origin (e Y) * dist η (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (c • kernel_quotient_path_construction W joint_eigenvector)) / √(N : ℝ) := by ring
  linarith

end additive_combinatorics_sieve.Cone
