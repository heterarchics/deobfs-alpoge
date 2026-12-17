module

public import Proofs.valuation_rank_lattice
import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace lipschitz_evaluation_approximation_bounds
open valued_lattice iteration_data
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem Q_succ_recurrence (Λ : chain_threshold_structure K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [chain_threshold_structure.Q, pow_succ']

theorem Q_positive_lipschitz_evaluation_approximation_bounds (Λ : chain_threshold_structure K) (f : ℕ) : (0 : ℝ) < Λ.Q f := Λ.q_positive f

theorem complement_det_nonzero (s : OnePoint K) : (one_point_to_matrix_matrix_step_filtration_foundations s).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero

theorem pullback_ratio_invariance (𝔟 : integral_element_structure M) (f : ℕ) : (𝔟.pull Λ).bound_sum_involving_T6 / Λ.Q (f + 1) = 𝔟.bound_sum_involving_T6 / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [(𝔟.pull_scales Λ).2.2, Q_succ_recurrence, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem pull_succ_eq (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).normalized_birkhoff_sum Λ (f + 1) s z = 𝔟.normalized_birkhoff_sum Λ f s z := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [integral_element_structure.normalized_birkhoff_sum, integral_element_structure.normalized_birkhoff_sum, Q_succ_recurrence, mul_smul, integral_element_structure.bessel_pull_scaling, chain_threshold_structure.frobenius_up_succ_commutes, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_mul_left _ _ hq]

variable [Infinite K]

theorem gen_sub_iterate {f g : ℕ} {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.bound_sum_involving_T6 / Λ.Q g = 𝔟.bound_sum_involving_T6 / Λ.Q f ∧ ∀ s z, 𝔠.normalized_birkhoff_sum Λ g s z = 𝔟.normalized_birkhoff_sum Λ f s z := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg, con⟩ := ih
    exact ⟨𝔠.pull Λ, _, (pull_preserves_algebra_map_witt_vector_filtration_main _ hc).trans e, (pullback_ratio_invariance 𝔠 _).trans deg,
      fun s z => (pull_succ_eq 𝔠 _ s z).trans (con s z)⟩

theorem iff_le_lipschitz_evaluation_approximation_bounds {x : iteration_data Λ M} {f : ℕ} {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) {ε : ℝ} :
    witt_congruence_pair Λ x.1 f 𝔟 ε ↔ discr_abs_ge_one x (gen Λ f 𝔟 h) ≤ ε :=
  (and_iff_right h).trans (dist_le_iff_pointwise x (gen Λ f 𝔟 h) ε).symm

theorem sup_gen_decomposition (S : M.Sub Unit) : const_nat_is_pred Λ S = gen Λ 0 (integral_element_structure.const S) (integral_element_structure.const_bounded_density_zero S).1 :=
  iteration_data.ext fun _ => (integral_element_structure.const_eval_eq S _).symm

def def_lipschitz_evaluation_approximation_bounds (x : iteration_data Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : integral_element_structure M) (_ : witt_congruence_pair Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.bound_sum_involving_T6 / Λ.Q f)

omit [Infinite K] in
theorem as_sup (x : iteration_data Λ M) : bound_sum_involving_T6 x = ⨆ ε ∈ Set.Ioi (0 : ℝ), def_lipschitz_evaluation_approximation_bounds x ε := rfl

theorem bound_lipschitz_evaluation_approximation_bounds {x : iteration_data Λ M} {f : ℕ} {𝔟 : integral_element_structure M} {h : 𝔟.bdd_above_condition} {ε : ℝ} (of_target : discr_abs_ge_one x (gen Λ f 𝔟 h) ≤ ε) :
    def_lipschitz_evaluation_approximation_bounds x ε ≤ ENNReal.ofReal (𝔟.bound_sum_involving_T6 / Λ.Q f) :=
  iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((iff_le_lipschitz_evaluation_approximation_bounds h).2 of_target) le_rfl))

theorem norm_of_generated_bounded (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : bound_sum_involving_T6 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.bound_sum_involving_T6 / Λ.Q f) :=
  iSup₂_le fun _ hε => bound_lipschitz_evaluation_approximation_bounds (h := h) ((dist_self_eq_zero_modular_lattice_metric _).trans_le hε.le)

theorem approximation_by_integral_element_gaussian_theta_transformations (x : iteration_data Λ M) (hx : bound_sum_involving_T6 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, discr_abs_ge_one x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.bound_sum_involving_T6 / Λ.Q g ≤ (bound_sum_involving_T6 x).toReal + ε := by
  have lt : def_lipschitz_evaluation_approximation_bounds x ε < ENNReal.ofReal ((bound_sum_involving_T6 x).toReal + ε) :=
    calc def_lipschitz_evaluation_approximation_bounds x ε ≤ bound_sum_involving_T6 x := le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (bound_sum_involving_T6 x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [def_lipschitz_evaluation_approximation_bounds, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, of_target, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, truncation_totalDegree_bound, -⟩ := gen_sub_iterate (Λ := Λ) of_target.1 hg
  exact ⟨𝔠, hc, e ▸ (iff_le_lipschitz_evaluation_approximation_bounds of_target.1).1 of_target,
    truncation_totalDegree_bound ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le⟩

theorem le_of_covers {x : iteration_data Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, discr_abs_ge_one x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.bound_sum_involving_T6 / Λ.Q f ≤ c + ε) : bound_sum_involving_T6 x ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, of_target, deg⟩ := h (min ε δ) (lt_min hε hδ)
  calc def_lipschitz_evaluation_approximation_bounds x ε ≤ ENNReal.ofReal (𝔟.bound_sum_involving_T6 / Λ.Q f) := bound_lipschitz_evaluation_approximation_bounds (of_target.trans (min_le_left ..))
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem limit_bound (x : ℕ → iteration_data Λ M) (y : iteration_data Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => discr_abs_ge_one (x i) y) atTop (𝓝 0))
    (hc : ∀ i, bound_sum_involving_T6 (x i) ≤ c) : bound_sum_involving_T6 y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | fin
  · exact le_top
  refine (le_of_covers fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal fin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, of_target, deg⟩ := (approximation_by_integral_element_gaussian_theta_transformations (x i) (ne_top_of_le_ne_top fin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [triangle_inequality_relation y (x i) (gen Λ f 𝔟 hb), dist_comm_modular_lattice_metric_2 y (x i)]
  · linarith [ENNReal.toReal_mono fin (hc i)]

theorem add_bound_lipschitz_evaluation_approximation_bounds {u v : iteration_data Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, discr_abs_ge_one u (gen Λ f 𝔞 ha) ≤ ε ∧ discr_abs_ge_one v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.bound_sum_involving_T6 / Λ.Q f + 𝔟.bound_sum_involving_T6 / Λ.Q f + r ≤ c + ε) : bound_sum_involving_T6 u + bound_sum_involving_T6 v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  rw [as_sup, as_sup, add_assoc, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε hε => ?_
  rw [add_left_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε' hε' => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, fin_function_fin_equiv_combinatorics, deg⟩ := h (min (min ε ε') δ) (lt_min (lt_min hε hε') hδ)
  have depth_dist_bound := div_nonneg 𝔞.density_nonneg_filtration_winding_number_lattice (Q_positive_lipschitz_evaluation_approximation_bounds Λ f).le
  have h_basis_le := div_nonneg 𝔟.density_nonneg_filtration_winding_number_lattice (Q_positive_lipschitz_evaluation_approximation_bounds Λ f).le
  calc def_lipschitz_evaluation_approximation_bounds v ε' + (def_lipschitz_evaluation_approximation_bounds u ε + ENNReal.ofReal r)
      ≤ ENNReal.ofReal (𝔟.bound_sum_involving_T6 / Λ.Q f) + (ENNReal.ofReal (𝔞.bound_sum_involving_T6 / Λ.Q f) + ENNReal.ofReal r) :=
        add_le_add (bound_lipschitz_evaluation_approximation_bounds (fin_function_fin_equiv_combinatorics.trans ((min_le_left ..).trans (min_le_right ..))))
          (add_le_add_left (bound_lipschitz_evaluation_approximation_bounds (nu.trans ((min_le_left ..).trans (min_le_left ..)))) _)
    _ = ENNReal.ofReal (𝔟.bound_sum_involving_T6 / Λ.Q f + (𝔞.bound_sum_involving_T6 / Λ.Q f + r)) := by
        rw [ENNReal.ofReal_add h_basis_le (add_nonneg depth_dist_bound hr), ENNReal.ofReal_add depth_dist_bound hr]
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (min ε ε') δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem sup_inf_bound {x y : iteration_data Λ M} {f : ℕ} {𝔞 𝔟 : integral_element_structure M} {ha : 𝔞.bdd_above_condition} {hb : 𝔟.bdd_above_condition} {η : ℝ}
    (iterate_99 : discr_abs_ge_one x (gen Λ f 𝔞 ha) ≤ η) (ny : discr_abs_ge_one y (gen Λ f 𝔟 hb) ≤ η) :
    discr_abs_ge_one (x ⊔ y) (gen Λ f _ (ha.merge_two_families hb)) ≤ 2 * η ∧ discr_abs_ge_one (x ⊓ y) (gen Λ f _ (ha.combine_x hb)) ≤ 2 * η := by
  have := val_pair_four_element_ineq x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← gen_sup_distributes, ← gen_inf_distributes] at this
  constructor <;> linarith [symmetric_rel_nonneg (x ⊔ y) (gen Λ f _ (ha.merge_two_families hb)), symmetric_rel_nonneg (x ⊓ y) (gen Λ f _ (ha.combine_x hb))]

omit [Infinite K] in
private theorem ennreal_ofReal_add_eq_add {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]

theorem norm_submodular_inequality_complete_lattice_valuation_rank_2 (x y : iteration_data Λ M) : bound_sum_involving_T6 (x ⊔ y) + bound_sum_involving_T6 (x ⊓ y) ≤ bound_sum_involving_T6 x + bound_sum_involving_T6 y := by
  rcases eq_or_ne (bound_sum_involving_T6 x + bound_sum_involving_T6 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  rw [← ennreal_ofReal_add_eq_add hx hy, ← add_zero (bound_sum_involving_T6 (x ⊔ y) + _), ← ENNReal.ofReal_zero]
  refine add_bound_lipschitz_evaluation_approximation_bounds le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, iterate_99, standard_derivative_on_ratfunc⟩, 𝔟, hb, ny, vanishing_on_invertible_R_matrices⟩ :=
    ((approximation_by_integral_element_gaussian_theta_transformations x hx (half_pos hε)).and (approximation_by_integral_element_gaussian_theta_transformations y hy (half_pos hε))).exists
  obtain ⟨excluded_index, upper_triangular_forces_zero_column⟩ := sup_inf_bound iterate_99 ny
  have drop := div_le_div_of_nonneg_right (integral_element_structure.drop ha hb ∅) (Q_positive_lipschitz_evaluation_approximation_bounds Λ f).le
  rw [Finset.sum_empty, add_zero, add_div, add_div] at drop
  exact ⟨f, _, _, _, _, by linarith, by linarith, by linarith⟩

theorem val_meet_bound (x y : iteration_data Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (x1_val_eq s _).ge.trans (val_monotone_modular_lattice_metric_2 ((ev s).monotone.map_inf_le x y))

theorem drop (x y : iteration_data (chain_threshold_structure.one_2 K) M) (T : Finset (OnePoint K)) :
    bound_sum_involving_T6 (x ⊔ y) + bound_sum_involving_T6 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ bound_sum_involving_T6 x + bound_sum_involving_T6 y := by
  rcases eq_or_ne (bound_sum_involving_T6 x + bound_sum_involving_T6 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (val_meet_bound x y s)
  rw [← ennreal_ofReal_add_eq_add hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine add_bound_lipschitz_evaluation_approximation_bounds (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, iterate_99, standard_derivative_on_ratfunc⟩, 𝔟, hb, ny, vanishing_on_invertible_R_matrices⟩ := ((approximation_by_integral_element_gaussian_theta_transformations x hx hη).and (approximation_by_integral_element_gaussian_theta_transformations y hy hη)).exists
  obtain ⟨excluded_index, upper_triangular_forces_zero_column⟩ := sup_inf_bound iterate_99 ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (finite_strict_complete_distance.r_log_bound (M := M) (𝔞.ef (scaled_y0 s) ⊓ 𝔟.ef (scaled_y0 s)) - (𝔞.combine_x 𝔟).rank_in_subset) + 4 * η := fun s _ => by
    have h₁ := (dist_le_iff_pointwise ..).1 iterate_99 s
    have h₂ := (dist_le_iff_pointwise ..).1 ny s
    simp only [gen, integral_element_structure.at, chain_threshold_structure.frobenius_fixes_one_point] at h₁ h₂
    have h₃ := val_pair_four_element_ineq (x.1 s) (𝔞.ef (scaled_y0 s)) (y.1 s) (𝔟.ef (scaled_y0 s))
    have h₄ := (abs_le.1 (abs_val_diff_le_dist_modular_lattice_metric_2 (x.1 s ⊓ y.1 s) (𝔞.ef (scaled_y0 s) ⊓ 𝔟.ef (scaled_y0 s)))).2
    have h₅ := (abs_le.1 ((abs_val_diff_le_dist_modular_lattice_metric_2 _ _).trans upper_triangular_forces_zero_column)).1
    rw [gen_val_eq_basis_val] at h₅
    rw [← finite_strict_complete_distance.val_unfold]
    linarith [symmetric_rel_nonneg (x.1 s ⊔ y.1 s) (𝔞.ef (scaled_y0 s) ⊔ 𝔟.ef (scaled_y0 s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, excluded_index.trans (by linarith), upper_triangular_forces_zero_column.trans (by linarith), ?_⟩
  simp only [chain_threshold_structure.Q_trivial_eq_one, NNReal.coe_one, div_one] at standard_derivative_on_ratfunc vanishing_on_invertible_R_matrices ⊢
  linarith [integral_element_structure.drop ha hb T]

end lipschitz_evaluation_approximation_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
