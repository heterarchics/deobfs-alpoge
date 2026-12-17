module

public import Proofs.chart_filtration_step
public import Proofs.valuation_model_lift
import Proofs.index_agreement_congruence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space finite_strict_complete_distance

theorem path_x.is_valid_path.support_unique_on_disjoint_finsets {x : path_x pair_index_type_entropy_decomposition_determinant} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (h' : x.is_valid_path I')
    (hd : Disjoint I I') : x = .zero_2 := by
  have h₀ := h.stab_inter h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [nonzero_eval_subtype.step_function_index_renaming_agreement]
  split_ifs with ht
  · rw [h₀.neg t ht, nonzero_eval_subtype.empty_eq_bot_index_renaming_agreement_2, inf_bot_eq]
  · exact top_unique (nonzero_eval_subtype.empty_eq_top_index_renaming_agreement_2.ge.trans (h₀.pos t (not_le.1 ht)))

theorem path_x.f_of_nonempty_ne_zero {I : Finset pair_index_type_entropy_decomposition_determinant} (hI : I.Nonempty) : path_x.F (setoid_ker_on_subset I) ≠ .zero_2 := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁ : setoid_ker_on_subset I = ⊤ := by simpa [path_x.F, path_x.zero_2, zero_lt_one.not_ge] using congrFun e 1
  have h₂ : setoid_ker_on_subset I (fun _ => 0) fun k => ⟨1, class_with_size_at_least_two.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using nonzero_eval_subtype.agrees_on_finset_iff.1 h₂ n hn

namespace mass_distribution_structure_entropy_decomposition_determinant_3
variable (m : mass_distribution_structure_entropy_decomposition_determinant_3 pair_index_type_entropy_decomposition_determinant)

abbrev feasible_set_def (I : Finset pair_index_type_entropy_decomposition_determinant) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.shift_admissible_point m.F I) ι S}
abbrev top (I : Finset pair_index_type_entropy_decomposition_determinant) : m.M.F := m.F (.F (setoid_ker_on_subset I))

variable {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}
theorem feasible_for_f_of_support (hx : x.shift_admissible_point) (h : x.is_valid_path I) : step_in_W_iff (m.feasible_set_def I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
theorem top_in_feasible_set (I : Finset pair_index_type_entropy_decomposition_determinant) : step_in_W_iff (m.feasible_set_def I) (m.top I) :=
  m.feasible_for_f_of_support (path_x.F_preserves_property_admissible_path_inner_product le_rfl) (path_x.F_preserves_support le_rfl)
theorem measure_of_indicator_vanishes (I : Finset pair_index_type_entropy_decomposition_determinant) : (m.top I).step_mean = 0 :=
  (m.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_2 m.J_delta_satisfy (path_x.F_preserves_property_admissible_path_inner_product le_rfl)).1
theorem top_singleton_eval_zero (hI : I.Nonempty) (a : ℝ) : (m.top I).C_measure_equals {a} = 0 :=
  m.rep.no_atom_at_point is_closed_entropy_decomposition_determinant_2 m.J_delta_satisfy (path_x.F_preserves_property_admissible_path_inner_product le_rfl) (path_x.f_of_nonempty_ne_zero hI) a
theorem lift_f_equals_smul_top (I : Finset pair_index_type_entropy_decomposition_determinant) (ϱ : ℝ≥0) : m.F (path_x.zero_2.lift ϱ I) = ϱ • m.top I := by
  rw [m.lift_map_decomposition_entropy_decomposition_determinant_2 is_closed_entropy_decomposition_determinant_2.zero path_x.is_mono, m.rep.zero, infop_zero_right]
theorem lift_additivity_feasible_set_lift_approximation (h : x.is_valid_path I) {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) (hc : (x.lift ϱ I).shift_admissible_point) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.lift_add_height, m.lift_map_decomposition_entropy_decomposition_determinant_2 hc (h.lift h_kernel_cond)]

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → path_x pair_index_type_entropy_decomposition_determinant) (β : κ → ℝ)

def pairwise_lift_sum_def (I I' : Finset pair_index_type_entropy_decomposition_determinant) (ϱ bound_2 : ℝ) : ℝ :=
  integrated_counting_function v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift bound_2 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem pairwise_lift_sum_symmetric (ϱ bound_2 : ℝ) : m.pairwise_lift_sum_def v y y' β I I' ϱ bound_2 = m.pairwise_lift_sum_def v y' y β I' I bound_2 ϱ := by
  simp only [pairwise_lift_sum_def, add2_comm (m.F ((y _).lift ϱ I))]

variable {v y y'} (boolean_component_weight : has_standard_column_property v) (hd : Disjoint I I') (hy : ∀ i, (y i).is_valid_path I) (hy' : ∀ i, (y' i).is_valid_path I')
  {j_lower_bound : ℝ} (h₀ : 0 ≤ j_lower_bound) (ch : ∀ ϱ ≥ j_lower_bound, ∀ i, ((y i).lift ϱ I).shift_admissible_point) (ch' : ∀ ϱ ≥ j_lower_bound, ∀ i, ((y' i).lift ϱ I').shift_admissible_point)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem equal_params_lift_sum_equals_lift_of_sum {ϱ : ℝ} (h_kernel_cond : j_lower_bound ≤ ϱ) : m.pairwise_lift_sum_def v y y' β I I' ϱ ϱ =
    integrated_step_function m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ).map_tuples (path_x.lift ϱ (I ∪ I'))) := by
  rw [integral_equiv_reindex, pairwise_lift_sum_def]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ h_kernel_cond i) (ch' ϱ h_kernel_cond i) ((hy i).lift (h₀.trans h_kernel_cond)) ((hy' i).lift (h₀.trans h_kernel_cond)) hd,
    ← path_x.lift_add_disjoint_admissible_path_inner_product_2 (hy i) (hy' i) hd (h₀.trans h_kernel_cond)]
  rfl

include boolean_component_weight
theorem lift_sum_antitone_in_first_param {ϱ σ bound_2 : ℝ} (h_kernel_cond : j_lower_bound ≤ ϱ) (hσ : ϱ ≤ σ) (le_2 : j_lower_bound ≤ bound_2) :
    m.pairwise_lift_sum_def v y y' β I I' σ bound_2 ≤ m.pairwise_lift_sum_def v y y' β I I' ϱ bound_2 := by
  lift σ - ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl : σ = ϱ + τ := by rw [hτ]; ring
  have h := height_sub_additive_bound m.mass boolean_component_weight (τ • m.top I) (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift bound_2 I')) β
  rw [step_function_structure_entropy_decomposition_determinant.mass_smul, measure_of_indicator_vanishes, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [pairwise_lift_sum_def]
  congr 1
  funext i
  rw [← m.lift_additivity_feasible_set_lift_approximation (hy i) (h₀.trans h_kernel_cond) (ch ϱ h_kernel_cond i)]
  exact Indep.add_assoc_under_relation (m.prod.indep_pair_indep hd) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _)
    ((m.top_in_feasible_set I).smul (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) τ) (m.feasible_for_f_of_support (ch ϱ h_kernel_cond i) ((hy i).lift (h₀.trans h_kernel_cond)))
    (m.feasible_for_f_of_support (ch' bound_2 le_2 i) ((hy' i).lift (h₀.trans le_2)))

theorem limit_le_value {L : ℝ} (lim : Tendsto (fun ϱ => m.pairwise_lift_sum_def v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ bound_2 : ℝ}
    (h_kernel_cond : j_lower_bound ≤ ϱ) (le_2 : j_lower_bound ≤ bound_2) : L ≤ m.pairwise_lift_sum_def v y y' β I I' ϱ bound_2 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop bound_2] with σ h h'
  refine (m.lift_sum_antitone_in_first_param β boolean_component_weight hd hy hy' h₀ ch ch' h_kernel_cond h (le_2.trans h')).trans ?_
  rw [pairwise_lift_sum_symmetric, m.pairwise_lift_sum_symmetric v y]
  exact m.lift_sum_antitone_in_first_param β boolean_component_weight hd.symm hy' hy h₀ ch' ch le_2 h' h_kernel_cond

theorem approximation_in_interval {L : ℝ} (lim : Tendsto (fun ϱ => m.pairwise_lift_sum_def v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (h_kernel_cond : j_lower_bound ≤ ϱ) {η : ℝ} (B : transfer_structure_matroid_filtration_valuation (m.feasible_set_def I) (m.feasible_set_def I') (m.top I) (m.top I') ϱ η) :
    integrated_counting_function v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.pairwise_lift_sum_def v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have s := fun i => m.feasible_for_f_of_support (ch ϱ h_kernel_cond i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.feasible_for_f_of_support (ch' ϱ h_kernel_cond i) ((hy' i).lift ϱ.coe_nonneg)
  have up : ∀ σ : ℝ≥0, j_lower_bound ≤ ϱ + σ := fun σ => h_kernel_cond.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower boolean_component_weight _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper boolean_component_weight _ _ β s s'⟩
  · rw [m.lift_additivity_feasible_set_lift_approximation (hy' i) ϱ.coe_nonneg (ch' ϱ h_kernel_cond i)]
    exact m.feasible_for_f_of_support (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.lift_additivity_feasible_set_lift_approximation (hy i) ϱ.coe_nonneg (ch ϱ h_kernel_cond i),
      fun i => m.lift_additivity_feasible_set_lift_approximation (hy' i) ϱ.coe_nonneg (ch' ϱ h_kernel_cond i)]
    exact m.limit_le_value β boolean_component_weight hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : transfer_structure_matroid_filtration_valuation (m.feasible_set_def I) (m.feasible_set_def I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : path_x pair_index_type_entropy_decomposition_determinant) : B.N.F :=
  if x = .zero_2 then 0 else if x.is_valid_path I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem approx_special_is_zero : approx B .zero_2 = 0 := ite_eq_left rfl

theorem approx_in_V_for_I (h : x.is_valid_path I) (hc : (x.lift ϱ I).shift_admissible_point) : step_in_W_iff B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.zero_2 B.closed, B.steps _ (m.feasible_for_f_of_support hc (h.lift ϱ.coe_nonneg))]

theorem approx_in_V_for_I_prime (hd : Disjoint I I') (h : x.is_valid_path I') (hc : (x.lift ϱ I').shift_admissible_point) :
    step_in_W_iff B.sub_index_family (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.zero_2 B.closed', absurd (h₁.support_unique_on_disjoint_finsets h hd) h₀,
    B.steps' _ (m.feasible_for_f_of_support hc (h.lift ϱ.coe_nonneg))]

open Classical in
theorem approx_close_to_combined (x : path_x pair_index_type_entropy_decomposition_determinant) :
    dist (approx B x) (B.G (m.F ((if x.is_valid_path I then x else .zero_2).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.is_valid_path I then .zero_2 else x).lift ϱ I'))) ≤ 2 * η := by
  have h₁ := B.small
  have h₂ := B.valuation_bound_via_invertible_matrix
  have h₃ := (norm_nonneg_normed_cone_structure_2 _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := shift_isometry 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [infop_zero_right, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [lift_f_equals_smul_top, lift_f_equals_smul_top]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ path_x.is_mono) h
  · rw [lift_f_equals_smul_top, dist_self_add_eq_norm]; linarith
  · rw [lift_f_equals_smul_top, add2_comm, dist_self_add_eq_norm]; linarith

theorem tendsto_lift_limit.tendsto_approx_to_J {J : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : m.tendsto_lift_limit J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, transfer_structure_matroid_filtration_valuation (m.feasible_set_def I) (m.feasible_set_def I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ)
    (hs : s.good_hypotheses fun x => x.is_valid_path I ∨ x.is_valid_path I') :
    Tendsto (fun n => integrated_step_function (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have boolean_component_weight : has_standard_column_property v := hs.2
  set y : κ → path_x pair_index_type_entropy_decomposition_determinant := fun i => if (x i).is_valid_path I then x i else .zero_2 with hy₀
  set y' : κ → path_x pair_index_type_entropy_decomposition_determinant := fun i => if (x i).is_valid_path I then .zero_2 else x i with def_y_prime
  have hy : ∀ i, (y i).is_valid_path I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, path_x.is_mono]
  have hy' : ∀ i, (y' i).is_valid_path I' := fun i => by
    simp only [def_y_prime]; split_ifs with h
    exacts [path_x.is_mono, (hs.1 i).resolve_left h]
  have sum : (fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, def_y_prime]; split_ifs
    exacts [path_x.add_zero_right _, (path_x.add_comm' _ _).trans (path_x.add_zero_right _)]
  have on : zeta_function_structure.is_pull_family ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨j_lower_bound, h_eventually_bound_2⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => (hy i).lift_eventually_satisfies).and
      (eventually_all.2 fun i => (hy' i).lift_eventually_satisfies)))
  have h₀ := (h_eventually_bound_2 j_lower_bound le_rfl).1
  have ch := fun ϱ h => (h_eventually_bound_2 ϱ h).2.1
  have ch' := fun ϱ h => (h_eventually_bound_2 ϱ h).2.2
  have lim : Tendsto (fun ϱ => m.pairwise_lift_sum_def v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (left_kernel_of_one_minus_eps ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, boolean_component_weight⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop j_lower_bound] with ϱ h_kernel_cond
    rw [m.equal_params_lift_sum_equals_lift_of_sum β hd hy hy' h₀ ch ch' h_kernel_cond, sum]
  have err : Tendsto (fun n : ℕ => 2 * (Fintype.card ρ + Fintype.card κ : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (Fintype.card ρ + Fintype.card κ : ℝ))
  have of_target : ∀ n : ℕ, |integrated_step_function (approx (B n)) ⟨v, x, β⟩ - integrated_counting_function v (fun i => (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂
      (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) β| ≤ Fintype.card κ * (2 * (1 / (n + 1))) := fun n => by
    rw [integral_equiv_reindex]
    refine (weighted_sum_lipschitz (B n).mass boolean_component_weight _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => approx_close_to_combined (B n) (x i)
  have cubic_growth_dominance : ∀ᶠ n : ℕ in atTop, j_lower_bound ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop j_lower_bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [cubic_growth_dominance] with n hn
    have h₁ := (m.approximation_in_interval β boolean_component_weight hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (of_target n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [cubic_growth_dominance] with n hn
    have h₁ := (m.approximation_in_interval β boolean_component_weight hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (of_target n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith

end mass_distribution_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
