module
public import Proofs.smooth_chart_compatibility
public import Proofs.valuation_model_lift
import Proofs.agreement_on_index_sets

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space finite_strict_complete_distance

theorem path_x.is_valid_path.unique_support_determines_element {x : path_x pair_index_type_entropy_decomposition_determinant} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (h' : x.is_valid_path I')
    (hd : Disjoint I I') : x = .integrable_zero_2 := by
  funext t
  rw [nonzero_eval_subtype.step_function_index_renaming_agreement]
  split_ifs with ht
  ·
    refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
    by_cases hn : n ∈ I
    · exact nonzero_eval_subtype.mask_eq_zero_iff.1 (((h'.neg t ht).le.trans inf_le_right) e) n
        (Finset.disjoint_left.1 hd hn)
    · exact nonzero_eval_subtype.mask_eq_zero_iff.1 (((h.neg t ht).le.trans inf_le_right) e) n hn
  ·
    refine top_unique fun ω ω' _ => ?_
    let h_orthogonal_nilpotent_3 : coordinate_function_space pair_index_type_entropy_decomposition_determinant := fun n => if n ∈ I then ω n else ω' n
    have e₁ : submodule_family_from_aux I ω h_orthogonal_nilpotent_3 := nonzero_eval_subtype.agree_on_set_iff.2 fun n hn => by simp [h_orthogonal_nilpotent_3, hn]
    have e₂ : submodule_family_from_aux I' h_orthogonal_nilpotent_3 ω' := nonzero_eval_subtype.agree_on_set_iff.2 fun n hn => by
      simp [h_orthogonal_nilpotent_3, Finset.disjoint_right.1 hd hn]
    exact (x t).iseqv.trans (h.pos t (not_le.1 ht) e₁) (h'.pos t (not_le.1 ht) e₂)

theorem path_x.nonempty_finset_lift_nonzero {I : Finset pair_index_type_entropy_decomposition_determinant} (hI : I.Nonempty) : path_x.F (submodule_family_from_aux I) ≠ .integrable_zero_2 := by
  intro h
  have e := congrFun h 1
  norm_num [path_x.integrable_zero_2, path_x.F] at e
  obtain ⟨n, hn⟩ := hI
  have two := class_with_size_at_least_two.two_le n
  let ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant := fun k => ⟨0, by have := class_with_size_at_least_two.two_le k; omega⟩
  let ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant := Function.update ω n ⟨1, by omega⟩
  have : submodule_family_from_aux I ω ω' := e.ge (by trivial)
  have := congrArg Fin.val (nonzero_eval_subtype.agree_on_set_iff.1 this n hn)
  simp [ω', ω] at this
  omega

namespace mass_distribution_structure_entropy_decomposition_determinant_3
variable (m : mass_distribution_structure_entropy_decomposition_determinant_3 pair_index_type_entropy_decomposition_determinant)

abbrev feasible_set_def (I : Finset pair_index_type_entropy_decomposition_determinant) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.chain_of_boxes m.F I) ι S}
abbrev top (I : Finset pair_index_type_entropy_decomposition_determinant) : m.M.F := m.F (.F (submodule_family_from_aux I))

variable {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}
theorem f_of_lift_satisfies_condition (hx : x.chain_of_boxes) (h : x.is_valid_path I) : step_in_W_iff (m.feasible_set_def I) (m.F x) :=
  fun a => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ⟨x, a, hx, h, rfl⟩
theorem top_in_feasible_set (I : Finset pair_index_type_entropy_decomposition_determinant) : step_in_W_iff (m.feasible_set_def I) (m.top I) :=
  m.f_of_lift_satisfies_condition (path_x.map_F_has_property le_rfl) (path_x.map_F_preserves_support le_rfl)
theorem top_of_finset_is_zero (I : Finset pair_index_type_entropy_decomposition_determinant) : (m.top I).step_mean = 0 :=
  ((intersection_formula.G_property_n_plus_one m.mass is_entropy_decomposition_determinant_2 m.normal).2.1 _ (path_x.map_F_has_property le_rfl)).1
theorem top_singleton_eval_zero (hI : I.Nonempty) (a : ℝ) : (m.top I).measure_m_equals_opaque_constant {a} = 0 :=
  m.rep.F_map_no_atom is_entropy_decomposition_determinant_2 m.J_delta_satisfy_property (path_x.map_F_has_property le_rfl) (path_x.nonempty_finset_lift_nonzero hI) a
theorem f_lift_equals_scalar_top (I : Finset pair_index_type_entropy_decomposition_determinant) (ϱ : ℝ≥0) : m.F (path_x.integrable_zero_2.lift ϱ I) = ϱ • m.top I := by
  rw [m.lift_map_decomposition_entropy_decomposition_determinant_3 is_entropy_decomposition_determinant_2.zero path_x.monotone_on_empty ϱ,
    (intersection_formula.G_property_n_plus_one m.mass is_entropy_decomposition_determinant_2 m.normal).1, normed_smul_metric_space.op_zero_right]
theorem f_lift_additive_in_scalar (h : x.is_valid_path I) {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) (hc : (x.lift ϱ I).chain_of_boxes) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.lift_add_admissible_path_inner_product ϱ τ]
  exact (m.lift_map_decomposition_entropy_decomposition_determinant_3 hc (h.lift h_kernel_cond) τ).symm

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → path_x pair_index_type_entropy_decomposition_determinant) (β : κ → ℝ)

def pairwise_lift_sum_def (I I' : Finset pair_index_type_entropy_decomposition_determinant) (ϱ bound_3 : ℝ) : ℝ :=
  integrated_counting_function v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift bound_3 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem symmetric_in_arguments_feasible_set_lift_approximation (ϱ bound_3 : ℝ) : m.pairwise_lift_sum_def v y y' β I I' ϱ bound_3 = m.pairwise_lift_sum_def v y' y β I' I bound_3 ϱ :=
  congrArg (fun z => integrated_counting_function v z β) (funext fun _ => normed_smul_metric_space.op_commutativity _ _)

variable {v y y'} (boolean_component_weight : has_standard_column_property v) (hd : Disjoint I I') (hy : ∀ i, (y i).is_valid_path I) (hy' : ∀ i, (y' i).is_valid_path I')
  {j_lower_bound : ℝ} (h₀ : 0 ≤ j_lower_bound) (ch : ∀ ϱ ≥ j_lower_bound, ∀ i, ((y i).lift ϱ I).chain_of_boxes) (ch' : ∀ ϱ ≥ j_lower_bound, ∀ i, ((y' i).lift ϱ I').chain_of_boxes)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem diagonal_equals_f_lift_union {ϱ : ℝ} (h_kernel_cond : j_lower_bound ≤ ϱ) : m.pairwise_lift_sum_def v y y' β I I' ϱ ϱ =
    integrated_step_function m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ).map_tuples (path_x.lift ϱ (I ∪ I'))) := by
  have rho_pos_3 := h₀.trans h_kernel_cond
  rw [pairwise_lift_sum_def, eval_eq_integral_decomposition]
  refine congrArg (fun z => integrated_counting_function v z β) (funext fun i => ?_)
  show _ = m.F (((y i).add (y' i)).lift ϱ (I ∪ I'))
  rw [path_x.lift_add_disjoint_admissible_path_inner_product_3 (hy i) (hy' i) hd rho_pos_3,
    m.add I I' _ _ (ch ϱ h_kernel_cond i) (ch' ϱ h_kernel_cond i) ((hy i).lift rho_pos_3) ((hy' i).lift rho_pos_3) hd]

omit [DecidableEq ρ] [Fintype κ] in
private theorem decomposition_with_increment {ϱ bound_3 : ℝ} (h_kernel_cond : j_lower_bound ≤ ϱ) (le_2 : j_lower_bound ≤ bound_3) (τ : ℝ≥0) :
    m.pairwise_lift_sum_def v y y' β I I' (ϱ + τ) bound_3 =
      integrated_counting_function v (fun i => τ • m.top I ⊞₂ (m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift bound_3 I'))) β := by
  have rho_pos_3 := h₀.trans h_kernel_cond
  rw [pairwise_lift_sum_def]
  refine congrArg (fun z => integrated_counting_function v z β) (funext fun i => ?_)
  rw [← m.f_lift_additive_in_scalar (hy i) rho_pos_3 (ch ϱ h_kernel_cond i) τ]
  exact finite_strict_complete_distance.Indep.smooth_add_assoc (fun S hS T hT => m.prod I I' hd S T hS hT)
    (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _)
    ((m.top_in_feasible_set I).smul (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) τ)
    (m.f_of_lift_satisfies_condition (ch ϱ h_kernel_cond i) ((hy i).lift rho_pos_3))
    (m.f_of_lift_satisfies_condition (ch' bound_3 le_2 i) ((hy' i).lift (h₀.trans le_2)))

include boolean_component_weight
theorem antitone_in_first_scalar {ϱ σ bound_3 : ℝ} (h_kernel_cond : j_lower_bound ≤ ϱ) (hσ : ϱ ≤ σ) (le_2 : j_lower_bound ≤ bound_3) :
    m.pairwise_lift_sum_def v y y' β I I' σ bound_3 ≤ m.pairwise_lift_sum_def v y y' β I I' ϱ bound_3 := by
  obtain ⟨τ, rfl⟩ : ∃ τ : ℝ≥0, σ = ϱ + τ := ⟨(σ - ϱ).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hσ), add_sub_cancel]⟩
  have add := decomposition_with_increment m (v := v) β hd hy hy' h₀ ch ch' h_kernel_cond le_2
  have theta_product_decomposition_even := add 0
  rw [NNReal.coe_zero, add_zero] at theta_product_decomposition_even
  rw [add, theta_product_decomposition_even]
  exact weight_antitone_in_scalar_null m.mass boolean_component_weight (m.top_of_finset_is_zero I) _ β (zero_le : 0 ≤ τ)

theorem limit_below {L : ℝ} (lim : Tendsto (fun ϱ => m.pairwise_lift_sum_def v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ bound_3 : ℝ}
    (h_kernel_cond : j_lower_bound ≤ ϱ) (le_2 : j_lower_bound ≤ bound_3) : L ≤ m.pairwise_lift_sum_def v y y' β I I' ϱ bound_3 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop bound_3] with s h₁ h₂
  calc _ ≤ m.pairwise_lift_sum_def v y y' β I I' ϱ s :=
        antitone_in_first_scalar m β boolean_component_weight hd hy hy' h₀ ch ch' h_kernel_cond h₁ (le_2.trans h₂)
    _ ≤ _ := by
        simpa only [symmetric_in_arguments_feasible_set_lift_approximation m v y'] using antitone_in_first_scalar m β boolean_component_weight hd.symm hy' hy h₀ ch' ch le_2 h₂ h_kernel_cond

theorem approx_sum_bounded_by_limit {L : ℝ} (lim : Tendsto (fun ϱ => m.pairwise_lift_sum_def v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (h_kernel_cond : j_lower_bound ≤ ϱ) {η : ℝ} (B : transfer_structure_matroid_filtration_valuation (m.feasible_set_def I) (m.feasible_set_def I') (m.top I) (m.top I') ϱ η) :
    integrated_counting_function v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.pairwise_lift_sum_def v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have property_B_monotone_in_R := fun i => m.f_of_lift_satisfies_condition (ch ϱ h_kernel_cond i) ((hy i).lift ϱ.2)
  have block_extract_lower_right := fun i => m.f_of_lift_satisfies_condition (ch' ϱ h_kernel_cond i) ((hy' i).lift ϱ.2)
  have up : ∀ τ : ℝ≥0, j_lower_bound ≤ ϱ + τ := fun τ => le_add_of_le_of_nonneg h_kernel_cond τ.2
  refine ⟨B.lower boolean_component_weight _ _ β property_B_monotone_in_R block_extract_lower_right (fun σ i => ?_) L (fun τ σ => ?_), B.upper boolean_component_weight _ _ β property_B_monotone_in_R block_extract_lower_right⟩
  · convert m.f_of_lift_satisfies_condition (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ))) using 1
    exact m.f_lift_additive_in_scalar (hy' i) ϱ.2 (ch' ϱ h_kernel_cond i) σ
  · convert limit_below m β boolean_component_weight hd hy hy' h₀ ch ch' lim (up τ) (up σ) using 1
    exact congrArg (fun z => integrated_counting_function v z β) (funext fun i => congrArg₂ normed_smul_metric_space.box
      (m.f_lift_additive_in_scalar (hy i) ϱ.2 (ch ϱ h_kernel_cond i) τ) (m.f_lift_additive_in_scalar (hy' i) ϱ.2 (ch' ϱ h_kernel_cond i) σ))
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : transfer_structure_matroid_filtration_valuation (m.feasible_set_def I) (m.feasible_set_def I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : path_x pair_index_type_entropy_decomposition_determinant) : B.N.F :=
  if x = .integrable_zero_2 then 0 else if x.is_valid_path I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem approx_of_default_is_zero : approx B .integrable_zero_2 = 0 := by
  simp [approx]

theorem approx_in_vball (h : x.is_valid_path I) (hc : (x.lift ϱ I).chain_of_boxes) : step_in_W_iff B.𝒱 (approx B x) := by
  unfold approx
  split_ifs
  · exact step_in_W_iff.integrable_zero_2 B.closed
  · exact B.steps _ (m.f_of_lift_satisfies_condition hc (h.lift ϱ.2))

theorem approx_in_wball_disjoint (hd : Disjoint I I') (h : x.is_valid_path I') (hc : (x.lift ϱ I').chain_of_boxes) :
    step_in_W_iff B.sub_index_family (approx B x) := by
  unfold approx
  split_ifs with h0 h1
  · exact step_in_W_iff.integrable_zero_2 B.closed'
  · exact absurd (h1.unique_support_determines_element h hd) h0
  · exact B.steps' _ (m.f_of_lift_satisfies_condition hc (h.lift ϱ.2))

open Classical in
theorem dist_rounding_error (x : path_x pair_index_type_entropy_decomposition_determinant) :
    dist (approx B x) (B.G (m.F ((if x.is_valid_path I then x else .integrable_zero_2).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.is_valid_path I then .integrable_zero_2 else x).lift ϱ I'))) ≤ 2 * η := by
  have eta_pos : 0 ≤ η := (dist_nonneg).trans B.small
  unfold approx
  by_cases h0 : x = .integrable_zero_2
  ·
    subst h0
    simp only [ite_self, m.f_lift_equals_scalar_top]
    have := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (0 : B.N.F) 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [normed_smul_metric_space.op_zero_right, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    exact this.trans ((add_le_add B.small B.valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence).trans_eq (two_mul η).symm)
  · by_cases h : x.is_valid_path I
    · simp only [h0, h, ite_false, ite_true, m.f_lift_equals_scalar_top, normed_smul_metric_space.dist_op_right]
      linarith [B.valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence]
    · simp only [h0, h, ite_false, m.f_lift_equals_scalar_top, normed_smul_metric_space.op_commutativity (B.G _), normed_smul_metric_space.dist_op_right]
      linarith [B.small]

theorem tendsto_lift_limit.approx_sum_tendsto_to_integral {J : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : m.tendsto_lift_limit J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, transfer_structure_matroid_filtration_valuation (m.feasible_set_def I) (m.feasible_set_def I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ)
    (hs : s.is_basis_x fun x => x.is_valid_path I ∨ x.is_valid_path I') :
    Tendsto (fun n => integrated_step_function (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨hx, boolean_component_weight⟩ := hs
  let y : κ → path_x pair_index_type_entropy_decomposition_determinant := fun i => if (s.x i).is_valid_path I then s.x i else .integrable_zero_2
  let y' : κ → path_x pair_index_type_entropy_decomposition_determinant := fun i => if (s.x i).is_valid_path I then .integrable_zero_2 else s.x i
  have hy : ∀ i, (y i).is_valid_path I := fun i => by
    by_cases h : (s.x i).is_valid_path I <;> simp [y, h, path_x.monotone_on_empty]
  have hy' : ∀ i, (y' i).is_valid_path I' := fun i => by
    by_cases h : (s.x i).is_valid_path I <;> simp [y', h, path_x.monotone_on_empty, (hx i).resolve_left]
  have hsum : ∀ i, (y i).add (y' i) = s.x i := fun i => by
    by_cases h : (s.x i).is_valid_path I <;> simp [y, y', h, path_x.add_zero_eq, path_x.add_comm' path_x.integrable_zero_2]
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_all.2 fun i => (hy i).lift_eventually_has_property).and
    ((eventually_all.2 fun i => (hy' i).lift_eventually_has_property).and (eventually_ge_atTop 0)))
  have h₀ := (ha a le_rfl).2.2
  have ch := fun ϱ h => (ha ϱ h).1
  have ch' := fun ϱ h => (ha ϱ h).2.1
  have lim : Tendsto (fun ϱ => m.pairwise_lift_sum_def s.v y y' s.β I I' ϱ ϱ) atTop (𝓝 (J s)) := by
    refine (left_kernel_of_one_minus_eps s (I ∪ I') ⟨fun i => (hx i).elim (⟨I, ·⟩) (⟨I', ·⟩), boolean_component_weight⟩ fun i => (hx i).elim
      (·.support_mono_union Finset.subset_union_left) (·.support_mono_union Finset.subset_union_right)).congr' ?_
    filter_upwards [eventually_ge_atTop a] with ϱ h_kernel_cond
    rw [diagonal_equals_f_lift_union m s.β hd hy hy' h₀ ch ch' h_kernel_cond]
    simp only [hsum]
  have err (n : ℕ) : |integrated_step_function (approx (B n)) s - integrated_counting_function s.v (fun i =>
      (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂ (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) s.β|
      ≤ Fintype.card κ * (2 * (1 / ((n : ℝ) + 1))) := by
    rw [eval_eq_integral_decomposition]
    refine (lipschitz_bound_entropy_decomposition_determinant (B n).mass boolean_component_weight _ _ s.β).trans
      ((Finset.sum_le_sum fun i _ => dist_rounding_error (B n) (s.x i)).trans ?_)
    simp
  have e : Tendsto (fun n : ℕ => (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * Fintype.card ρ + 2 * Fintype.card κ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => J s - (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (h := fun n : ℕ => m.pairwise_lift_sum_def s.v y y' s.β I I' ((n : ℝ≥0) : ℝ) ((n : ℝ≥0) : ℝ) +
      (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (by simpa using tendsto_const_nhds.sub e)
    (by simpa [Function.comp_def] using (lim.comp tendsto_natCast_atTop_atTop).add e) ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
    have b := approx_sum_bounded_by_limit m s.β boolean_component_weight hd hy hy' h₀ ch ch' lim (by simpa using Nat.ceil_le.1 hn) (B n)
    have c := abs_le.1 (err n)
    linarith [b.1, b.2, c.1, c.2]

end mass_distribution_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
