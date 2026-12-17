module

public import Proofs.dual_step_valuation

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

variable {x x' : step_function_structure_entropy_decomposition_determinant L}

theorem step_decomposition_iff (h : is_orthogonal_pair x x') (z : step_function_structure_entropy_decomposition_determinant L) : is_fixed_by_group_element x x' z ↔ inner_product_form z x + inner_product_form z x' = 0 := by
  have split : ∀ a, (inner_product_form (is_unit_of_is_unit_submodule (z.step a)) x - if a ≤ 0 then x.step_mean else 0) +
      (inner_product_form (is_unit_of_is_unit_submodule (z.step a)) x' - if a ≤ 0 then x'.step_mean else 0) =
      inner_product_form (is_unit_of_is_unit_submodule (z.step a)) x + inner_product_form (is_unit_of_is_unit_submodule (z.step a)) x' := fun a => by
    rw [dual_value_negation h]
    split_ifs <;> ring
  have int : Integrable fun a => inner_product_form (is_unit_of_is_unit_submodule (z.step a)) x + inner_product_form (is_unit_of_is_unit_submodule (z.step a)) x' :=
    ((step_difference_integrable_orthogonal_pair_lattice_steps_2 z x).add (step_difference_integrable_orthogonal_pair_lattice_steps_2 z x')).congr (.of_forall split)
  have potential_path_bound : inner_product_form z x + inner_product_form z x' = ∫ a, (inner_product_form (is_unit_of_is_unit_submodule (z.step a)) x + inner_product_form (is_unit_of_is_unit_submodule (z.step a)) x') := by
    rw [bilinear_form_integral_formula z x, bilinear_form_integral_formula z x', ← integral_add (step_difference_integrable_orthogonal_pair_lattice_steps_2 z x) (step_difference_integrable_orthogonal_pair_lattice_steps_2 z x')]
    simp only [split]
  rw [potential_path_bound]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := ae_eq_of_integral_le int (integrable_zero ..) (.of_forall fun a => dist_zero_pairing_nonpos h _) (by simp [e])
  exact eq_at_point_of_ae_eq_left_continuous ae ((left_limit_continuity_of_step_function z x a).add (left_limit_continuity_of_step_function z x' a))
    tendsto_const_nhds

private theorem integrable_step_integral_formula (x x' : step_function_structure_entropy_decomposition_determinant L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    inner_product_form (is_unit_of_is_unit_submodule S) x + inner_product_form (is_unit_of_is_unit_submodule S) x' = ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have int := meet_val_integrable S x
  have pair_snd_has_int_bound := (meet_val_integrable S x').comp_neg
  have ae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add pair_snd_has_int_bound).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int pair_snd_has_int_bound, meet_val_integral_formula, meet_val_integral_formula,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a) - if a ≤ 0 then val S else 0]

private theorem val_meet_add_of_no_atom (h : is_orthogonal_pair x x') (S : L) {a : ℝ} (ha : x.C_measure_equals {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  rw [← valued_lattice.val_add_lattice, ← inf_inf_distrib_left, (dual_step_complement_point h ha).inf_eq_bot, inf_bot_eq, valued_complete_lattice.val_bot, add_zero]

theorem admissible_iff_val_inequality (h : is_orthogonal_pair x x') (S : L) :
    is_orthogonal_at_level x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := integrable_step_integral_formula x x' S
  refine ⟨fun k a => ?_, fun k => (dist_zero_pairing_nonpos h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le : ∀ᵐ b, val (S ⊓ x.step b) + val (S ⊓ x'.step (-b)) - val S ≤ (0 : ℝ → ℝ) b := by
    filter_upwards [no_point_mass x] with b hb
    rw [← val_meet_add_of_no_atom h S hb]
    exact sub_nonpos.2 (val_monotone_modular_lattice_metric_2 (sup_le inf_le_left inf_le_left))
  have ae := ae_eq_of_integral_le int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine le_of_tendsto_left ?_ tendsto_const_nhds ((left_limit_continuity_of_val_step S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := val_monotone_modular_lattice_metric_2 (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith

theorem stab_iff_stabilizes_all_pi (h : is_orthogonal_pair x x') (S : L) : is_orthogonal_at_level x x' S ↔
    ∀ a, x.C_measure_equals {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (dist_zero_pairing_nonpos h _).antisymm ?_⟩
  · refine (valued_lattice.val_antisymm (sup_le inf_le_left inf_le_left) ?_).symm
    rw [val_meet_add_of_no_atom h S ha]
    exact (admissible_iff_val_inequality h S).1 k a
  · rw [(integrable_step_integral_formula x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [no_point_mass x] with a ha
    rw [← val_meet_add_of_no_atom h S ha, ← k a ha, sub_self]
    rfl

theorem equiv_congruent_sup_inf (h : is_orthogonal_pair x x') {S T : L} (hS : is_orthogonal_at_level x x' S) (hT : is_orthogonal_at_level x x' T) :
    is_orthogonal_at_level x x' (S ⊔ T) ∧ is_orthogonal_at_level x x' (S ⊓ T) := by
  have h₁ := eval_sup_inf_subadditive x S T
  have h₂ := eval_sup_inf_subadditive x' S T
  have h₃ := dist_zero_pairing_nonpos h (is_unit_of_is_unit_submodule (S ⊔ T))
  have h₄ := dist_zero_pairing_nonpos h (is_unit_of_is_unit_submodule (S ⊓ T))
  simp only [is_orthogonal_at_level] at *
  constructor <;> linarith

theorem mirror_set_closure_properties (h : is_orthogonal_pair x x') : is_orthogonal_at_level x x' ⊥ ∧ is_orthogonal_at_level x x' ⊤ ∧
    SupClosed {S | is_orthogonal_at_level x x' S} ∧ InfClosed {S | is_orthogonal_at_level x x' S} ∧
    valued_lattice.norm_of_finset {S | is_orthogonal_at_level x x' S} ⊆ {S | is_orthogonal_at_level x x' S} := by
  refine ⟨by simp [is_orthogonal_at_level, step_fun_bot_equals_zero], by simp [is_orthogonal_at_level, inner_top_eq, dual_value_negation h],
    fun _ hS _ hT => (equiv_congruent_sup_inf h hS hT).1, fun _ hS _ hT => (equiv_congruent_sup_inf h hS hT).2, fun S hS => ?_⟩
  refine (congruence_set_is_closed x x').closure_subset (a := is_unit_of_is_unit_submodule S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε ^ 2) (by positivity)
  exact ⟨is_unit_of_is_unit_submodule T, hT, by rwa [distance_equals_sqrt_product_poly_erase, Real.sqrt_lt' hε]⟩

private theorem admissible_val_bound_from_step (h : is_orthogonal_pair x x') {S A B : L} (hS : is_orthogonal_at_level x x' S) {t : ℝ} (hA : x.step t ≤ A)
    (hB : ∀ c < t, x'.step (-c) ≤ B) : val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (val_monotone_modular_lattice_metric_2 (inf_le_inf_left S hA)) _)
  refine le_of_tendsto_left (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((left_limit_continuity_of_val_step S x t).add_const _)
  exact ((admissible_iff_val_inequality h S).1 hS c).trans (add_le_add_right (val_monotone_modular_lattice_metric_2 (inf_le_inf_left S (hB c hc))) _)

theorem mirror_comp_preserves_set (h : is_orthogonal_pair x x') (φ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hφ' : chain_threshold_structure fun a => -φ (-a))
    {S : L} (hS : is_orthogonal_at_level x x' S) : is_orthogonal_at_level (step_function_structure_entropy_decomposition_determinant.comp φ hφ x) (step_function_structure_entropy_decomposition_determinant.comp _ hφ' x') S := by
  refine (admissible_iff_val_inequality (dual_preserved_under_comp h φ hφ hφ') S).2 fun a => ?_
  have up : ∀ b, a ≤ φ b → x.step b ≤ (step_function_structure_entropy_decomposition_determinant.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down : ∀ c, φ c ≤ a → x'.step (-c) ≤ (step_function_structure_entropy_decomposition_determinant.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all : ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (padic_val_nonneg_from_norm_bound _)
  by_cases all' : ∀ c, φ c ≤ a
  · have top : ⊤ ≤ (step_function_structure_entropy_decomposition_determinant.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (padic_val_nonneg_from_norm_bound _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd : BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below : ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above : ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact admissible_val_bound_from_step h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact admissible_val_bound_from_step ((add2_comm _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
