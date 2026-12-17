module

public import Proofs.rational_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
open normed_smul_metric_space katet_metric_space

def renaming_subgroup_2 {Γ : Type} (Z : product_finite_type → Γ) (I : Finset pair_index_type_entropy_decomposition_determinant) : Subgroup equiv_relabeling_as_monodromy_matrix where
  carrier := {g | loc_rename g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨rename_fixes_iff_kernel.2 (mul_mem (rename_fixes_iff_kernel.1 hg.1) (rename_fixes_iff_kernel.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.multiset_nil I⟩
  inv_mem' hg := ⟨rename_fixes_iff_kernel.2 (inv_mem (rename_fixes_iff_kernel.1 hg.1)), hg.2.mem_inv_x⟩

theorem renaming_subgroup_finite {Γ : Type} (Z : product_finite_type → Γ) (I : Finset pair_index_type_entropy_decomposition_determinant) : Finite (renaming_subgroup_2 Z I) :=
  haveI := renaming_subgroup_finite_entropy_decomposition_determinant I
  Finite.of_injective (fun g : renaming_subgroup_2 Z I => (⟨g.1.1, g.2.2⟩ : renaming_subgroup I)) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]
  [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]

abbrev proj_fixed_points (S : Subgroup equiv_relabeling_as_monodromy_matrix) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem fixed_set_is_closed (S : Subgroup equiv_relabeling_as_monodromy_matrix) : closed_convex_nonempty {y : X | ∀ g ∈ S, g • y = y} :=
  (fixed_point_set_nonempty_closed (S : Set equiv_relabeling_as_monodromy_matrix)).1.cone_is_star_convex (fixed_point_set_nonempty_closed (S : Set equiv_relabeling_as_monodromy_matrix)).2
theorem proj_fixed_points_lipschitz (S : Subgroup equiv_relabeling_as_monodromy_matrix) (u u' : X) : dist (proj_fixed_points S u) (proj_fixed_points S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (proj_lipschitz_one_convex_geometry_busemann (fixed_set_is_closed S)).dist_le_mul u u'

theorem proj_fixed_points_approximation {Γ : Type} {Z : product_finite_type → Γ} (morphism_evaluation_at_points : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (proj_fixed_points (renaming_subgroup_2 Z I) u) (proj_onto_config_range Z u) ≤ ε := by
  obtain ⟨I, -, hI⟩ := local_cond_exp_approximation morphism_evaluation_at_points u hε ∅
  filter_upwards [eventually_ge_atTop I] with I' hI'
  have e : {y : X | ∀ g ∈ renaming_subgroup_2 Z I', g • y = y} = {y | ∀ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun _ => ⟨fun h g h₁ h₂ => h g ⟨h₁, h₂⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [proj_fixed_points, e]
  exact hI I' hI'

def random_group_action_step {S : Subgroup equiv_relabeling_as_monodromy_matrix} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem expected_dist_sq_bound (S : Subgroup equiv_relabeling_as_monodromy_matrix) [Fintype S] {u : X} {R : ℝ} (hu : norm_from_origin u ≤ R) {N : ℕ} (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (scaled_partial_sum_probabilistic_independence_bounds_2 (random_group_action_step θ u) N) (proj_fixed_points S u) ^ 2) ≤ R ^ 2 / N := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (finite_group_avg_bound S u hN).trans ?_
  gcongr
  exact norm_nonneg_normed_cone_structure_2 u
end Cone

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}

theorem random_action_commutes_with_map (P) {S : Subgroup equiv_relabeling_as_monodromy_matrix} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.res_functorial_map P (random_group_action_step θ v i) = random_group_action_step θ (A.res_functorial_map P v) i := by
  unfold random_group_action_step
  split_ifs
  exacts [projection_commutes_with_smul_probabilistic_independence_bounds_2 P _ v, rfl]

private theorem lift_inequality_bound_lift_construction_approximation_2 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have h_last_bound : 0 < l := by linarith
  have valuation_bound_submodule_2 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring

theorem main_approximation_theorem_lift_construction_approximation_2 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (S : Subgroup equiv_relabeling_as_monodromy_matrix) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (proj_fixed_points S v) ≤ 2 * s.sc_inv_lam_pow_c c ∧
      almost_every_def (2 * s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J => dist (A.res_functorial_map p.1 w) (proj_fixed_points S (A.res_functorial_map p.1 v)) ≤ 2 * s.sc_inv_lam_pow_c c := by
  obtain ⟨C', hC'⟩ := normalized_finite_sum_approximation hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_c_le_lam 3, seqs_positive_antitone] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B boolean_component_weight hR hB
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have cons_le_sum_pairs : norm_from_origin v ≤ R := (boolean_component_weight.range.bounded_z_le_R A.mass).1
  have small := lift_inequality_bound_lift_construction_approximation_2 hl ((norm_nonneg_normed_cone_structure_2 v).trans cons_le_sum_pairs) hR low
  have sc_inv_lam_pow_le_one : s.sc_inv_lam_pow_c c ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le c)
  have h_pow_c_mono : s.sc_inv_lam_pow_c (5 * c + 2) ≤ s.sc_inv_lam_pow_c c := anti (by omega)
  obtain ⟨θ, hθ, h_ae_choice⟩ := almost_every_def.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (scaled_partial_sum_probabilistic_independence_bounds_2 (random_group_action_step θ v) N) (proj_fixed_points S v) ^ 2)
    (fun θ p => dist (scaled_partial_sum_probabilistic_independence_bounds_2 (random_group_action_step θ (A.res_functorial_map p.1 v)) N) (proj_fixed_points S (A.res_functorial_map p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (expected_dist_sq_bound S cons_le_sum_pairs hN) (pos c)
    (almost_every_def.ramsey_of_always le_rfl fun p => expected_dist_sq_bound S ((projection_preserves_mean_and_support p.1 v).2.trans_le cons_le_sum_pairs) hN)
  have rat : ∀ i < N, IsRat d (random_group_action_step θ v i) R B := fun i hi => by
    rw [random_group_action_step, dite_eq_left hi]
    exact boolean_component_weight.g hA _
  obtain ⟨w, hw, of_target, mean_bound⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (mean_bound.ramsey_and h_ae_choice).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (scaled_partial_sum_probabilistic_independence_bounds_2 (random_group_action_step θ v) N) (proj_fixed_points S v) ≤ s.sc_inv_lam_pow_c c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) sc_inv_lam_pow_le_one).trans small))
    linarith [dist_triangle w (scaled_partial_sum_probabilistic_independence_bounds_2 (random_group_action_step θ v) N) (proj_fixed_points S v)]
  · simp only [random_action_commutes_with_map] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.res_functorial_map p.1 w) (scaled_partial_sum_probabilistic_independence_bounds_2 (random_group_action_step θ (A.res_functorial_map p.1 v)) N) (proj_fixed_points S (A.res_functorial_map p.1 v))]

end entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
