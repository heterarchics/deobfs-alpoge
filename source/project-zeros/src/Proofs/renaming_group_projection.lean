module

public import Proofs.rational_approximation_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
open normed_smul_metric_space katet_metric_space

def renaming_subgroup_2 {Γ : Type} (Z : product_finite_type → Γ) (I : Finset pair_index_type_entropy_decomposition_determinant) : Subgroup equiv_relabeling_as_monodromy_matrix where
  carrier := {g | loc_action g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨action_fix_iff_stabilizer.2 (mul_mem (action_fix_iff_stabilizer.1 hg.1) (action_fix_iff_stabilizer.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.stab_one I⟩
  inv_mem' hg := ⟨action_fix_iff_stabilizer.2 (inv_mem (action_fix_iff_stabilizer.1 hg.1)), hg.2.renaming_inv⟩

theorem lift_finite_index_set {Γ : Type} (Z : product_finite_type → Γ) (I : Finset pair_index_type_entropy_decomposition_determinant) : Finite (renaming_subgroup_2 Z I) :=
  have := renaming_set_finite I
  Finite.of_injective (fun g : renaming_subgroup_2 Z I => (⟨g.1.1, g.2.2⟩ : renaming_subgroup I))
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]
  [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]

abbrev proj_fixed_points (S : Subgroup equiv_relabeling_as_monodromy_matrix) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem fixedPoints_is_compact (S : Subgroup equiv_relabeling_as_monodromy_matrix) : closed_convex_nonempty {y : X | ∀ g ∈ S, g • y = y} :=
  (common_fixed_set_nonempty_closed (S : Set equiv_relabeling_as_monodromy_matrix)).1.closed_convex_cone_implies_closed_convex_nonempty (common_fixed_set_nonempty_closed _).2

theorem projection_is_nonexpansive_lift_construction_approximation_2 (S : Subgroup equiv_relabeling_as_monodromy_matrix) (u u' : X) : dist (proj_fixed_points S u) (proj_fixed_points S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (proj_is_lipschitz_one (fixedPoints_is_compact (X := X) S)).dist_le_mul u u'

theorem projection_convergence {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (proj_fixed_points (renaming_subgroup_2 Z I) u) (preserves_truncation Z u) ≤ ε := by
  obtain ⟨I, -, h⟩ := approximate_invariant_projection_convergence one_point_weighted_sum_probabilistic_independence_bounds u hε ∅
  refine eventually_atTop.2 ⟨I, fun I' hI' => ?_⟩
  have e : {y : X | ∀ g ∈ renaming_subgroup_2 Z I', g • y = y} =
      {y | ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun y => ⟨fun h g hg hr => h g ⟨hg, hr⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [proj_fixed_points, e]
  exact h I' hI'

def random_group_action_step {S : Subgroup equiv_relabeling_as_monodromy_matrix} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem averaged_projection_variance_bound (S : Subgroup equiv_relabeling_as_monodromy_matrix) [Fintype S] {u : X} {R : ℝ} (hu : norm_from_origin u ≤ R) {N : ℕ}
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (scaled_partial_sum_probabilistic_independence_bounds_3 (random_group_action_step θ u) N) (proj_fixed_points S u) ^ 2) ≤ R ^ 2 / N := by
  have h0 : 0 ≤ norm_from_origin u := dist_nonneg
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  exact (finite_subgroup_averaging_bound S u hN).trans (by gcongr)

end Cone

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}

theorem random_action_commutes_with_map (P) {S : Subgroup equiv_relabeling_as_monodromy_matrix} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.field_map P (random_group_action_step θ v i) = random_group_action_step θ (A.field_map P v) i := by
  unfold random_group_action_step
  split_ifs
  exacts [projection_commutes_with_smul_probabilistic_independence_bounds_3 P _ v, rfl]

private theorem power_bound_inequality_lift_construction_approximation_2 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have x0 : 0 < l ^ c := pow_pos (by linarith) c
  have e : l ^ (5 * c + 1) = (l ^ c) ^ 5 * l := by rw [← pow_mul, pow_succ, mul_comm c]
  have valuation_bound_submodule : 0 < N := by nlinarith [pow_pos x0 5]
  have key : 3 * (R ^ 2 / N) * (l ^ c) ^ 3 ≤ 1 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one valuation_bound_submodule]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hR 2) (pow_pos x0 3).le,
      pow_pos x0 5]
  rw [inv_pow, div_le_iff₀ (inv_pos.2 x0), show (l ^ c)⁻¹ ^ 2 * (l ^ c)⁻¹ = 1 / (l ^ c) ^ 3 by ring,
    le_div_iff₀ (by positivity)]
  exact key

theorem rational_approximation_existence_lift_construction_approximation_2 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C' : ℕ, ∀ᶠ s : Sc in filter_at_infinity, ∀ (S : Subgroup equiv_relabeling_as_monodromy_matrix) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (proj_fixed_points S v) ≤ 2 * s.sc_inv_lam_pow_c c ∧
      weight_exception_sum_bound (2 * s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J =>
        dist (A.field_map p.1 w) (proj_fixed_points S (A.field_map p.1 v)) ≤ 2 * s.sc_inv_lam_pow_c c := by
  obtain ⟨C', ops⟩ := finite_sum_single_rational_existence hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [ops, lam_eventually_ge_const 3, eventually_positive_antitone_sequences_probabilistic_independence_bounds] with s ops hl ⟨_, _, pos, anti⟩ S _ v R B boolean_component_weight hR hB
  have := Fintype.ofFinite S
  have fin_function_fin_equiv_combinatorics := (boolean_component_weight.range.ball_bounds (submodule_index_one A)).1
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, s.lam ^ (5 * c + 1) ≤ N ∧ (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have := Nat.ceil_lt_add_one (pow_pos (by linarith : (0 : ℝ) < s.lam) (5 * c + 1)).le
    have := one_le_pow₀ (n := 5 * c + 1) (by linarith : (1 : ℝ) ≤ s.lam)
    exact ⟨_, Nat.le_ceil _, by nlinarith [pow_succ s.lam (5 * c + 1)]⟩
  have valuation_bound_submodule : 0 < N := Nat.cast_pos.1 ((pow_pos (by linarith) _).trans_le hN)
  have char_coeff_map_range : 3 * (R ^ 2 / N) / s.sc_inv_lam_pow_c c ≤ s.sc_inv_lam_pow_c c ^ 2 :=
    power_bound_inequality_lift_construction_approximation_2 hl (dist_nonneg.trans fin_function_fin_equiv_combinatorics) hR hN
  have t1 : s.sc_inv_lam_pow_c c ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le c)
  have height_decrease_and_nor_bound_conclusion : s.sc_inv_lam_pow_c (5 * c + 2) ≤ s.sc_inv_lam_pow_c c := anti (by omega)
  have sq : ∀ x : ℝ, x ^ 2 ≤ 3 * (R ^ 2 / N) / s.sc_inv_lam_pow_c c → 0 ≤ x → x ≤ s.sc_inv_lam_pow_c c := fun x hx h =>
    (pow_le_pow_iff_left₀ h (pos c).le two_ne_zero).1 (hx.trans char_coeff_map_range)
  obtain ⟨θ, h_theta_choice, hθ⟩ := weight_exception_sum_bound.choice
    (fun θ : Fin N → S => dist (scaled_partial_sum_probabilistic_independence_bounds_3 (random_group_action_step θ v) N) (proj_fixed_points S v) ^ 2)
    (fun θ p => dist (scaled_partial_sum_probabilistic_independence_bounds_3 (random_group_action_step θ (A.field_map p.1 v)) N) (proj_fixed_points S (A.field_map p.1 v)) ^ 2)
    (fun _ => by positivity) (fun _ _ => by positivity) (averaged_projection_variance_bound S fin_function_fin_equiv_combinatorics valuation_bound_submodule) (pos c)
    (weight_exception_sum_bound.dense_from_universal (le_refl 0) fun p => averaged_projection_variance_bound S ((restriction_preserves_invariants p.1 v).2.trans_le fin_function_fin_equiv_combinatorics) valuation_bound_submodule)
  obtain ⟨w, rat, Z_satisfies_relation, density_zero_filter⟩ := ops (random_group_action_step θ v) N R B valuation_bound_submodule
    (fun i hi => by rw [random_group_action_step, dif_pos hi]; exact boolean_component_weight.g hA _) hN'
    (hR.trans (pow_le_pow_right₀ (by linarith) (by omega))) hB
  have pair_zero_eq_encode_decode_state := sq _ (h_theta_choice.trans (le_div_self (by positivity) (pos c) t1)) dist_nonneg
  refine ⟨w, rat, (dist_triangle _ _ _).trans (by linarith),
    (density_zero_filter.and_complexity hθ).mono (by linarith) fun p hp => ?_⟩
  rw [congrArg (scaled_partial_sum_probabilistic_independence_bounds_3 · N) (funext (random_action_commutes_with_map p.1 θ v))] at hp
  linarith [sq _ hp.2 dist_nonneg,
    dist_triangle (A.field_map p.1 w) (scaled_partial_sum_probabilistic_independence_bounds_3 (random_group_action_step θ (A.field_map p.1 v)) N) (proj_fixed_points S (A.field_map p.1 v))]

end entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
