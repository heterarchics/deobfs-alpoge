module

public import Proofs.frobenius_weighted_sandwich
import Proofs.matrix_rank_valuation_gap

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace full_setup_structure
variable (S : full_setup_structure dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)
theorem transform_preserves_meet (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ Z') :
    S.sub_with_lift t (Z ⊓ Z') = S.sub_with_lift t Z ⊓ S.sub_with_lift t Z' := by
  unfold sub_with_lift
  rw [S.m.lift_inf Z Z' (S.leq_frobenius_weighted_sandwich.trans h),
    (rank_volume_bound.matrix_induced_galois_connection S.evaluated_function).u_inf, inf_inf_distrib_left]
theorem card_equals_ncard : (Fintype.card (separating_model_data S.p dep S.P.N) : ℝ) =
    (special_mu_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card,
    Nat.card_congr (α := separating_model_data S.p dep S.P.N)
      (Equiv.subtypeEquivRight fun _ => rank_volume_bound.x_in_eigenspace.symm)]

private theorem field_data.s_nonneg {S : full_setup_structure dep} {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ}
    (h : S.field_data t C₀) : 0 ≤ C₀ := by
  nlinarith [(abs_nonneg _).trans h.mass, mul_pos S.ok.ε_pos S.ok.r_pos]

private theorem lift_measure_two_sided_bound_frobenius_weighted_sandwich_3 {Z : S.Ω.Sub Unit} (h : S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ Z) :
    theta_log_map (Z ⊓ S.X.M S.P) - theta_log_map (S.X.kernel_sub S.P) ≤ theta_log_map (S.m.lift Z) ∧
      theta_log_map (S.m.lift Z) ≤ theta_log_map (Z ⊓ S.X.M S.P) - theta_log_map (S.X.kernel_sub S.P) + 2 * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  have hK := inf_eq_right.2 (S.leq_frobenius_weighted_sandwich.trans h)
  have hε := S.ok.ε_pos.le
  have hr := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.delta_at_least_eight] : (0 : ℝ) ≤ S.P.Δ)
    (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)))
  refine ⟨hK ▸ S.m.lift_bound_2 Z, (hK ▸ S.m.log_bound_by_cubic Z).trans ?_⟩
  nlinarith [mul_le_mul (by nlinarith [rank_volume_bound.epsilon_bound_at_most_one S] : S.P.ε ^ 2 ≤ S.P.ε)
    S.r_delta_pow_card_le_two_x_public hr hε]

private theorem correction_term_identity : S.X.p_adic_prime_nonzero S.P = theta_log_map (S.X.M S.P) - theta_log_map (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) := by
  rw [main_structure_unitary_approximation_setup.p_adic_prime_nonzero, valued_lattice.rel, inf_eq_right.2 S.leq_M]; rfl
end full_setup_structure

theorem graph_inl_surjective (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.field_data t C₀ →
    |Fintype.card (separating_model_data S.p dep S.P.N) * theta_log_map (S.div_nat_map t) - S.X.p_adic_prime_nonzero S.P| ≤
      C * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  obtain ⟨C, hC, count⟩ := rank_volume_bound.lattice_point_count_sandwich dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)), 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [S.card_equals_ncard, abs_of_nonneg ht.s_nonneg]
  set V := volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)
  set b := (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ)
  set g := theta_log_map (S.div_nat_map t)
  have hg : 0 ≤ g := rank_bot_zero (M := S.m.N) (ι := Unit) ▸ val_strictMono_x.monotone bot_le
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨n₁, n₂⟩ := count S
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.x_approximates_r_times_volume
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have h1 := rank_volume_bound.epsilon_bound_at_most_one S
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have hC₀ := ht.s_nonneg
  have e := mul_le_mul_of_nonneg_left (rank_volume_bound.volume_times_radius_le_two_x S) hε.le
  rw [abs_le]; constructor
  · nlinarith [mul_le_mul_of_nonneg_right n₁ hg, mul_le_mul_of_nonneg_left m₁ hV,
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b),
      (by positivity : 0 ≤ (C + C * C₀) * (S.P.ε * (S.P.r * V)))]
  · nlinarith [mul_le_mul_of_nonneg_right n₂ hg,
      mul_le_mul_of_nonneg_left m₂ (by positivity : 0 ≤ (1 + C * S.P.ε) * V),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C * (C₀ * S.P.ε * S.P.r * V)),
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b)]

private theorem top_minus_lift_bound (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.field_data t C₀ →
    theta_log_map (⊤ : S.m.N.Sub Unit) - theta_log_map (((S.div_nat_map t).pow _).sub_map_matrix S.evaluated_function ⊔ S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) :
      S.m.N.Sub Unit) ≤ C * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  obtain ⟨C, hC, count⟩ := rank_volume_bound.shrunk_volume_sandwich dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) + 2, 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [abs_of_nonneg ht.s_nonneg]
  obtain ⟨V', c₁, c₂, c₃, c₄⟩ := count S
  set V := volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)
  set b := (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ)
  have hk : theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) ≤ theta_log_map (S.div_nat_map t) := val_strictMono_x.monotone inf_le_left
  have g_S_bound := rank_volume_bound.cardinality_weighted_valuation_gap_bound S t ht.high
  have top := (S.lift_measure_two_sided_bound_frobenius_weighted_sandwich_3 (le_top : S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ ⊤)).2
  have low := (S.lift_measure_two_sided_bound_frobenius_weighted_sandwich_3 le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.leq_M] at low
  obtain ⟨m₁, -⟩ := abs_le.1 ht.mass
  obtain ⟨-, l₂⟩ := abs_le.1 S.x_approximates_r_times_volume
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have hC₀ := ht.s_nonneg
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have e := mul_le_mul_of_nonneg_left (rank_volume_bound.volume_times_radius_le_two_x S) hε.le
  nlinarith [S.correction_term_identity, ht.ker, mul_le_mul_of_nonneg_right c₁ (sub_nonneg.2 hk),
    mul_le_mul_of_nonneg_left c₄ S.ok.r_pos.le,
    mul_le_mul_of_nonneg_left c₃ (by positivity : 0 ≤ C₀ * S.P.ε * S.P.r),
    mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + 2 * C₀ + 10 * b),
    mul_le_mul_of_nonneg_left (show S.P.r - 2 * (C₀ * S.P.ε * S.P.r) ≤
      S.weighted_product_of_powers * (theta_log_map (S.div_nat_map t) - theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff)) by linarith [ht.ker]) c₂]

theorem transform_measure_approximation (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.field_data t C₀ → ∀ Z,
    S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ Z → Z ≤ S.X.M S.P →
    |theta_log_map (S.sub_with_lift t Z) - (theta_log_map Z - theta_log_map (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P))| ≤ C * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := graph_inl_surjective dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, h_tot⟩ := top_minus_lift_bound dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hε t ht Z hO hM => ?_⟩
  have H_property := rank_volume_bound.rank_matrix_preimage_join_formula S.evaluated_function ((S.div_nat_map t).pow _) (S.m.lift Z)
  rw [sub_measure_pow_scaling] at H_property
  have mono : theta_log_map (((S.div_nat_map t).pow _).sub_map_matrix S.evaluated_function ⊔ S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) : S.m.N.Sub Unit) ≤
      theta_log_map (((S.div_nat_map t).pow _).sub_map_matrix S.evaluated_function ⊔ S.m.lift Z : S.m.N.Sub Unit) :=
    val_strictMono_x.monotone (sup_le_sup_left (S.m.mono hO) _)
  have up := val_strictMono_x.monotone
    (le_top : (((S.div_nat_map t).pow _).sub_map_matrix S.evaluated_function ⊔ S.m.lift Z : S.m.N.Sub Unit) ≤ ⊤)
  have top := S.lift_measure_two_sided_bound_frobenius_weighted_sandwich_3 (le_top : S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ ⊤)
  have z := S.lift_measure_two_sided_bound_frobenius_weighted_sandwich_3 hO
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 hM] at z
  have t₁ := abs_le.1 (tot S (hε.trans (min_le_left _ _)) t ht)
  have c := h_tot S (hε.trans (min_le_right _ _)) t ht
  have := S.ok.ε_pos; have := S.x_of_p_strictly_positive
  rw [abs_le, full_setup_structure.sub_with_lift]; constructor <;> nlinarith [S.correction_term_identity, top.1, top.2, z.1, z.2]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
