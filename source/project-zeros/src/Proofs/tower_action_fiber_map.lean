module
public import Proofs.submodule_transfer_iso
public import Proofs.step_function_energy
public import Proofs.step_function_measurable
public import Proofs.finite_step_phi_existence
public import Proofs.tendsto_preserves_property
public import Proofs.riemann_sum_norm_bounds
public import Proofs.bounded_path_discretization

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

open Classical in
def upper_set (n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (z : M.F) : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X :=
  if h : is_unit_sub B.T n.pt.1 then application h ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point z) else n

variable {B} {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}

theorem tower_action_unfold (h : is_unit_sub B.T n.pt.1) (z : M.F) :
    upper_set B n z = application h ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point z) := by
  unfold upper_set
  rw [dif_pos h]

theorem zero_locus_transport (h : is_unit_sub B.T n.pt.1) (hn : B.pair_equiv_fin_mul.lub_value n = 0) {m : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hm : B.pair_equiv_fin_mul.lub_value m = 0) : (B.make_from_power n.pt.1 h).pair_equiv_fin_mul.lub_value ((application h).symm m) = 0 := by
  have h1 := ring_like_structure_on_relation.measure_L_subtracts_power h ((application h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value ((application h).symm m).pt.1 = B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value m.pt.1 :=
    congrArg B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (localization_map_symm_fst h m)
  have h3 : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value m.pt.1 = 0 := hm
  have h4 : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value n.pt.1 = 0 := hn
  show (B.T.make_from_power n.pt.1 h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value ((application h).symm m).pt.1 = 0
  linarith

theorem tower_height_difference (h : is_unit_sub B.T n.pt.1) (S : M.Sub Unit) (m : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    (B.make_from_power n.pt.1 h).pair_equiv_fin_mul.T.limit_under_at_top_def ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.stab_preserved_under S) ((application h).symm m).pt.1 =
      B.pair_equiv_fin_mul.T.limit_under_at_top_def (B.pair_equiv_fin_mul.stab_preserved_under S) m.pt.1 - B.pair_equiv_fin_mul.T.limit_under_at_top_def (B.pair_equiv_fin_mul.stab_preserved_under S) n.pt.1 := by
  have e := truncate_sub_multiplicity h (B.approx_dual_basis S).1 m.pt.2
  have e2 : ((application h).symm m).pt.1 = m.pt.1 := localization_map_symm_fst h m
  rw [e2]
  exact e

theorem fiber_b_continuous (v : theory_with_continuous_lub (M.Sub Unit)) {k : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hk : v.lub_value k = 0) :
    Continuous fun y : M.F => v.b y k := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * dist k filtration_data_field_galois_approximation.o, by positivity⟩)
    fun y y' => ?_).continuous
  have l := (v.g_lipschitz_and_bilinear_bound y y').2.2.2.2 k filtration_data_field_galois_approximation.o hk v.rank_zero_eq_zero
  rw [v.b_at_origin_is_zero, v.b_at_origin_is_zero, sub_self, sub_zero] at l
  have choice_q_H_pi_bound := step_function_structure_entropy_decomposition_determinant.dist_proj_le_two_dist v.sub_unit_trivial y y'
  rw [Real.dist_eq]
  show |v.b y k - v.b y' k| ≤ 2 * dist k filtration_data_field_galois_approximation.o * dist y y'
  calc |v.b y k - v.b y' k| ≤ dist y.is_rat_of y'.is_rat_of * dist k filtration_data_field_galois_approximation.o := l
    _ ≤ (2 * dist y y') * dist k filtration_data_field_galois_approximation.o := mul_le_mul_of_nonneg_right choice_q_H_pi_bound dist_nonneg
    _ = 2 * dist k filtration_data_field_galois_approximation.o * dist y y' := by ring

theorem fiber_b_difference_formula (h : is_unit_sub B.T n.pt.1) (hn : B.pair_equiv_fin_mul.lub_value n = 0) (y : M.F) {m : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hm : B.pair_equiv_fin_mul.lub_value m = 0) :
    (B.make_from_power n.pt.1 h).pair_equiv_fin_mul.b y ((application h).symm m) = B.pair_equiv_fin_mul.b y m - B.pair_equiv_fin_mul.b y n := by
  have hm' := zero_locus_transport h hn hm
  have hfin : ∀ y : M.F, (Set.range y.step).Finite →
      (B.make_from_power n.pt.1 h).pair_equiv_fin_mul.b y ((application h).symm m) = B.pair_equiv_fin_mul.b y m - B.pair_equiv_fin_mul.b y n := by
    intro y hy
    rw [theory_with_continuous_lub.b_as_integral_over_steps _ y hy _ hm', theory_with_continuous_lub.b_as_integral_over_steps _ y hy _ hm,
      theory_with_continuous_lub.b_as_integral_over_steps _ y hy _ hn, ← MeasureTheory.integral_sub
        (step_function_measurable.integrable_comp_step_finite_range _ hy hm) (step_function_measurable.integrable_comp_step_finite_range _ hy hn)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun β =>
      tower_height_difference h (y.step β) m)
  have key := Continuous.ext_on step_function_structure_entropy_decomposition_determinant.finite_step_dense (fiber_b_continuous _ hm')
    ((fiber_b_continuous _ hm).sub (fiber_b_continuous _ hn)) fun y hy => hfin y hy
  exact congrFun key y

theorem tower_action_tendsto (h : is_unit_sub B.T n.pt.1) (z : M.F) (hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ => application h ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point (z.quantize_step (1 / ((k : ℝ) + 1)) 0 (hδ k))))
      atTop (𝓝 (application h ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point z))) := by
  have top_val_eq : top_val (M.Sub Unit) = 1 := B.pair_equiv_fin_mul.sub_unit_trivial
  have hc : Tendsto (fun k : ℕ => (B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point (z.quantize_step (1 / ((k : ℝ) + 1)) 0 (hδ k)))
      atTop (𝓝 ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) (fun k => dist_nonneg)
      (fun k => ?_) ?_
    · have l1 := ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (z.quantize_step (1 / ((k : ℝ) + 1)) 0 (hδ k)) z).1
      have choice_q_H_pi_bound := step_function_structure_entropy_decomposition_determinant.dist_proj_le_two_dist B.pair_equiv_fin_mul.sub_unit_trivial (z.quantize_step (1 / ((k : ℝ) + 1)) 0 (hδ k)) z
      have choice_H_pi_plus_terms_le_2T := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) (hδ k) z
      rw [top_val_eq, Real.sqrt_one, mul_one, dist_comm] at choice_H_pi_plus_terms_le_2T
      linarith
    · have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      rwa [mul_zero] at this
  exact ((application h).continuous.tendsto _).comp hc

theorem tower_action_preserves_predicate (h : is_unit_sub B.T n.pt.1) {z : M.F} {a : ℝ} (hz : step_function_threshold_probabilistic_independence_bounds z a) :
    is_unit_sub B.T (upper_set B n z).pt.1 := by
  rw [tower_action_unfold h]
  obtain ⟨φ, hφ⟩ := finite_step_phi_existence.existence_of_phi_for_finite_step B h (a + 1)
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hδ1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hb := tendsto_preserves_ball_containment.property_preserved_under_tendsto (tower_action_tendsto h z hδ) fun k =>
    (congrArg (fun p => B.T.main_estimates_and_descent p φ) (localization_map_fst h _)).mpr
      (hφ _ (step_function_threshold_probabilistic_independence_bounds.step_approx_finite_range hz (hδ k))
        (step_function_threshold_probabilistic_independence_bounds.shift_error_bound (step_function_threshold_probabilistic_independence_bounds.quantize_step hz (hδ k)) (by linarith [hδ1 k])))
  exact ⟨(application h ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point z)).pt.2, φ, hb⟩

theorem tower_action_preserves_weight (h : is_unit_sub B.T n.pt.1) (z : M.F) : B.pair_equiv_fin_mul.lub_value (upper_set B n z) = B.pair_equiv_fin_mul.lub_value n := by
  rw [tower_action_unfold h]
  have h0 : (B.T.make_from_power n.pt.1 h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point z).pt.1 = 0 :=
    ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound z z).2.1
  have h1 := ring_like_structure_on_relation.measure_L_subtracts_power h ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point z).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (application h ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point z)).pt.1 =
      B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point z).pt.1 :=
    congrArg B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (localization_map_fst h _)
  show B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (application h ((B.make_from_power n.pt.1 h).pair_equiv_fin_mul.base_point z)).pt.1 = B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value n.pt.1
  linarith

end spectral_character_approximation.matroid_extension
