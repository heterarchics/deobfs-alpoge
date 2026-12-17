module

public import Proofs.filtration_weight_bounds
public import Proofs.lattice_point_box_bounds
import Proofs.submodule_relation_props

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.box_set_digit_bounds
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

section Cube
variable {B : Type} [Fintype B]
def uniform_ball (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem uniform_ball_mem_iff {x y : ℝ} {v : B → ℝ} : v ∈ uniform_ball B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y :=
  Set.mem_univ_pi.trans <| forall_congr' fun _ => Set.mem_Icc

theorem interval_set_measurable (x y : ℝ) : MeasurableSet (uniform_ball B x y) :=
  .univ_pi fun _ => measurableSet_Icc

theorem interval_set_volume {x y : ℝ} (h : x ≤ y) : volume.real (uniform_ball B x y) = (y - x) ^ Fintype.card B := by
  simp [uniform_ball, measureReal_def, Set.pi_univ_Icc, Real.volume_Icc_pi_toReal fun _ => h]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : full_setup_structure dep)

abbrev eta_decay_rate (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem weight_at_least_one_box_set_digit_bounds (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : 1 ≤ eta_decay_rate S β :=
  one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)

theorem product_bound_c_times_three_Q_pow_thirteen : 100 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by
  linarith [S.ok.epsilon_at_most_one_over_hundred]

theorem card_epsilon_nonneg : 0 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := by
  have := S.ok.ε_pos; positivity

theorem epsilon_at_most_one_over_hundred : S.P.ε ≤ 1 / 100 := by
  linarith [product_bound_c_times_three_Q_pow_thirteen S, card_epsilon_nonneg S]

theorem delta_le_N : 100 * S.P.Δ ≤ S.P.N := by
  nlinarith [epsilon_at_most_one_over_hundred S, S.ratio_pos_x, S.ok.equiv_preserves_discriminant]

theorem floor_div_bound_box_set_digit_bounds {t d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (h : d ∈ S.cons_bit t) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    t β / eta_decay_rate S β ≤ S.height_data_distance d β ∧ S.height_data_distance d β < t β / eta_decay_rate S β + 1 := by
  obtain ⟨h₁, h₂⟩ := S.lie_algebra_galois_descent.1 h β
  refine ⟨h₁, h₂.trans_le ?_⟩
  rw [add_div]
  gcongr
  exact div_le_one_of_le₀ (weight_at_least_one_box_set_digit_bounds S β) (by positivity)

def bounded_lattice_finset (a : ℝ) : Set (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) := ⋃ t ∈ tensor_step_sup (eta_decay_rate S) a S.P.Δ, S.cons_bit t

variable {S} {a : ℝ}

theorem mem_set_value_bounds {d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (h : d ∈ bounded_lattice_finset S a)
    (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    a ≤ S.height_data_distance d β ∧ S.height_data_distance d β < a + S.P.Δ + 1 := by
  obtain ⟨t, ht, hd⟩ := Set.mem_iUnion₂.1 h
  have := (constrained_sub_membership_iff (weight_at_least_one_box_set_digit_bounds S)).1 ht β
  have := floor_div_bound_box_set_digit_bounds S hd β
  constructor <;> linarith

theorem value_bounds_implies_mem {d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ}
    (h : ∀ β, a + 1 ≤ S.height_data_distance d β ∧ S.height_data_distance d β < a + S.P.Δ) :
    d ∈ bounded_lattice_finset S a := by
  have own : d ∈ S.cons_bit fun β => d β / S.p ^ S.indicator_vec := fun _ => rfl
  refine Set.mem_iUnion₂.2 ⟨_, (constrained_sub_membership_iff (weight_at_least_one_box_set_digit_bounds S)).2 fun β => ?_, own⟩
  have := floor_div_bound_box_set_digit_bounds S own β
  have := h β
  constructor <;> linarith

theorem measure_decomposition_box_set_digit_bounds_3 {Z : S.m.N.Sub Unit} (h : S.m.a.G.growth_data_exponential_sum_lattice_energy Z) :
    theta_log_map (Z ⊓ S.m.a.G.sub_2 (bounded_lattice_finset S a)) = ∑ t ∈ tensor_step_sup (eta_decay_rate S) a S.P.Δ, theta_log_map (Z ⊓ S.div_nat_map t) :=
  h.invariant_subspace_dim_finite_pairwise_disjoint _ _ fun _ _ _ _ ne => Set.disjoint_left.2 fun _ h₁ h₂ =>
    ne <| funext fun β => (h₁ β).symm.trans (h₂ β)

theorem cell_measure_eq_real_measure {E : Set (OpSubgroupStructure (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))} (hE : MeasurableSet E) :
    theta_log_map (S.X.C.cell E) = (shifted_finsupp_construction (alg_hom_rename dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.cell_measure_eq E hE, val_unfold]

theorem generated_set_upper_bound : S.m.a.G.sub_2 (bounded_lattice_finset S a) ≤
    S.m.lift (S.X.C.cell (S.P.y_in_G (uniform_ball _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.tag_submodule_bounded_by_filtration fun d hd => (S.m.lower_bound_single_approximation d).trans <| S.m.mono <| S.X.C.cell_monotone_ae_subset ?_
    (S.P.measurable_set_preimage_band_measure_sets_3 (interval_set_measurable _ _)) <| LE.le.eventuallySubset fun ω hω =>
      ⟨hω.1.1, uniform_ball_mem_iff.2 fun β => ?_⟩
  · simp only [Set.ofPred_forall]
    exact S.P.measurable_set_band_measure_sets_5.inter <| .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurable_y_map).sub_const _).abs measurable_const
  · have := abs_le.1 (hω.2 β)
    have := mem_set_value_bounds hd β
    constructor <;> linarith

theorem cell_lower_bound : S.m.lift (S.X.C.cell (S.P.y_in_G (uniform_ball _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.sub_2 (bounded_lattice_finset S a) := by
  refine (S.m.upper_bound_measurable_set _ (S.P.measurable_set_preimage_band_measure_sets_3 (interval_set_measurable _ _))).trans <|
    S.m.a.G.indicator_submodule_mono fun d ⟨ω, hω, hd⟩ _ => value_bounds_implies_mem fun β => ?_
  have := abs_le.1 (hd β)
  have := uniform_ball_mem_iff.1 hω.1.2 β
  constructor <;> linarith

theorem range_subset_x (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.y_in_G (uniform_ball (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.PerfectoidData := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have := hω.1 β
  have := uniform_ball_mem_iff.1 hω.2 β
  simp only [valid_params_probabilistic_independence_bounds.y, abs_ev] at *
  constructor <;> linarith [S.delta_at_least_eight, S.ok.h_five_n_le_r, S.ratio_pos_x]

theorem lift_card_bound {E : Set (OpSubgroupStructure (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))} (hE : MeasurableSet E)
    (h : E ⊆ S.P.PerfectoidData) :
    (shifted_finsupp_construction (alg_hom_rename dep) S.κ).real E ≤ theta_log_map (S.m.lift (S.X.C.cell E)) := by
  have := S.m.lift_bound_2 (S.X.C.cell E)
  rwa [main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.kernel_sub, ← S.X.C.cell_inter_inf _ _ hE S.P.measurable_set_band_measure_sets_2,
    ← S.X.C.cell_inter_inf _ _ hE (S.P.measurable_set_band_measure_sets_2.diff S.P.measurable_set_band_measure_sets_5),
    (Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩ : E ∩ S.P.matrix_is_real = E),
    (Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1) : E ∩ (S.P.matrix_is_real \ S.P.PerfectoidData) = ∅),
    S.X.C.cell_empty_is_bot, rank_bot_zero, sub_zero,
    cell_measure_eq_real_measure hE] at this

theorem norm_lift_upper_bound {E : Set (OpSubgroupStructure (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))} (hE : MeasurableSet E) :
    theta_log_map (S.m.lift (S.X.C.cell E)) ≤
      (shifted_finsupp_construction (alg_hom_rename dep) S.κ).real E +
        S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  linarith [S.m.log_bound_by_cubic (S.X.C.cell E), rank_monotone_in_naturals (inf_le_left : S.X.C.cell E ⊓ S.X.M S.P ≤ _),
    rank_nonneg_matrix_rank_submodule (S.X.C.cell E ⊓ S.X.kernel_sub S.P), cell_measure_eq_real_measure (S := S) hE]

theorem generated_set_measure_upper (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    theta_log_map (S.m.a.G.sub_2 (bounded_lattice_finset S a)) ≤
      (1 + (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε) *
        (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  have := S.delta_at_least_eight
  have := S.ok.ε_pos
  have hb := product_bound_c_times_three_Q_pow_thirteen S
  have := card_epsilon_nonneg S
  have X : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :=
    mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have flat := (abs_le.1 (S.ok.measurable_set_bound (uniform_ball _ (a - 2) (a + S.P.Δ + 3)) (interval_set_measurable _ _)
    fun x hx β => by obtain ⟨h₁, h₂⟩ := uniform_ball_mem_iff.1 hx β; constructor <;> linarith [delta_le_N S])).2
  rw [interval_set_volume (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have side := perturbed_power_upper_bound (Δ := S.P.Δ) (s := 5) (n := Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))
    (by linarith) (by norm_num) S.ok.ε_pos.le (by linarith [S.ok.tower_one_lower_bound]) (by linarith)
  have len := (rank_monotone_in_naturals (generated_set_upper_bound (a := a))).trans
    (norm_lift_upper_bound (S.P.measurable_set_preimage_band_measure_sets_3 (interval_set_measurable _ _)))
  have key : (1 + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) *
      (1 + 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left side (by nlinarith [S.ok.r_pos] :
    0 ≤ S.P.r * (1 + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε)),
    mul_le_mul_of_nonneg_right key X]

theorem generated_set_measure_lower (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε) *
        (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) ≤
      theta_log_map (S.m.a.G.sub_2 (bounded_lattice_finset S a)) := by
  have := S.delta_at_least_eight
  have := S.ok.ε_pos
  have hb := product_bound_c_times_three_Q_pow_thirteen S
  have := card_epsilon_nonneg S
  have X : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :=
    mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have flat := (abs_le.1 (S.ok.measurable_set_bound (uniform_ball _ (a + 3) (a + S.P.Δ - 3)) (interval_set_measurable _ _)
    fun x hx β => by obtain ⟨h₁, h₂⟩ := uniform_ball_mem_iff.1 hx β; constructor <;> linarith [delta_le_N S])).1
  rw [interval_set_volume (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have side := perturbed_power_lower_bound (Δ := S.P.Δ) (s := 6) (ε := S.P.ε)
    (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) (by linarith) (by linarith)
    (by linarith [S.ok.tower_one_lower_bound])
  have len := (lift_card_bound (S.P.measurable_set_preimage_band_measure_sets_3 (interval_set_measurable _ _))
    (range_subset_x ha ha')).trans (rank_monotone_in_naturals (cell_lower_bound (a := a)))
  have key : 1 - (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) *
        (1 - Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left side (by nlinarith [S.ok.r_pos] :
    0 ≤ S.P.r * (1 - 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε)),
    mul_le_mul_of_nonneg_right key X]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.box_set_digit_bounds
