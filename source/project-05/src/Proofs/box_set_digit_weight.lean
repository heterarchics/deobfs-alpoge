module

public import Proofs.lattice_val_measure_bounds
public import Proofs.lattice_box_cardinality_bounds
import Proofs.submodule_relation_properties_2

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.box_set_digit_bounds
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

section Cube
variable {B : Type} [Fintype B]
def box_set (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem mem_icc_zero_to_Q_iff_bounded {x y : ℝ} {v : B → ℝ} : v ∈ box_set B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [box_set, Set.mem_univ_pi, Set.mem_Icc]

theorem box_set_measurable (x y : ℝ) : MeasurableSet (box_set B x y) := .univ_pi fun _ => measurableSet_Icc

theorem box_set_volume {x y : ℝ} (h : x ≤ y) : volume.real (box_set B x y) = (y - x) ^ Fintype.card B := by
  rw [box_set, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : full_setup_structure dep)

abbrev digit_weight (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem digit_weight_ge_one (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : 1 ≤ digit_weight S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem epsilon_sum_bound : 100 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by linarith [S.ok.epsilon_upper_bound_one_over_hundred]

theorem card_L_nonneg : 0 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le

theorem epsilon_upper_bound_one_over_hundred : S.P.ε ≤ 1 / 100 := by linarith [epsilon_sum_bound S, card_L_nonneg S]

theorem delta_bound_box_set_digit_bounds : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (epsilon_upper_bound_one_over_hundred S) S.ratio_pos_x.le
  linarith [S.ok.equiv_preserves_discriminant]

theorem digit_floor_bounds {t d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (h : d ∈ S.cons_bit t) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    t β / digit_weight S β ≤ S.height_data_distance d β ∧ S.height_data_distance d β < t β / digit_weight S β + 1 := by
  obtain ⟨low, high⟩ := S.membership_digit_char.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (digit_weight_ge_one S β))).2 (digit_weight_ge_one S β))

def digit_set_box_set_digit_bounds (a : ℝ) : Set (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) := ⋃ t ∈ canonical_chain (digit_weight S) a S.P.Δ, S.cons_bit t

variable {S} {a : ℝ}

theorem mem_digit_set_iff {d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} : d ∈ digit_set_box_set_digit_bounds S a ↔ ∀ β, ∃ t : ℕ, d β / S.p ^ S.generator_difference_2 = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [digit_set_box_set_digit_bounds, Set.mem_iUnion, ghost_box_membership_iff (digit_weight_ge_one S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩

theorem digit_set_value_bounds {d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (h : d ∈ digit_set_box_set_digit_bounds S a) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    a ≤ S.height_data_distance d β ∧ S.height_data_distance d β < a + S.P.Δ + 1 := by
  simp only [digit_set_box_set_digit_bounds, Set.mem_iUnion, ghost_box_membership_iff (digit_weight_ge_one S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have of_target := digit_floor_bounds S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]

theorem digit_set_sufficient {d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (h : ∀ β, a + 1 ≤ S.height_data_distance d β ∧ S.height_data_distance d β < a + S.P.Δ) :
    d ∈ digit_set_box_set_digit_bounds S a := by
  have own : d ∈ S.cons_bit fun β => d β / S.p ^ S.generator_difference_2 := fun _ => rfl
  refine mem_digit_set_iff.2 fun β => ⟨_, rfl, ?_⟩
  have of_target := digit_floor_bounds S own β
  constructor <;> linarith [(h β).1, (h β).2]

theorem measure_decomposition_box_set_digit_bounds_2 {Z : S.m.N.Sub Unit} (h : S.m.a.G.filtration_data_structure_module_map_teichmuller Z) :
    log_cubed_bound (Z ⊓ S.m.a.G.sub_2 (digit_set_box_set_digit_bounds S a)) = ∑ t ∈ canonical_chain (digit_weight S) a S.P.Δ, log_cubed_bound (Z ⊓ S.stab_sup_pi t) :=
  h.rank_finset_sum _ _ fun _ _ _ _ kernel_nonzero => Set.disjoint_left.2 fun _ hd hd' =>
    kernel_nonzero (funext fun β => (hd β).symm.trans (hd' β))

theorem measure_cell_eq_real_measure {E : Set (growth_parameters (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))} (hE : MeasurableSet E) :
    log_cubed_bound (S.X.C.cell E) = (product_gaussian_measure (alg_hom_rename dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.cell_measure_eq E hE, val_unfold]

theorem g_measure_lower_bound : S.m.a.G.sub_2 (digit_set_box_set_digit_bounds S a) ≤
    S.m.lift (S.X.C.cell (S.P.y_in_G (box_set _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.height_bound_sub fun d hd => (S.m.singleton_measure_lower_bound d).trans (S.m.mono ?_)
  refine S.X.C.cell_monotone_ae (S.P.measurableSet_P_band_measure_sets_5.inter ?_) (S.P.measurableSet_P_band_measure_sets_7 (box_set_measurable _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, mem_icc_zero_to_Q_iff_bounded.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurable_P_y).sub_const _).abs measurable_const
  · have of_target := abs_le.1 (hω.2 β)
    have digit_set_bounds := digit_set_value_bounds hd β
    constructor <;> linarith

theorem g_measure_upper_bound : S.m.lift (S.X.C.cell (S.P.y_in_G (box_set _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.sub_2 (digit_set_box_set_digit_bounds S a) := by
  refine (S.m.cell_measure_upper_bound_unitary_approximation_setup _ (S.P.measurableSet_P_band_measure_sets_7 (box_set_measurable _ _))).trans (S.m.a.G.fixed_points_monotone ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine digit_set_sufficient fun β => ?_
  have of_target := abs_le.1 (hd β)
  have mem_box_set := mem_icc_zero_to_Q_iff_bounded.1 hω.1.2 β
  constructor <;> linarith

theorem subset_box_set_digit_bounds (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.y_in_G (box_set (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.band_bounded_set := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have mem_box_set := mem_icc_zero_to_Q_iff_bounded.1 hω.2 β
  simp only [sieve_parameter_conditions.y, psi_beta] at level mem_box_set
  constructor <;> linarith [S.delta_at_least_eight, S.ok.h_five_n_le_r, S.ratio_pos_x]

theorem norm_lift_lower_bound {E : Set (growth_parameters (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.band_bounded_set) :
    (product_gaussian_measure (alg_hom_rename dep) S.κ).real E ≤ log_cubed_bound (S.m.lift (S.X.C.cell E)) := by
  have embed_lipschitz_homomorphism_fiber_function : E ∩ S.P.lower_bound_set = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have h_bad_ring_empty : E ∩ (S.P.lower_bound_set \ S.P.band_bounded_set) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.lift_bound_3 (S.X.C.cell E)
  rwa [main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.kernel_sub, ← S.X.C.cell_inter_inf _ _ hE S.P.measurableSet_P_band_measure_sets_2,
    ← S.X.C.cell_inter_inf _ _ hE (S.P.measurableSet_P_band_measure_sets_2.diff S.P.measurableSet_P_band_measure_sets_5), embed_lipschitz_homomorphism_fiber_function, h_bad_ring_empty, S.X.C.cell_empty_eq_bot, val_bot_eq_zero_matroid_filtration_valuation,
    sub_zero, measure_cell_eq_real_measure hE] at this

theorem norm_lift_upper_bound {E : Set (growth_parameters (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))} (hE : MeasurableSet E) : log_cubed_bound (S.m.lift (S.X.C.cell E)) ≤
    (product_gaussian_measure (alg_hom_rename dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  have h₁ := S.m.valuation_linear_upper_bound (S.X.C.cell E)
  have h₂ : log_cubed_bound (S.X.C.cell E ⊓ S.X.M S.P) ≤ log_cubed_bound (S.X.C.cell E) := rank_mono_x inf_le_left
  linarith [rank_nonneg_matrix_rank_submodule (S.X.C.cell E ⊓ S.X.kernel_sub S.P), measure_cell_eq_real_measure (S := S) hE]

theorem g_measure_upper_bound_explicit (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : log_cubed_bound (S.m.a.G.sub_2 (digit_set_box_set_digit_bounds S a)) ≤
    (1 + (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  have hΔ := S.delta_at_least_eight
  have hb := epsilon_sum_bound S
  have hb₀ := card_L_nonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.measurable_set_bound (box_set _ (a - 2) (a + S.P.Δ + 3)) (box_set_measurable _ _) fun x hx β => by
    constructor <;> linarith [(mem_icc_zero_to_Q_iff_bounded.1 hx β).1, (mem_icc_zero_to_Q_iff_bounded.1 hx β).2, delta_bound_box_set_digit_bounds S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) ≤ _ :=
    delta_plus_s_pow_upper_bound (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.sigma_tendsto_at_top]) (by linarith)
  rw [box_set_volume (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (rank_mono_x (g_measure_lower_bound (a := a))).trans (norm_lift_upper_bound (S.P.measurableSet_P_band_measure_sets_7 (box_set_measurable _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) * (1 + 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

theorem g_measure_lower_bound_explicit (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) ≤
      log_cubed_bound (S.m.a.G.sub_2 (digit_set_box_set_digit_bounds S a)) := by
  have hΔ := S.delta_at_least_eight
  have hb := epsilon_sum_bound S
  have hb₀ := card_L_nonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.measurable_set_bound (box_set _ (a + 3) (a + S.P.Δ - 3)) (box_set_measurable _ _) fun x hx β => by
    constructor <;> linarith [(mem_icc_zero_to_Q_iff_bounded.1 hx β).1, (mem_icc_zero_to_Q_iff_bounded.1 hx β).2, delta_bound_box_set_digit_bounds S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :=
    delta_minus_s_pow_lower_bound (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.sigma_tendsto_at_top])
  rw [box_set_volume (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (norm_lift_lower_bound (S.P.measurableSet_P_band_measure_sets_7 (box_set_measurable _ _)) (subset_box_set_digit_bounds ha ha')).trans
    (rank_mono_x g_measure_upper_bound)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) * (1 - Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.box_set_digit_bounds
