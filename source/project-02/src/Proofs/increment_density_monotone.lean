module

public import Proofs.shift_order_isomorphism
public import Proofs.modular_law_relations
public import Proofs.submodule_pow_relations
import Proofs.midpoint_convexity_integral

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.scaled_increment_density
open ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem scaled_power_in_carrier (φ : ℝ) : T.power_2 φ (T.o.pow ι) ∈ T.C ι := T.power_in_span_2 φ _ pow_in_class

theorem scaled_power_additivity (s t : ℝ) : T.power_2 s (T.power_2 t (T.o.pow ι)) = T.power_2 (s + t) (T.o.pow ι) := (power_additive_equiv s t pow_in_class).symm

theorem rel_scaled_full_space_eq_card {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.power_2 φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← rel_scaled_by_t (-φ) pow_in_class (scaled_power_in_carrier φ), scaled_power_additivity, neg_add_cancel, shift_zero_eq_id_shift_lift_convexity pow_in_class,
    T.h_power_shift (-φ) ⟨_, T.T_o_in_C_unit ι⟩, neg_neg]
  exact (T.shift_bound φ ι h).2

theorem rel_scaled_sub_full_space_bound (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.power_2 φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.rel_mono_left_modular_lattice_metric_2 ho _).trans (rel_scaled_full_space_eq_card h).le

theorem relation_finite_under_power (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.power_2 φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rel_scaled_sub_full_space_bound ho h)

theorem rel_scaled_eq (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.cross_rel S φ) = T.rel S (T.power_2 φ (T.o.pow ι)) := ENNReal.ofReal_toReal (relation_finite_under_power ho h)

theorem distance_nonneg_orthogonal_pair_lattice_steps (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.cross_rel S φ := ENNReal.toReal_nonneg

theorem monotone_in_subset (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.cross_rel S φ ≤ T.cross_rel S' φ :=
  ENNReal.toReal_mono (relation_finite_under_power ho h) (T.rel_mono_left_modular_lattice_metric_2 le _)

theorem rel_scaled_additivity_over_intermediate (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.power_2 φ (T.o.pow ι)) = T.rel S (T.shift_join φ B) + T.rel B (T.power_2 φ (T.o.pow ι)) := by
  rw [← T.rel_sup_right S, T.rel_add (le_sup_right : _ ≤ T.shift_join φ B) (sup_le_sup_right le _), shift_join, T.rel_sup_right,
    sup_comm S, T.rel_sup_left_simplify le_sup_right]

def map_2 (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.power_2 φ (T.o.pow ι)) (T.power_2 (φ + ϑ) (T.o.pow ι))

theorem rel_shift_add_increment_scaled_increment_density_2 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.power_2 (φ + ϑ) (T.o.pow ι)) = T.rel S (T.power_2 φ (T.o.pow ι)) + map_2 S φ ϑ := by
  have le : T.power_2 (φ + ϑ) (T.o.pow ι) ≤ T.power_2 φ (T.o.pow ι) := shift_antitone_in_t (le_add_of_nonneg_right h) pow_in_class
  rw [← T.rel_inf_eq_rel, T.rel_add (inf_le_inf_left S le) inf_le_left, T.rel_inf_eq_rel, map_2]
  congr 1
  exact T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_right_comm S _ S, inf_idem])

theorem increment_bounded_by_card_scaled_increment_density_2 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : map_2 S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  refine (T.rel_mono_left_modular_lattice_metric_2 inf_le_right _).trans_eq ?_
  rw [← scaled_power_additivity, rel_scaled_by_t φ pow_in_class (scaled_power_in_carrier ϑ), rel_scaled_full_space_eq_card h]

theorem increment_finite (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : map_2 S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (increment_bounded_by_card_scaled_increment_density_2 S φ h)

theorem cumulative_increment_to_real (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (h_threshold_pos : 0 ≤ ϑ) :
    T.cross_rel S (φ + ϑ) - T.cross_rel S φ = (map_2 S φ ϑ).toReal := by
  rw [cross_rel, rel_shift_add_increment_scaled_increment_density_2 S φ h_threshold_pos, ENNReal.toReal_add (relation_finite_under_power ho hφ) (increment_finite S φ h_threshold_pos), cross_rel,
    add_sub_cancel_left]

theorem increment_monotone_in_phase (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : map_2 S φ ϑ ≤ map_2 S (δ + φ) ϑ := by
  rw [map_2, map_2, ← rel_scaled_by_t δ ((T.C ι).inf_mem hS (scaled_power_in_carrier φ)) (scaled_power_in_carrier _), shift_inf δ hS (scaled_power_in_carrier φ),
    scaled_power_additivity, scaled_power_additivity, add_assoc]
  exact T.rel_mono_left_modular_lattice_metric_2 (inf_le_inf_right _ (T.infl_bound_via δ hδ S hS)) _

theorem increment_as_rel_formula (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    map_2 S φ ϑ = T.rel (T.o.pow ι ⊓ T.power_2 (-φ) S) (T.power_2 ϑ (T.o.pow ι)) := by
  have hφ := T.power_in_span_2 (-φ) S hS
  rw [← rel_scaled_by_t φ ((T.C ι).inf_mem pow_in_class hφ) (scaled_power_in_carrier _), shift_inf φ pow_in_class hφ, ← power_additive_equiv _ _ hS,
    add_neg_cancel, shift_zero_eq_id_shift_lift_convexity hS, scaled_power_additivity, inf_comm, map_2]

theorem cumulative_continuous_on (ho : S ≤ T.o.pow ι) : ContinuousOn (T.cross_rel S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_le_add_mul (Fintype.card ι) fun x hx y hy => ?_).continuousOn
  rcases le_total x y with h | h
  · have := cumulative_increment_to_real ho hx (sub_nonneg.2 h)
    rw [add_sub_cancel] at this
    have h₁ : 0 ≤ ((Fintype.card ι : NNReal) : ℝ) * dist x y := by positivity
    linarith [ENNReal.toReal_nonneg (a := map_2 S x (y - x))]
  · have := cumulative_increment_to_real ho hy (sub_nonneg.2 h)
    have h₁ := ENNReal.toReal_le_of_le_ofReal (by positivity [sub_nonneg.2 h]) (increment_bounded_by_card_scaled_increment_density_2 S y (sub_nonneg.2 h))
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), NNReal.coe_natCast]
    linarith

theorem distance_convex (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.cross_rel S) := by
  refine midpoint_convexity_implies_convex (cumulative_continuous_on ho) fun c h h₀ hc => ?_
  have h₁ := cumulative_increment_to_real ho hc h₀
  have h₂ := cumulative_increment_to_real ho (show 0 ≤ c by linarith) h₀
  have h₃ := ENNReal.toReal_mono (increment_finite S _ h₀) (increment_monotone_in_phase hS (c - h) h h₀)
  rw [add_sub_cancel] at h₃
  rw [sub_add_cancel] at h₁
  linarith

theorem increment_tendsto_rel_shift (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => map_2 S φ t) atTop (𝓝 (T.rel S (T.power_2 t S))) := by
  have lim := (rel_tendsto_under_translation hS (T.power_in_span_2 t S hS)).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  refine lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have e := rel_scaled_additivity_over_intermediate (T.infl_bound_via t ht S hS) (φ + t)
  rw [rel_shift_add_increment_scaled_increment_density_2 S φ ht, add_comm φ t, ← scaled_power_additivity, rel_scaled_by_t t hS (scaled_power_in_carrier φ), add_comm] at e
  change T.rel (T.shift_join (φ + t) S) (T.shift_join (φ + t) (T.power_2 t S)) = map_2 S φ t
  rw [(ENNReal.add_left_inj (relation_finite_under_power ho hφ)).1 e, add_comm φ t, shift_join, sup_comm, shift_join,
    T.rel_sup_left_simplify le_sup_right]

theorem rel_shift_self_finite (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.power_2 t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (increment_tendsto_rel_shift hS ho ht) fun φ => increment_bounded_by_card_scaled_increment_density_2 S φ ht)

variable (T) in
def valuation_subring_ring_hom_quadratic_adjoin_valuation (S : T.Sub ι) : ℝ := (T.rel S (T.power_2 1 S)).toReal

theorem density_nonneg_scaled_increment_density (S : T.Sub ι) : 0 ≤ valuation_subring_ring_hom_quadratic_adjoin_valuation T S := ENNReal.toReal_nonneg

theorem rel_shift_self_linear (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.power_2 t S) = ENNReal.ofReal (t * valuation_subring_ring_hom_quadratic_adjoin_valuation T S) := by
  have lin := additive_nonneg_is_linear_entropy_decomposition_determinant_2 (l := fun a => (T.rel S (T.power_2 a S)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) ht
  · rw [valuation_subring_ring_hom_quadratic_adjoin_valuation, ← lin, ENNReal.ofReal_toReal (rel_shift_self_finite hS ho ht)]
  · rw [← ENNReal.toReal_add (rel_shift_self_finite hS ho ha) (rel_shift_self_finite hS ho hb),
      T.rel_add (shift_antitone_in_t (le_add_of_nonneg_right hb) hS) (T.infl_bound_via a ha S hS), power_additive_equiv a b hS,
      rel_scaled_by_t a hS (T.power_in_span_2 b S hS)]

theorem cumulative_difference_tendsto_density (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.cross_rel S (φ + t) - T.cross_rel S φ) atTop (𝓝 (t * valuation_subring_ring_hom_quadratic_adjoin_valuation T S)) := by
  have lim := (ENNReal.tendsto_toReal (rel_shift_self_finite hS ho ht)).comp (increment_tendsto_rel_shift hS ho ht)
  rw [rel_shift_self_linear hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (density_nonneg_scaled_increment_density S))] at lim
  exact lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (cumulative_increment_to_real ho hφ ht).symm)

theorem cumulative_ratio_tendsto_density (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.cross_rel S φ / φ) atTop (𝓝 (valuation_subring_ring_hom_quadratic_adjoin_valuation T S)) := by
  refine convex_function_over_x_converges (distance_convex hS ho) (distance_nonneg_orthogonal_pair_lattice_steps S) (fun φ hφ => ?_)
    (by simpa using cumulative_difference_tendsto_density hS ho zero_le_one)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hφ (density_nonneg_scaled_increment_density S)) ?_
  rw [← rel_shift_self_linear hS ho hφ]
  exact T.rel_antimono_right S ((shift_le_iff φ hS pow_in_class).2 ho)

theorem function_monotone_in_second_arg (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : valuation_subring_ring_hom_quadratic_adjoin_valuation T S ≤ valuation_subring_ring_hom_quadratic_adjoin_valuation T S' :=
  le_of_tendsto_of_tendsto (cumulative_ratio_tendsto_density hS (le.trans ho)) (cumulative_ratio_tendsto_density hS' ho)
    ((eventually_ge_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (monotone_in_subset ho le hφ) hφ)

theorem modular_function_additivity (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    valuation_subring_ring_hom_quadratic_adjoin_valuation T (S ⊔ S') + valuation_subring_ring_hom_quadratic_adjoin_valuation T (S ⊓ S') = valuation_subring_ring_hom_quadratic_adjoin_valuation T S + valuation_subring_ring_hom_quadratic_adjoin_valuation T S' := by
  have e := T.rel_modular_law_pair (T.infl_bound_via 1 zero_le_one S hS) (T.infl_bound_via 1 zero_le_one S' hS')
  rw [← shift_sup_x 1 hS hS', ← shift_inf 1 hS hS'] at e
  rw [valuation_subring_ring_hom_quadratic_adjoin_valuation, valuation_subring_ring_hom_quadratic_adjoin_valuation, valuation_subring_ring_hom_quadratic_adjoin_valuation, valuation_subring_ring_hom_quadratic_adjoin_valuation, ← ENNReal.toReal_add (rel_shift_self_finite hS ho zero_le_one)
    (rel_shift_self_finite hS' ho' zero_le_one), e, ENNReal.toReal_add
    (rel_shift_self_finite ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (rel_shift_self_finite ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one)]

theorem map_le_o_pow (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono g ho).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_le g _)

theorem meet_with_kernel_in_cone (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T g ⊥ ∈ T.C ι :=
  T.inf_map_2 g S hS ⊥ (T.bot_mem' κ)

theorem modular_function_split_via_matrix (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    valuation_subring_ring_hom_quadratic_adjoin_valuation T S = valuation_subring_ring_hom_quadratic_adjoin_valuation T (S.map g) + valuation_subring_ring_hom_quadratic_adjoin_valuation T (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T g ⊥) := by
  have e : T.rel (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T g ⊥) (T.power_2 1 S) =
      T.rel (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T g ⊥) (T.power_2 1 (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T g ⊥)) := by
    rw [shift_inf_comap_shift_lift_convexity 1 g hS (T.bot_mem' κ), shift_bot_x]
    exact T.rel_eq_of_inf_eq (by rw [inf_comm (T.power_2 1 S), ← inf_assoc, inf_right_idem])
  rw [valuation_subring_ring_hom_quadratic_adjoin_valuation, T.rel_decomposition_submodule_relation_properties g (T.infl_bound_via 1 zero_le_one S hS), e, ← shift_map_shift_lift_convexity 1 g hS, ENNReal.toReal_add
    (rel_shift_self_finite (T.map_preserves g S hS) (map_le_o_pow g ho) zero_le_one)
    (rel_shift_self_finite (meet_with_kernel_in_cone g hS) (inf_le_left.trans ho) zero_le_one), valuation_subring_ring_hom_quadratic_adjoin_valuation, valuation_subring_ring_hom_quadratic_adjoin_valuation]

theorem rel_invariance_under_scaling_scaled_increment_density_2 (h : T.approximation_data_structure_dual_basis_and_approximation S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.power_2 t (T.o.pow ι)) = T.rel S (T.power_2 t S) := by rw [← h.2.2 t ht, T.rel_inf_eq_rel]

theorem equals_modular_function (h : T.approximation_data_structure_dual_basis_and_approximation S) : T.rank_in_subset S = valuation_subring_ring_hom_quadratic_adjoin_valuation T S := by rw [rank_in_subset, rel_invariance_under_scaling_scaled_increment_density_2 h zero_le_one, valuation_subring_ring_hom_quadratic_adjoin_valuation]

theorem rel_scaling_formula (h : T.approximation_data_structure_dual_basis_and_approximation S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.power_2 t S) = ENNReal.ofReal (t * T.rank_in_subset S) := by rw [rel_shift_self_linear h.1 h.2.1 ht, equals_modular_function h]

end entropy_decomposition_determinant.scaled_increment_density
