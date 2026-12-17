module
public import Proofs.shift_monotone_convexity
public import Proofs.relation_modular_law
public import Proofs.pow_submodule_relation
import Proofs.midpoint_convexity_integral

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.scaled_increment_density
open ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem scaled_power_in_carrier (φ : ℝ) : T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) ∈ T.C ι := T.power_in_span φ _ pow_in_class

theorem additive_composition (s t : ℝ) : T.nat_poly_bound_growth_bound_predicates s (T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι)) = T.nat_poly_bound_growth_bound_predicates (s + t) (T.o.pow ι) :=
  (add_apply_2 s t pow_in_class).symm

theorem rel_of_equals_card {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← rel_scaled_by_t (-φ) pow_in_class (scaled_power_in_carrier φ), additive_composition, neg_add_cancel, shift_zero_eq_id_shift_lift_convexity pow_in_class,
    show T.nat_poly_bound_growth_bound_predicates (-φ) (T.o.pow ι) = _ from T.h_power_shift (-φ) ⟨_, T.o_in_C_unit ι⟩, neg_neg]; exact (T.shift_bound φ ι h).2

theorem rel_scaled_sub_full_space_bound (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.rel_mono_left_modular_lattice_metric_3 ho _).trans (rel_of_equals_card h).le

theorem rel_finite_for_pow_element (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rel_scaled_sub_full_space_bound ho h)

theorem rel_sub_eq (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.cross_rel S φ) = T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) :=
  ENNReal.ofReal_toReal (rel_finite_for_pow_element ho h)

theorem nonneg_orthogonal_pair_lattice_steps_2 (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.cross_rel S φ := ENNReal.toReal_nonneg

theorem monotone_in_subset (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.cross_rel S φ ≤ T.cross_rel S' φ :=
  ENNReal.toReal_mono (rel_finite_for_pow_element ho h) (T.rel_mono_left_modular_lattice_metric_3 le _)

private theorem rel_decompose_sub (S : T.Sub ι) {Q Q' : T.Sub ι} (h : Q' ≤ Q) :
    T.rel S Q' = T.rel S Q + T.rel (S ⊓ Q) Q' := by
  rw [← T.rel_inf_eq_rel S Q', T.rel_add (inf_le_inf_left S h) inf_le_left, T.rel_inf_eq_rel]; congr 1
  exact T.rel_meet_congr (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)))

theorem rel_split_le (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) = T.rel S (T.holds_for_small_eta φ B) + T.rel B (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) := by
  rw [rel_decompose_sub S (le_sup_right : T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) ≤ T.holds_for_small_eta φ B)]; congr 1
  rw [inf_comm, sup_inf_assoc_of_le _ le, sup_comm, T.rel_sup_of_le_right inf_le_left]

def core_morphism_map (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) (T.nat_poly_bound_growth_bound_predicates (φ + ϑ) (T.o.pow ι))

theorem rel_shift_add_increment_scaled_increment_density_3 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.nat_poly_bound_growth_bound_predicates (φ + ϑ) (T.o.pow ι)) = T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) + core_morphism_map S φ ϑ :=
  rel_decompose_sub S (antitone_in_time (le_add_of_nonneg_right h) pow_in_class)

theorem increment_bounded_by_card_scaled_increment_density_3 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : core_morphism_map S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  unfold core_morphism_map; refine (T.rel_mono_left_modular_lattice_metric_3 inf_le_right _).trans (le_of_eq ?_)
  rw [← additive_composition, rel_scaled_by_t φ pow_in_class (scaled_power_in_carrier ϑ), rel_of_equals_card h]

theorem increment_finite (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : core_morphism_map S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (increment_bounded_by_card_scaled_increment_density_3 S φ h)

theorem diff_equals_increment_toReal (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (h_threshold_pos : 0 ≤ ϑ) :
    T.cross_rel S (φ + ϑ) - T.cross_rel S φ = (core_morphism_map S φ ϑ).toReal := by
  unfold ring_like_structure_on_relation.cross_rel
  rw [rel_shift_add_increment_scaled_increment_density_3 S φ h_threshold_pos, ENNReal.toReal_add (rel_finite_for_pow_element ho hφ) (increment_finite S φ h_threshold_pos), add_sub_cancel_left]

theorem increment_monotone_in_base (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : core_morphism_map S φ ϑ ≤ core_morphism_map S (δ + φ) ϑ := by
  unfold core_morphism_map
  rw [← rel_scaled_by_t δ ((T.C ι).inf_mem hS (scaled_power_in_carrier φ)) (scaled_power_in_carrier _), additive_composition, inf_shift_lift_convexity δ hS (scaled_power_in_carrier φ),
    additive_composition, ← add_assoc]; exact T.rel_mono_left_modular_lattice_metric_3 (inf_le_inf_right _ (T.infl_bound_via δ hδ S hS)) _

theorem increment_as_rel (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    core_morphism_map S φ ϑ = T.rel (T.o.pow ι ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) S) (T.nat_poly_bound_growth_bound_predicates ϑ (T.o.pow ι)) := by
  unfold core_morphism_map
  rw [← rel_scaled_by_t (-φ) ((T.C ι).inf_mem hS (scaled_power_in_carrier φ)) (scaled_power_in_carrier _), inf_shift_lift_convexity (-φ) hS (scaled_power_in_carrier φ),
    additive_composition, additive_composition, neg_add_cancel, neg_add_cancel_left, shift_zero_eq_id_shift_lift_convexity pow_in_class, inf_comm]

private theorem lipschitz_scaled_increment_density (ho : S ≤ T.o.pow ι) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ T.cross_rel S y - T.cross_rel S x ∧ T.cross_rel S y - T.cross_rel S x ≤ (y - x) * Fintype.card ι := by
  have e := diff_equals_increment_toReal ho hx (sub_nonneg.2 hxy)
  rw [add_sub_cancel] at e
  rw [e]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.2 hxy) (Nat.cast_nonneg _))
    (increment_bounded_by_card_scaled_increment_density_3 S x (sub_nonneg.2 hxy))⟩

theorem continuous_on_scaled_increment_density (ho : S ≤ T.o.pow ι) : ContinuousOn (T.cross_rel S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (Fintype.card ι : NNReal)) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
  rcases le_total x y with h | h
  · have := lipschitz_scaled_increment_density ho hx h; rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith [this.1, this.2]
  · have := lipschitz_scaled_increment_density ho hy h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg this.1]
    linarith [this.2]

theorem convex_on (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.cross_rel S) :=
  midpoint_concavity_implies_convex (continuous_on_scaled_increment_density ho) fun c h h₀ h₁ => by
  have e₁ := diff_equals_increment_toReal ho h₁ h₀
  have e₂ := diff_equals_increment_toReal ho (h₁.trans (sub_le_self c h₀)) h₀
  have m := increment_monotone_in_base hS (c - h) h h₀
  rw [sub_add_cancel] at e₁
  rw [add_sub_cancel] at m
  linarith [ENNReal.toReal_mono (increment_finite S c h₀) m]

theorem increment_tendsto_rel (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => core_morphism_map S φ t) atTop (𝓝 (T.rel S (T.nat_poly_bound_growth_bound_predicates t S))) := by
  refine ((rel_tendsto_at_top hS (T.power_in_span t S hS)).comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ
  have e := rel_split_le (T.infl_bound_via t ht S hS) (φ + t)
  rw [rel_shift_add_increment_scaled_increment_density_3 S φ ht, add_comm φ t, ← additive_composition, rel_scaled_by_t t hS (scaled_power_in_carrier φ)] at e
  show T.rel (T.holds_for_small_eta (φ + t) S) (T.holds_for_small_eta (φ + t) (T.nat_poly_bound_growth_bound_predicates t S)) = _
  rw [(ENNReal.add_right_inj (rel_finite_for_pow_element ho hφ)).1 (e.trans (add_comm _ _)), add_comm]
  simp only [ring_like_structure_on_relation.holds_for_small_eta]; rw [sup_comm S, T.rel_sup_of_le_right le_sup_right]

private theorem increment_le_limit (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) (φ : ℝ) :
    core_morphism_map S φ t ≤ T.rel S (T.nat_poly_bound_growth_bound_predicates t S) :=
  ge_of_tendsto ((increment_tendsto_rel hS ho ht).comp (tendsto_atTop_add_const_right _ φ tendsto_id))
    ((eventually_ge_atTop 0).mono fun _ hδ => increment_monotone_in_base hS φ t hδ)

theorem rel_shift_self_finite (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.nat_poly_bound_growth_bound_predicates t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (increment_tendsto_rel hS ho ht) fun φ => increment_bounded_by_card_scaled_increment_density_3 S φ ht)

variable (T) in
def t_pow_r_eq (S : T.Sub ι) : ℝ := (T.rel S (T.nat_poly_bound_growth_bound_predicates 1 S)).toReal

theorem density_nonneg_scaled_increment_density (S : T.Sub ι) : 0 ≤ t_pow_r_eq T S := ENNReal.toReal_nonneg

theorem rel_shift_eq_linear (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.nat_poly_bound_growth_bound_predicates t S) = ENNReal.ofReal (t * t_pow_r_eq T S) := by
  have add : ∀ a b, 0 ≤ a → 0 ≤ b → T.rel S (T.nat_poly_bound_growth_bound_predicates (a + b) S) = T.rel S (T.nat_poly_bound_growth_bound_predicates a S) + T.rel S (T.nat_poly_bound_growth_bound_predicates b S) :=
    fun a b ha hb => by
      rw [add_apply_2 a b hS, T.rel_add ((strict_mono_iff a (T.power_in_span b S hS) hS).2 (T.infl_bound_via b hb S hS)) (T.infl_bound_via a ha S hS),
        rel_scaled_by_t a hS (T.power_in_span b S hS)]
  have := additive_nonneg_is_linear_entropy_decomposition_determinant_3 (l := fun a => (T.rel S (T.nat_poly_bound_growth_bound_predicates a S)).toReal) (fun a b ha hb => by
    simp only [add a b ha hb, ENNReal.toReal_add (rel_shift_self_finite hS ho ha) (rel_shift_self_finite hS ho hb)])
    (fun _ _ => ENNReal.toReal_nonneg) ht
  rw [← ENNReal.ofReal_toReal (rel_shift_self_finite hS ho ht)]; exact congrArg ENNReal.ofReal this

theorem diff_tendsto_entropy (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.cross_rel S (φ + t) - T.cross_rel S φ) atTop (𝓝 (t * t_pow_r_eq T S)) := by
  have h := (ENNReal.tendsto_toReal (rel_shift_self_finite hS ho ht)).comp (increment_tendsto_rel hS ho ht)
  rw [rel_shift_eq_linear hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (density_nonneg_scaled_increment_density S))] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (diff_equals_increment_toReal ho hφ ht).symm)

theorem ratio_tendsto_entropy (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.cross_rel S φ / φ) atTop (𝓝 (t_pow_r_eq T S)) := by
  refine convex_growth_rate_limit (convex_on hS ho) (nonneg_orthogonal_pair_lattice_steps_2 S) (fun x hx => ?_)
    (by simpa only [one_mul] using diff_tendsto_entropy hS ho zero_le_one)
  have z : T.cross_rel S 0 = 0 := by rw [ring_like_structure_on_relation.cross_rel, shift_zero_eq_id_shift_lift_convexity pow_in_class, T.rel_zero_of_le ho, ENNReal.toReal_zero]
  have e := diff_equals_increment_toReal ho le_rfl hx
  rw [zero_add, z, sub_zero] at e
  rw [e, ← ENNReal.toReal_ofReal (mul_nonneg hx (density_nonneg_scaled_increment_density S)), ← rel_shift_eq_linear hS ho hx]
  exact ENNReal.toReal_mono (rel_shift_self_finite hS ho hx) (increment_le_limit hS ho hx 0)

theorem entropy_monotone_in_subspace (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : t_pow_r_eq T S ≤ t_pow_r_eq T S' :=
  le_of_tendsto_of_tendsto (ratio_tendsto_entropy hS (le.trans ho)) (ratio_tendsto_entropy hS' ho)
    ((eventually_gt_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (monotone_in_subset ho le hφ.le) hφ.le)

theorem modular_lattice_rank_additivity (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    t_pow_r_eq T (S ⊔ S') + t_pow_r_eq T (S ⊓ S') = t_pow_r_eq T S + t_pow_r_eq T S' := by
  have e := T.rel_modular_identity_submodule_relation_properties (T.infl_bound_via 1 zero_le_one S hS) (T.infl_bound_via 1 zero_le_one S' hS')
  rw [← sup_shift_lift_convexity 1 hS hS', ← inf_shift_lift_convexity 1 hS hS'] at e
  unfold t_pow_r_eq
  rw [← ENNReal.toReal_add (rel_shift_self_finite ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (rel_shift_self_finite ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one), ← e,
    ENNReal.toReal_add (rel_shift_self_finite hS ho zero_le_one) (rel_shift_self_finite hS' ho' zero_le_one)]

theorem map_le_o_pow (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono g ho).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps g _)

theorem meet_with_kernel_in_cone (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 g ⊥ ∈ T.C ι :=
  T.inf_map_2 g S hS ⊥ (T.bot_mem' κ)

theorem rank_decomposition_via_matrix_map (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    t_pow_r_eq T S = t_pow_r_eq T (S.map g) + t_pow_r_eq T (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 g ⊥) := by
  have k : T.rel (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 g ⊥) (T.nat_poly_bound_growth_bound_predicates 1 S) = T.rel (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 g ⊥) (T.nat_poly_bound_growth_bound_predicates 1 (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 g ⊥)) := by
    rw [translate_inf_matrix_action 1 g hS (T.bot_mem' κ), shift_preserves_bot]
    exact T.rel_meet_congr (le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left))
  unfold t_pow_r_eq
  rw [T.rel_decomposition_map g (T.infl_bound_via 1 zero_le_one S hS), ← phi_map_matrix_commutes 1 g hS, k,
    ENNReal.toReal_add (rel_shift_self_finite (T.map_preserves g S hS) (map_le_o_pow g ho) zero_le_one)
      (rel_shift_self_finite (meet_with_kernel_in_cone g hS) (inf_le_left.trans ho) zero_le_one)]

theorem rel_invariance_under_scaling_scaled_increment_density_3 (h : T.is_admissible_sub S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι)) = T.rel S (T.nat_poly_bound_growth_bound_predicates t S) := by rw [← T.rel_inf_eq_rel, h.2.2 t ht]

theorem equals_rank (h : T.is_admissible_sub S) : T.rank_in_subset S = t_pow_r_eq T S := by unfold t_pow_r_eq ring_like_structure_on_relation.rank_in_subset; rw [rel_invariance_under_scaling_scaled_increment_density_3 h zero_le_one]

theorem rel_scaling_formula (h : T.is_admissible_sub S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.nat_poly_bound_growth_bound_predicates t S) = ENNReal.ofReal (t * T.rank_in_subset S) := by rw [rel_shift_eq_linear h.1 h.2.1 ht, equals_rank h]

end entropy_decomposition_determinant.scaled_increment_density
