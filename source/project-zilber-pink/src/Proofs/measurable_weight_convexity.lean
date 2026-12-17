module
public import Proofs.shift_monotone_convexity
import Proofs.antitone_lub_increment_density
import Proofs.scaled_power_increment_density

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space scaled_increment_density
set_option warn.classDefReducibility false
universe u

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convex_on (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.cross_rel S) :=
  scaled_increment_density.convex_on hS ho
private theorem step_norm_nonneg (S : T.Sub ι) : 0 ≤ T.rank_in_subset S := ENNReal.toReal_nonneg
private theorem is_admissible_sub.rel_of_scaled_power (h : T.is_admissible_sub S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.rank_in_subset S) := by
  rw [rel_invariance_under_scaling_scaled_increment_density_3 h hφ, rel_scaling_formula h hφ]

private theorem measurable_from_linear_relation (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ}
    (h : ∀ φ, 0 ≤ φ → T.cross_rel S φ = φ * r) : T.is_admissible_sub S := by
  have hr : t_pow_r_eq T S = r := tendsto_nhds_unique (ratio_tendsto_entropy hS ho)
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => le_antisymm ?_ (le_inf (T.infl_bound_via t ht S hS) ((strict_mono_iff t hS pow_in_class).2 ho))⟩
  refine T.strict ?_
  have e := T.rel_add (le_inf (T.infl_bound_via t ht S hS) ((strict_mono_iff t hS pow_in_class).2 ho)) inf_le_left
  rw [T.rel_inf_eq_rel, rel_shift_eq_linear hS ho ht, hr, ← rel_sub_eq ho ht, h t ht] at e
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (add_zero _).symm))

theorem linear_iff_weight_is_linear (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.is_admissible_sub S ↔ ∀ φ, 0 ≤ φ → T.cross_rel S φ = φ * T.rank_in_subset S :=
  ⟨fun h φ hφ => by rw [cross_rel, h.rel_of_scaled_power hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (step_norm_nonneg S))],
    measurable_from_linear_relation hS ho⟩
theorem full_space_is_valid : T.is_admissible_sub (T.o.pow ι) ∧ T.rank_in_subset (T.o.pow ι) = Fintype.card ι := by
  refine ⟨⟨pow_in_class, le_rfl, fun t ht => inf_eq_right.2 (T.infl_bound_via t ht _ pow_in_class)⟩, ?_⟩
  rw [rank_in_subset, rel_of_equals_card zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem bottom_is_valid : T.is_admissible_sub (⊥ : T.Sub ι) ∧ T.rank_in_subset (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun _ _ => by rw [bot_inf_eq, shift_preserves_bot]⟩, by rw [rank_in_subset, T.rel_zero_of_le bot_le, ENNReal.toReal_zero]⟩
theorem is_admissible_sub.good_map_inter (h : T.is_admissible_sub S) (h' : T.is_admissible_sub S') : T.is_admissible_sub (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [inf_inf_distrib_right, h.2.2 t ht, h'.2.2 t ht, inf_shift_lift_convexity t h.1 h'.1]⟩
theorem is_admissible_sub.inf_map_2 (h : T.is_admissible_sub S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.is_admissible_sub B) :
    T.is_admissible_sub (S ⊓ B.preimage_2 g) := by
  refine ⟨T.inf_map_2 g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι) ≤ (T.nat_poly_bound_growth_bound_predicates t (T.o.pow κ)).preimage_2 g := matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.1 <| by
    rw [← phi_map_matrix_commutes t g pow_in_class]
    exact (strict_mono_iff t (T.map_preserves g _ pow_in_class) pow_in_class).2 (map_le_o_pow g le_rfl)
  rw [translate_inf_matrix_action t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf]
  exact le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans le)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))
theorem is_admissible_sub.sum_submodule (h : T.is_admissible_sub S) {B : T.Sub κ} (hB : T.is_admissible_sub B) :
    T.is_admissible_sub (S.sum_submodule B) ∧ T.rank_in_subset (S.sum_submodule B) = T.rank_in_subset S + T.rank_in_subset B := by
  refine ⟨⟨T.sum_submodule_mem_2 S h.1 B hB.1, by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.pow_sum_decomp]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_monotone h.2.1 hB.2.1, fun t ht => ?_⟩, ?_⟩
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.pow_sum_decomp, translate_preserves_operation t pow_in_class pow_in_class, matroid_structure_entropy_decomposition_determinant_4.Sub.tensor_inf_distrib, h.2.2 t ht, hB.2.2 t ht, translate_preserves_operation t h.1 hB.1]
  · rw [rank_in_subset, matroid_structure_entropy_decomposition_determinant_4.Sub.pow_sum_decomp, translate_preserves_operation 1 pow_in_class pow_in_class, T.rel_comap_additive, ENNReal.toReal_add
      (rel_finite_for_pow_element h.2.1 zero_le_one) (rel_finite_for_pow_element hB.2.1 zero_le_one), rank_in_subset, rank_in_subset]
theorem is_admissible_sub.antitone_eq_of_le (h : T.is_admissible_sub S) (h' : T.is_admissible_sub S') (le : S ≤ S') (e : T.rank_in_subset S' ≤ T.rank_in_subset S) : S = S' := by
  refine le_antisymm le (le_of_shift_le h'.1 h.1 fun φ => T.strict ?_)
  have := rel_split_le le φ
  rw [h'.rel_of_scaled_power φ.cast_nonneg, h.rel_of_scaled_power φ.cast_nonneg] at this
  have key : T.rel S' (T.holds_for_small_eta φ S) + ENNReal.ofReal (φ * T.rank_in_subset S) ≤ 0 + ENNReal.ofReal (φ * T.rank_in_subset S) := by
    rw [zero_add, ← this]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e φ.cast_nonneg)
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key)
theorem is_admissible_sub.rel_scaled_by_t (h : T.is_admissible_sub S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.nat_poly_bound_growth_bound_predicates t S) = ENNReal.ofReal (t * T.rank_in_subset S) := rel_scaling_formula h ht
private theorem is_admissible_sub.rel_shift_extreme (h : T.is_admissible_sub S) (h' : T.is_admissible_sub S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.holds_for_small_eta φ S') = ENNReal.ofReal (φ * (T.rank_in_subset S - T.rank_in_subset S')) := by
  have := rel_split_le le φ
  rw [h.rel_of_scaled_power hφ, h'.rel_of_scaled_power hφ] at this
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (step_norm_nonneg _)), this,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem is_admissible_sub.rel_scaled_le_bound (h : T.is_admissible_sub S) (h' : T.is_admissible_sub S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.holds_for_small_eta φ S') ≤ ENNReal.ofReal (φ * (T.rank_in_subset S - T.rank_in_subset (S ⊓ S'))) :=
  (T.rel_antitone_right_submodule_relation_properties S (sup_le_sup_right inf_le_right _)).trans_eq (h.rel_shift_extreme (h.good_map_inter h') inf_le_left hφ)

private theorem approximation_by_truncation_shift_lift_convexity_3 (hS : S ∈ T.C ι) :
    T.is_infimum_in_C (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.nat_poly_bound_growth_bound_predicates (-t) S) (T.theta_image_set S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.theta_image_set S) (T.holds_for_small_eta φ (T.o.pow ι ⊓ T.nat_poly_bound_growth_bound_predicates (-t) S))) atTop (𝓝 0) :=
  monotone_chain_inf_and_limit (fun _ => (T.C ι).inf_mem pow_in_class (T.power_in_span _ S hS))
    (fun _ _ st => inf_le_inf_left _ (antitone_in_time (neg_le_neg (NNReal.coe_le_coe.2 st)) hS)) pow_in_class
    fun _ => inf_le_left
private theorem rel_truncation_eq_rel (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.theta_image_set S) (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) = T.rel S (T.nat_poly_bound_growth_bound_predicates φ S) := by
  have lim := ((approximation_by_truncation_shift_lift_convexity_3 hS).2 φ).add ((increment_tendsto_rel hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  have e : Tendsto (fun _ : ℝ≥0 => T.rel (T.theta_image_set S) (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι))) atTop (𝓝 (T.rel S (T.nat_poly_bound_growth_bound_predicates φ S))) :=
    lim.congr fun t => by
      simp only [Function.comp_apply, id, increment_as_rel hS]
      exact (rel_split_le ((approximation_by_truncation_shift_lift_convexity_3 hS).1.2.1 _ ⟨t, rfl⟩) φ).symm
  exact tendsto_nhds_unique tendsto_const_nhds e
private theorem measure_projection_eq (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.rank_in_subset (T.theta_image_set S) = t_pow_r_eq T S := by
  rw [rank_in_subset, rel_truncation_eq_rel hS ho zero_le_one, t_pow_r_eq]
theorem extreme_closure_properties (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.is_admissible_sub (T.theta_image_set S) ∧ S ≤ T.theta_image_set S ∧
    Tendsto (fun φ => T.cross_rel S φ / φ) atTop (𝓝 (T.rank_in_subset (T.theta_image_set S))) := by
  have sp := (approximation_by_truncation_shift_lift_convexity_3 hS).1
  have le : S ≤ T.theta_image_set S := (sp.2.1 _ ⟨0, rfl⟩).trans' (le_inf ho (by rw [NNReal.coe_zero, neg_zero, shift_zero_eq_id_shift_lift_convexity hS]))
  refine ⟨measurable_from_linear_relation sp.1 (sp.2.2 _ pow_in_class fun _ ⟨_, e⟩ => e ▸ inf_le_left) (r := t_pow_r_eq T S) fun φ hφ => ?_, le, ?_⟩
  · rw [cross_rel, rel_truncation_eq_rel hS ho hφ, rel_shift_eq_linear hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (density_nonneg_scaled_increment_density S))]
  · rw [measure_projection_eq hS ho]
    exact ratio_tendsto_entropy hS ho
theorem extreme_closure_le (hS : S ∈ T.C ι) (h' : T.is_admissible_sub S') (le : S ≤ S') : T.theta_image_set S ≤ S' := by
  refine (approximation_by_truncation_shift_lift_convexity_3 hS).1.2.2 _ h'.1 ?_
  rintro _ ⟨t, rfl⟩
  have hX := (T.C ι).inf_mem pow_in_class (T.power_in_span (-t) S' h'.1)
  refine (inf_le_inf_left _ ((strict_mono_iff _ hS h'.1).2 le)).trans ((strict_mono_iff t hX h'.1).1 ?_)
  rw [inf_shift_lift_convexity t pow_in_class (T.power_in_span _ S' h'.1), ← add_apply_2 _ _ h'.1, add_neg_cancel, shift_zero_eq_id_shift_lift_convexity h'.1, inf_comm,
    h'.2.2 t t.2]
theorem extreme_closure_inf (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.theta_image_set (S ⊓ S') = T.theta_image_set S ⊓ T.theta_image_set S' := by
  have hi := (T.C ι).inf_mem hS hS'
  have p := (extreme_closure_properties hS ho).1.good_map_inter (extreme_closure_properties hS' ho').1
  have hs : T.theta_image_set S ⊔ T.theta_image_set S' ∈ T.C ι := (T.C ι).sup_mem (extreme_closure_properties hS ho).1.1 (extreme_closure_properties hS' ho').1.1
  have embed_to_r_vector := extreme_closure_properties hi (inf_le_left.trans ho)
  refine embed_to_r_vector.1.antitone_eq_of_le p ?_ ?_
  · exact le_inf (extreme_closure_le hi (extreme_closure_properties hS ho).1 (inf_le_left.trans (extreme_closure_properties hS ho).2.1))
      (extreme_closure_le hi (extreme_closure_properties hS' ho').1 (inf_le_right.trans (extreme_closure_properties hS' ho').2.1))
  · have := modular_lattice_rank_additivity (extreme_closure_properties hS ho).1.1 (extreme_closure_properties hS ho).1.2.1 (extreme_closure_properties hS' ho').1.1 (extreme_closure_properties hS' ho').1.2.1
    have m := entropy_monotone_in_subspace ((T.C ι).sup_mem hS hS') hs (sup_le (extreme_closure_properties hS ho).1.2.1 (extreme_closure_properties hS' ho').1.2.1)
      (sup_le_sup (extreme_closure_properties hS ho).2.1 (extreme_closure_properties hS' ho').2.1)
    have := modular_lattice_rank_additivity hS ho hS' ho'
    rw [← equals_rank (extreme_closure_properties hS ho).1, ← equals_rank (extreme_closure_properties hS' ho').1, measure_projection_eq hS ho, measure_projection_eq hS' ho'] at *
    rw [equals_rank p, measure_projection_eq hi (inf_le_left.trans ho)]
    linarith
theorem extreme_closure_map (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.theta_image_set ((T.theta_image_set S).map g) = T.theta_image_set (S.map g) := by
  have p := extreme_closure_properties hS ho
  have hm := T.map_preserves g _ p.1.1
  have hm' := extreme_closure_properties hm (map_le_o_pow g p.1.2.1)
  have hn := extreme_closure_properties (T.map_preserves g S hS) (map_le_o_pow g ho)
  refine (hn.1.antitone_eq_of_le hm'.1 (extreme_closure_le (T.map_preserves g S hS) hm'.1 ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono g p.2.1).trans hm'.2.1)) ?_).symm
  have k := meet_with_kernel_in_cone g hS
  have k' := meet_with_kernel_in_cone g p.1.1
  have a := rank_decomposition_via_matrix_map g hS ho
  have b := rank_decomposition_via_matrix_map g p.1.1 p.1.2.1
  have := entropy_monotone_in_subspace k k' (inf_le_left.trans p.1.2.1) (inf_le_inf_right _ p.2.1)
  rw [measure_projection_eq hm (map_le_o_pow g p.1.2.1), measure_projection_eq (T.map_preserves g S hS) (map_le_o_pow g ho)]
  rw [← equals_rank p.1, measure_projection_eq hS ho] at b
  linarith
theorem measure_decomposition_via_map (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.rank_in_subset (T.theta_image_set S) = T.rank_in_subset (T.theta_image_set (S.map g)) + T.rank_in_subset (T.theta_image_set (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 g ⊥)) := by
  rw [measure_projection_eq hS ho, measure_projection_eq (T.map_preserves g S hS) (map_le_o_pow g ho), measure_projection_eq (meet_with_kernel_in_cone g hS) (inf_le_left.trans ho),
    rank_decomposition_via_matrix_map g hS ho]
theorem extreme_closure_modular_measure (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.rank_in_subset (T.theta_image_set (S ⊔ S')) + T.rank_in_subset (T.theta_image_set (S ⊓ S')) = T.rank_in_subset (T.theta_image_set S) + T.rank_in_subset (T.theta_image_set S') := by
  rw [measure_projection_eq ((T.C ι).sup_mem hS hS') (sup_le ho ho'), measure_projection_eq ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho),
    measure_projection_eq hS ho, measure_projection_eq hS' ho', modular_lattice_rank_additivity hS ho hS' ho']

theorem exists_minimal_integral {A : ℝ → T.Sub ι} (hA : ∀ b, T.is_admissible_sub (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.is_infimum_in_C (Set.range fun b => T.nat_poly_bound_growth_bound_predicates (-b) (A b)) n ∧
      T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n = ∫ b, (T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  scaled_increment_density.exists_minimal_integral hA anti int
set_option linter.unusedVariables false in
theorem isLUB_of_antitone_extreme {A : ℝ → T.Sub ι} (hA : ∀ b, T.is_admissible_sub (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.is_infimum_in_C (Set.range fun b => T.nat_poly_bound_growth_bound_predicates (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.nat_poly_bound_growth_bound_predicates (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := submodule_set_has_lub (G := Set.range fun b => T.nat_poly_bound_growth_bound_predicates (-b) (A b))
    (by rintro _ ⟨c, rfl⟩; exact T.power_in_span _ _ (hA c).1) ⟨b, congrArg (fun X => T.nat_poly_bound_growth_bound_predicates (-b) X) hb⟩ hn h.2.1
  exact (le_antisymm (lub.2 h.2.1) (h.2.2 N (T.pointwise_bound ι hN) lub.1)) ▸ lub
end ring_like_structure_on_relation

end entropy_decomposition_determinant
