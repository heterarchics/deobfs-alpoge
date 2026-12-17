import Proofs.valuation_subring_residue

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_ring_lifting_residue
open IsLocalRing Polynomial valuation_derivation_degree.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem valuation_subring_from_set {S : Set L} {U : ValuationSubring L} (h : (U : Set L) = S) : metric_extension_exists S = U := by
  have e : ∃ U : ValuationSubring L, (U : Set L) = S := ⟨U, h⟩
  rw [metric_extension_exists, dif_pos e]; exact SetLike.coe_injective (e.choose_spec.trans h.symm)

theorem exists_valuation_subring_from_ball (b : tower_solution L W) : ∃ U : ValuationSubring L, b.ring = U ∧ ∀ x,
    (x ∈ U ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) ≤ 1) ∧
      (U.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) < 1) := by
  obtain ⟨V, P⟩ := b
  obtain ⟨U, hU⟩ := pullback_valuation_subring V.V (residue V.V) (fun a ha => by
      rw [← V.extend_valuation_coe, V.residue_hahn_series_zero_iff a.2, valuation_lt_one_iff_valuation_ring_lifting_residue]; exact ⟨a.2, .inr ha⟩) P.1
  have hm : ∀ x, (x ∈ U ↔ x ∈ V.V ∧ P.1 (V.subgroup_map x) ≤ 1) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.extend_valuation_mem h]⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [V.extend_valuation_mem h] at h'⟩⟩
  refine ⟨U, valuation_subring_from_set (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.extend_valuation_mem h]⟩,
    fun ⟨h, h'⟩ => ⟨h, by rwa [V.extend_valuation_mem h] at h'⟩⟩

theorem valuation_subring_properties_alg_closed [IsAlgClosed (ResidueField W)] (b : tower_solution L W) [transcendence_cone_data (ResidueField W) b.1.residue_field_of_lift] :
    weighted_homogeneous_support_condition W b.ring ∧ ∀ x, ¬ row_op_closed_property K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) < 1) := by
  obtain ⟨U, hb, hU⟩ := exists_valuation_subring_from_ball b
  rw [hb]
  refine ⟨fun a => ⟨fun h => (b.1.above a).1 ((hU _).1.1 h).1, fun h => ?_⟩,
    fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · lift a to W using h
    refine (hU _).1.2 ⟨(b.1.above a).2 a.2, ?_⟩
    rw [b.1.extend_valuation_algebra_map]; exact valuation_unit_bound_valuation_derivation_degree b.2 _
  · obtain ⟨hxV, hxP⟩ := (hU x).1.1 hx
    obtain ⟨a, ha⟩ := residue_surjective (b.2.ev (b.1.subgroup_map x))
    have vars_subset_v := (b.1.above a).2 a.2
    have hlt : U.valuation (x - algebraMap K L a) < 1 := by
      refine (hU _).2.2 ⟨sub_mem hxV vars_subset_v, ?_⟩
      rw [b.1.red_sub hxV vars_subset_v, b.1.extend_valuation_algebra_map, ha]; exact b.2.valuation_sub_algebra_map_lt_one hxP
    exact absurd (hm a) (not_le.2 hlt)

theorem exists_valuation_subring_from_quasi [IsAlgClosed K] [transcendence_cone_data K L] (Q : place_type_measure_minkowski_constructions K L) : ∃ U : ValuationSubring L, core_K_indexed W Q = U ∧ ∀ x,
    (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
      (U.valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨φ, hφ⟩ := Q.ev_factors_through_ring_hom
  obtain ⟨U, hU⟩ := pullback_valuation_subring Q.1.valuationSubring φ (fun a ha => by
      rw [hφ, Q.residue_map_eq_zero_iff ((Valuation.mem_valuationSubring_iff _ _).1 a.2)]
      have h1 : 1 < Q.1 (a : L)⁻¹ := not_le.1 fun h => ha ((Valuation.mem_valuationSubring_iff _ _).2 h)
      rw [map_inv₀] at h1
      rcases eq_or_ne (Q.1 a) 0 with h0 | h0
      · rw [h0]; exact zero_lt_one
      · exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 h1) W.valuation
  have hm : ∀ x, (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff] at h'⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff]⟩⟩
  refine ⟨U, valuation_subring_from_set (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ] at h'⟩, fun ⟨h, h'⟩ => ⟨h, by rwa [hφ]⟩⟩

theorem valuation_subring_properties_quasi [IsAlgClosed K] [transcendence_cone_data K L] (Q : place_type_measure_minkowski_constructions K L) : weighted_homogeneous_support_condition W (core_K_indexed W Q) ∧ ∀ x, ¬ row_op_closed_property K (core_K_indexed W Q) x ∧
    (x ∈ core_K_indexed W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((core_K_indexed W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨U, hs, hU⟩ := exists_valuation_subring_from_quasi (W := W) Q
  rw [hs]
  refine ⟨fun a => ?_, fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · rw [(hU _).1, Q.valuation_residue_unique (f := algebraMap K L a) (a := a) (by simp)]
    exact ⟨fun h => h.2, fun h => ⟨valuation_unit_bound_valuation_derivation_degree Q a, h⟩⟩
  · obtain ⟨hxQ, -⟩ := (hU x).1.1 hx
    have hlt : U.valuation (x - algebraMap K L (Q.ev x)) < 1 := by
      refine (hU _).2.2 ⟨(Q.valuation_sub_algebra_map_lt_one hxQ).le, ?_⟩
      rw [(Q.residue_map_eq_zero_iff (Q.valuation_sub_algebra_map_lt_one hxQ).le).2 (Q.valuation_sub_algebra_map_lt_one hxQ), map_zero]; exact zero_lt_one
    exact absurd (hm _) (not_le.2 hlt)

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_ring_lifting_residue
