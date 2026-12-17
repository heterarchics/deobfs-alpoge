module

public import Proofs.bounded_polynomial_cardinality
public import Proofs.measurable_band_sets
import Proofs.graded_component_map
import Proofs.annihilator_idempotent
import Proofs.indicator_matrix_lattice

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : finite_strict_complete_distance.{0} (peirce_condition p)} {κ : ℝ}

namespace main_structure_unitary_approximation_setup
omit [DecidableEq B] in
private theorem first_coordinate_set_measurable (P : valid_params_probabilistic_independence_bounds) : MeasurableSet (P.matrix_is_real : Set (OpSubgroupStructure B)) := by
  unfold valid_params_probabilistic_independence_bounds.matrix_is_real abs_ev; measurability

omit [DecidableEq B] in
private theorem second_coordinate_set_measurable (P : valid_params_probabilistic_independence_bounds) : MeasurableSet (P.PerfectoidData : Set (OpSubgroupStructure B)) := by
  unfold valid_params_probabilistic_independence_bounds.PerfectoidData valid_params_probabilistic_independence_bounds.band_set abs_ev; measurability

variable (X : main_structure_unitary_approximation_setup p Ω j κ)
theorem measure_axioms_and_cell_properties : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.sub_map_by_endomorphism (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.is_orthogonal_at_level S ↔ ∀ E, MeasurableSet E → Sub.sub_map_by_endomorphism (X.e E) S ≤ S :=
  (exists_multiplicative_additive_measure_from_cell X.C).choose_spec
theorem cell_le_measure_bound (P : valid_params_probabilistic_independence_bounds) : X.kernel_sub P ≤ X.M P :=
  X.C.cell_monotone_ae_subset ((first_coordinate_set_measurable P).diff (second_coordinate_set_measurable P)) (first_coordinate_set_measurable P) Set.diff_subset.eventuallyLE
abbrev sq_matrix (P : valid_params_probabilistic_independence_bounds) : finite_strict_complete_distance.{0} (peirce_condition p) := Ω.interval_module (X.kernel_sub P) (X.M P) (X.cell_le_measure_bound P)
abbrev transpose_2 (P : valid_params_probabilistic_independence_bounds) (S : Ω.Sub Unit) : (X.sq_matrix P).Sub Unit := interval_submodule_map (X.cell_le_measure_bound P) Unit S
def exp_lower_bound_H (P : valid_params_probabilistic_independence_bounds) (D : ℕ) (ω : OpSubgroupStructure B) (β : B) : ℤ :=
  ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem step_filter_upper_bound {E F : Set (OpSubgroupStructure B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.cell_monotone_ae_subset hE hF h.eventuallyLE

private theorem cell_intersection_identity {E F : Set (OpSubgroupStructure B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).sub_map_by_endomorphism (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.measure_axioms_and_cell_properties.2.2.2.1 F hF, ← Sub.sub_map_by_endomorphism_mul, ← X.measure_axioms_and_cell_properties.2.1 E F hE hF,
    X.measure_axioms_and_cell_properties.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (E : Set (OpSubgroupStructure B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).sub_map_by_endomorphism f ≤ X.C.cell E

variable {X} in
private theorem Stab.convex_inter {f : Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {E F : Set (OpSubgroupStructure B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∩ F) :=
  ⟨hE.1.inter hF.1, by
    rw [X.C.cell_inter_inf _ _ hE.1 hF.1]
    exact le_inf (((Sub.gc_map_comap_algEndo f).monotone_l inf_le_left).trans hE.2)
      (((Sub.gc_map_comap_algEndo f).monotone_l inf_le_right).trans hF.2)⟩

variable {X} in
private theorem Stab.add_union_x {f : Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {E F : Set (OpSubgroupStructure B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∪ F) :=
  ⟨hE.1.union hF.1, by
    rw [X.C.cell_additive _ _ hE.1 hF.1, (Sub.gc_map_comap_algEndo f).l_sup]; exact sup_le_sup hE.2 hF.2⟩

private theorem stab_closed_under_finite_intersection {f : Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {E : B → Set (OpSubgroupStructure B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.cell_univ_eq_top]⟩
  | insert b s _ ih => rw [Finset.set_biInter_insert]; exact (hE b).convex_inter ih

private theorem stab_closed_under_finite_union {f : Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {E : B → Set (OpSubgroupStructure B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.cell_empty_is_bot, (Sub.gc_map_comap_algEndo f).l_bot]⟩
  | insert b s _ ih => rw [Finset.set_biUnion_insert]; exact (hE b).add_union_x ih

private theorem commute_implies_stabilizes {f : Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {E : Set (OpSubgroupStructure B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E :=
  ⟨hE, by
    rw [← X.measure_axioms_and_cell_properties.2.2.2.1 E hE, ← Sub.sub_map_by_endomorphism_mul, h.eq]; exact submodule_rank_support.top_seminorm_mul_le_fst _ _⟩

private theorem commuting_map_in_sigma_algebra_cell_measure_stabilizer_3 (P : valid_params_probabilistic_independence_bounds) {f : Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (boolean_component_weight : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (abs_ev ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).sub_map_by_endomorphism f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ dual_pair_subalgebra (X.kernel_sub P) (X.M P) := by
  have v : ∀ β (a : ℝ), X.Stab f {ω | a ≤ abs_ev ω β} := fun β a =>
    X.commute_implies_stabilizes (by unfold abs_ev; measurability)
      (boolean_component_weight {x | a ≤ x β} (measurableSet_le measurable_const (measurable_pi_apply β)))
  have x : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (by fun_prop), hx β a⟩
  have hM : X.Stab f P.matrix_is_real := by
    convert X.stab_closed_under_finite_intersection (fun β => (v β P.A).convex_inter (x β 0)) Finset.univ using 1
    ext; simp [valid_params_probabilistic_independence_bounds.matrix_is_real]
  have hK : X.Stab f (P.matrix_is_real \ P.PerfectoidData) := by
    convert hM.convex_inter (X.stab_closed_under_finite_union (fun β => (v β (P.A + P.Δ)).add_union_x (x β P.R)) Finset.univ)
      using 1
    ext ω; simp only [valid_params_probabilistic_independence_bounds.matrix_is_real, valid_params_probabilistic_independence_bounds.PerfectoidData, valid_params_probabilistic_independence_bounds.band_set, Set.mem_diff, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_setOf_eq, Set.mem_union, Finset.mem_univ, exists_const]; grind
  exact show _ ∧ _ from ⟨hM.2, hK.2⟩

private theorem e_image_in_sigma_algebra (P : valid_params_probabilistic_independence_bounds) {E : Set (OpSubgroupStructure B)} (hE : MeasurableSet E) :
    X.e E ∈ dual_pair_subalgebra (X.kernel_sub P) (X.M P) :=
  show _ ∧ _ from ⟨(X.measure_axioms_and_cell_properties.2.2.2.2 _).1 (X.C.cell_is_positive (first_coordinate_set_measurable P)) E hE,
    (X.measure_axioms_and_cell_properties.2.2.2.2 _).1 (X.C.cell_is_positive ((first_coordinate_set_measurable P).diff (second_coordinate_set_measurable P))) E hE⟩

private theorem cell_measure_monotone_cell_measure_stabilizer_3 (P : valid_params_probabilistic_independence_bounds) {E F : Set (OpSubgroupStructure B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.PerfectoidData ⊆ F) : X.transpose_2 P (X.C.cell E) ≤ X.transpose_2 P (X.C.cell F) := by
  refine (algebra_extension_graded.image_le_iff_join _).2 ?_
  rw [main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.kernel_sub, ← X.C.cell_inter_inf _ _ hE (first_coordinate_set_measurable P), ← X.C.cell_inter_inf _ _ hF (first_coordinate_set_measurable P),
    ← X.C.cell_additive _ _ (hF.inter (first_coordinate_set_measurable P)) ((first_coordinate_set_measurable P).diff (second_coordinate_set_measurable P))]
  refine X.step_filter_upper_bound (hE.inter (first_coordinate_set_measurable P)) ((hF.inter (first_coordinate_set_measurable P)).union ((first_coordinate_set_measurable P).diff (second_coordinate_set_measurable P)))
    fun ω ⟨e, m⟩ => ?_
  by_cases g : ω ∈ P.PerfectoidData
  exacts [.inl ⟨h ⟨e, g⟩, m⟩, .inr ⟨m, g⟩]

private def etale_and_subring (P : valid_params_probabilistic_independence_bounds) (E : Set (OpSubgroupStructure B)) : (X.sq_matrix P).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra :=
  algebra_extension_graded.multiplicative_action_instance (X.cell_le_measure_bound P) (X.e E)

private theorem sub_top_of_conditional_measure (P : valid_params_probabilistic_independence_bounds) {E : Set (OpSubgroupStructure B)} (hE : MeasurableSet E) :
    Sub.sub_map_by_endomorphism (X.etale_and_subring P E) ⊤ = X.transpose_2 P (X.C.cell E) := by
  rw [etale_and_subring, ← algebra_extension_graded.image_top_is_top (X.cell_le_measure_bound P), algebra_extension_graded.graded_map_compatible_with_truncation (X.e_image_in_sigma_algebra P hE) le_rfl,
    show (X.M P).sub_map_by_endomorphism (X.e E) = _ from X.cell_intersection_identity hE (first_coordinate_set_measurable P)]
  exact le_antisymm (X.cell_measure_monotone_cell_measure_stabilizer_3 P (hE.inter (first_coordinate_set_measurable P)) hE fun _ h => h.1.1)
    (X.cell_measure_monotone_cell_measure_stabilizer_3 P hE (hE.inter (first_coordinate_set_measurable P)) fun _ h => ⟨h.1, fun β => ⟨(h.2.1 β).1, (h.2.2 β).1⟩⟩)

private theorem conditional_measure_empty (P : valid_params_probabilistic_independence_bounds) {E : Set (OpSubgroupStructure B)} (hE : MeasurableSet E)
    (h : E ∩ P.PerfectoidData ⊆ ∅) : X.etale_and_subring P E = 0 :=
  submodule_rank_support.annihilator_top_eq_bot_iff.1 <| by
    rw [X.sub_top_of_conditional_measure P hE]
    exact le_bot_iff.1 ((X.cell_measure_monotone_cell_measure_stabilizer_3 P hE .empty h).trans_eq
      (by rw [X.C.cell_empty_is_bot]; exact interval_map_preserves_bot _ _))

private theorem conditional_measure_multiplicative (P : valid_params_probabilistic_independence_bounds) {E F : Set (OpSubgroupStructure B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) : X.etale_and_subring P (E ∩ F) = X.etale_and_subring P E * X.etale_and_subring P F := by
  rw [etale_and_subring, etale_and_subring, etale_and_subring, X.measure_axioms_and_cell_properties.2.1 E F hE hF, algebra_extension_graded.action_composition_group_action_height_bounds_2 (X.e_image_in_sigma_algebra P hE) (X.e_image_in_sigma_algebra P hF)]

private theorem conditional_measure_additive (P : valid_params_probabilistic_independence_bounds) {E F : Set (OpSubgroupStructure B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : Disjoint E F) : X.etale_and_subring P (E ∪ F) = X.etale_and_subring P E + X.etale_and_subring P F := by
  rw [etale_and_subring, etale_and_subring, etale_and_subring, X.measure_axioms_and_cell_properties.2.2.1 E F hE hF h, algebra_extension_graded.matrix_vec_mul_add (X.e_image_in_sigma_algebra P hE) (X.e_image_in_sigma_algebra P hF)]

private theorem conditional_measure_ae_congruence (P : valid_params_probabilistic_independence_bounds) {E F : Set (OpSubgroupStructure B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.PerfectoidData = F ∩ P.PerfectoidData) : X.etale_and_subring P E = X.etale_and_subring P F := by
  have k : ∀ G, MeasurableSet G → X.etale_and_subring P G = X.etale_and_subring P (G ∩ P.PerfectoidData) := fun G hG => by
    rw [← add_zero (X.etale_and_subring P (G ∩ P.PerfectoidData)), ← X.conditional_measure_empty P (hG.diff (second_coordinate_set_measurable P)) fun _ h => h.1.2 h.2,
      ← X.conditional_measure_additive P (hG.inter (second_coordinate_set_measurable P)) (hG.diff (second_coordinate_set_measurable P))
        (Set.disjoint_left.2 fun _ a b => b.2 a.2), Set.inter_union_diff]
  rw [k E hE, k F hF, h]

variable (p) in
private def box_sum_over_finite_set (P : valid_params_probabilistic_independence_bounds) (D : ℕ) (H : Set (B → ℕ)) : Set (OpSubgroupStructure B) :=
  {ω | ∃ h ∈ H, ∀ β, exp_lower_bound_H (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem floor_scaled_measurable (D : ℕ) : Measurable fun (ω : OpSubgroupStructure B) (β : B) => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
  measurable_pi_iff.2 fun _ => Measurable.floor (by fun_prop)

omit [DecidableEq B] [Fact p.Prime] in
private theorem digit_level_set_measurable_cell_measure_stabilizer_3 (D : ℕ) (k : B → ℤ) : MeasurableSet (compatible_structure_canonical_family (p := p) D k) :=
  floor_scaled_measurable (p := p) D (MeasurableSet.of_discrete (s := {k' : B → ℤ | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem digit_set_preimage_measurable (P : valid_params_probabilistic_independence_bounds) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet (box_sum_over_finite_set p P D H) :=
  floor_scaled_measurable (p := p) D (MeasurableSet.of_discrete
    (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - k β = h β}))

variable (p) in
private def tag_of (P : valid_params_probabilistic_independence_bounds) (D : ℕ) (h : B → ℕ) : B → ℤ :=
  fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem singleton_digit_set_equals_level_set (P : valid_params_probabilistic_independence_bounds) (D : ℕ) (h : B → ℕ) :
    box_sum_over_finite_set p P D {h} = compatible_structure_canonical_family (p := p) D (tag_of p P D h) := by
  ext; simp only [box_sum_over_finite_set, compatible_structure_canonical_family, tag_of, exp_lower_bound_H, Set.mem_singleton_iff, exists_eq_left, Set.mem_setOf_eq]
  exact forall_congr' fun _ => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem disjoint_digit_sets_preserved (P : valid_params_probabilistic_independence_bounds) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (box_sum_over_finite_set p P D H) (box_sum_over_finite_set p P D H') :=
  Set.disjoint_left.2 fun _ ⟨a, ha, idempotent_commutes_with_a⟩ ⟨b, hb, prime_bound⟩ => Set.disjoint_left.1 h ha
    ((funext fun β => Nat.cast_injective ((idempotent_commutes_with_a β).symm.trans (prime_bound β)) : a = b) ▸ hb)

variable (p B) in
private def box (P : valid_params_probabilistic_independence_bounds) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem omega_in_box_image (P : valid_params_probabilistic_independence_bounds) (D : ℕ) {ω : OpSubgroupStructure B} (hω : ω ∈ P.PerfectoidData) :
    ω ∈ box_sum_over_finite_set p P D (box B p P D) := by
  have b : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have := hω.1 β; have := hω.2 β; unfold abs_ev at *
    exact ⟨Int.floor_mono (by gcongr; linarith), Int.floor_mono (by gcongr; linarith)⟩
  refine ⟨fun β => (exp_lower_bound_H (p := p) P D ω β).toNat,
    Fintype.mem_piFinset.2 fun β => Finset.mem_range.2 ?_, fun β => ?_⟩ <;>
    have := b β <;> (try dsimp only) <;> unfold exp_lower_bound_H <;> omega

omit [Fact p.Prime] in
private theorem truncation_box_intersection_partition (P : valid_params_probabilistic_independence_bounds) (D : ℕ) (H : Set (B → ℕ)) :
    box_sum_over_finite_set p P D (H ∩ box B p P D) ∩ P.PerfectoidData = box_sum_over_finite_set p P D H ∩ P.PerfectoidData := by
  ext ω
  refine ⟨fun ⟨⟨h, hh, e⟩, r⟩ => ⟨⟨h, hh.1, e⟩, r⟩, fun ⟨⟨h, hh, e⟩, r⟩ => ⟨?_, r⟩⟩
  obtain ⟨h', hb, e'⟩ := omega_in_box_image P D r
  exact ⟨h, ⟨hh, (funext fun β => Nat.cast_injective ((e β).symm.trans (e' β)) : h = h') ▸ hb⟩, e⟩

private theorem measure_additive_over_finset (P : valid_params_probabilistic_independence_bounds) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.etale_and_subring P (box_sum_over_finite_set p P D {h}) = X.etale_and_subring P (box_sum_over_finite_set p P D s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (X.conditional_measure_empty P (digit_set_preimage_measurable P D _) fun _ ⟨⟨_, h, _⟩, _⟩ => by simp at h).symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← X.conditional_measure_additive P (digit_set_preimage_measurable P D _)
      (digit_set_preimage_measurable P D _) (disjoint_digit_sets_preserved P D (Set.disjoint_singleton_left.2 ha))]
    congr 1; ext; simp [box_sum_over_finite_set, or_and_right, exists_or]

private theorem nonzero_measure_implies_in_box (P : valid_params_probabilistic_independence_bounds) (D : ℕ) (h : B → ℕ) (ne : X.etale_and_subring P (box_sum_over_finite_set p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hb
  refine ne (X.conditional_measure_empty P (digit_set_preimage_measurable P D _) ?_)
  rw [← truncation_box_intersection_partition, Set.singleton_inter_eq_empty.2 hb]
  exact fun _ ⟨⟨_, h, _⟩, _⟩ => h

private def finsupp_from_box (P : valid_params_probabilistic_independence_bounds) (D : ℕ) : (B → ℕ) →₀ (X.sq_matrix P).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra :=
  Finsupp.onFinset (box B p P D) (fun h => X.etale_and_subring P (box_sum_over_finite_set p P D {h})) (X.nonzero_measure_implies_in_box P D)

private theorem truncation_partition_sums_to_one (P : valid_params_probabilistic_independence_bounds) (D : ℕ) : (X.finsupp_from_box P D).sum (fun _ f => f) = 1 := by
  rw [finsupp_from_box, Finsupp.onFinset_sum _ fun _ => rfl, X.measure_additive_over_finset,
    X.conditional_measure_ae_congruence P (digit_set_preimage_measurable P D _) .univ (by
      ext ω; exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨omega_in_box_image P D h.2, h.2⟩⟩),
    etale_and_subring, X.measure_axioms_and_cell_properties.1, algebra_extension_graded.gl_rep_one]

private def diag_weight_shift (P : valid_params_probabilistic_independence_bounds) (D : ℕ) : orthogonal_idempotent_decomposition_spectral_decomposition_core (X.sq_matrix P) (B → ℕ) where
  π := X.finsupp_from_box P D
  idem h := (X.conditional_measure_multiplicative P (digit_set_preimage_measurable P D _) (digit_set_preimage_measurable P D _)).symm.trans
    (by rw [Set.inter_self]; rfl)
  multidim_character_sum h h' ne := (X.conditional_measure_multiplicative P (digit_set_preimage_measurable P D _) (digit_set_preimage_measurable P D _)).symm.trans (by
    rw [(disjoint_digit_sets_preserved P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.conditional_measure_empty P .empty Set.inter_subset_left)
  total := X.truncation_partition_sums_to_one P D

private theorem truncation_partition_pi_formula (P : valid_params_probabilistic_independence_bounds) (D : ℕ) (h : B → ℕ) :
    (X.diag_weight_shift P D).π h = algebra_extension_graded.multiplicative_action_instance (X.cell_le_measure_bound P) (X.e (compatible_structure_canonical_family (p := p) D (tag_of p P D h))) :=
  congrArg (algebra_extension_graded.multiplicative_action_instance (X.cell_le_measure_bound P) ∘ X.e) (singleton_digit_set_equals_level_set P D h)

private theorem truncation_partition_measure_formula (P : valid_params_probabilistic_independence_bounds) (D : ℕ) (H : Set (B → ℕ)) :
    (X.diag_weight_shift P D).sub_2 H = X.transpose_2 P (X.C.cell (box_sum_over_finite_set p P D H)) := by
  classical
  have e : (X.diag_weight_shift P D).probability_x H = ∑ h ∈ box B p P D, if h ∈ H then X.etale_and_subring P (box_sum_over_finite_set p P D {h}) else 0 :=
    Finsupp.onFinset_sum (X.nonzero_measure_implies_in_box P D) fun _ => ite_self _
  rw [orthogonal_idempotent_decomposition_spectral_decomposition_core.sub_2, e, ← Finset.sum_filter, X.measure_additive_over_finset,
    X.conditional_measure_ae_congruence P (digit_set_preimage_measurable P D _) (digit_set_preimage_measurable P D H) (by
      rw [← truncation_box_intersection_partition P D H]; congr 2; ext; simp [and_comm]),
    X.sub_top_of_conditional_measure P (digit_set_preimage_measurable P D H)]

private theorem coefficient_existence_from_function (P : valid_params_probabilistic_independence_bounds) {D : ℕ} {F : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p) → Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (hF : X.digit_factorization_property D F) (keep : ∀ ξ, F ξ ∈ dual_pair_subalgebra (X.kernel_sub P) (X.M P)) :
    ∃ co : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) →₀ (X.sq_matrix P).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
      (∀ ξ, algebra_extension_graded.multiplicative_action_instance (X.cell_le_measure_bound P) (F ξ) = predicate_from_base_condition co ξ) ∧
      ∀ I h h', (X.diag_weight_shift P D).π h' * co I * (X.diag_weight_shift P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β := by
  refine algebra_extension_graded.support_transfer_lemma (X.diag_weight_shift P D) _ _ fun h h' => ?_
  obtain ⟨co, hw, boolean_component_weight⟩ := hF (tag_of p P D h) (tag_of p P D h')
  have weight_div_mul_left := fun k => X.e_image_in_sigma_algebra P (digit_level_set_measurable_cell_measure_stabilizer_3 (p := p) D k)
  have m : ∀ I, co I ∈ dual_pair_subalgebra (X.kernel_sub P) (X.M P) := algebra_extension_graded.finsupp_eval_mem_submodule co
    (dual_pair_subalgebra _ _).toSubmodule fun ξ => by
      rw [← boolean_component_weight, Subalgebra.mem_toSubmodule]; exact mul_mem (mul_mem (weight_div_mul_left _) (keep ξ)) (weight_div_mul_left _)
  refine ⟨co.mapRange (algebra_extension_graded.multiplicative_action_instance (X.cell_le_measure_bound P)) algebra_extension_graded.graded_map_preserves_zero,
    fun I hI β => ?_, fun ξ => ?_⟩
  · have := hw I (Finsupp.support_mapRange hI) β; simp only [tag_of] at this
    zify; linear_combination (-1 : ℤ) * this
  · rw [X.truncation_partition_pi_formula, X.truncation_partition_pi_formula, ← algebra_extension_graded.action_composition_group_action_height_bounds_2 (weight_div_mul_left _) (keep ξ),
      ← algebra_extension_graded.action_composition_group_action_height_bounds_2 (mul_mem (weight_div_mul_left _) (keep ξ)) (weight_div_mul_left _), boolean_component_weight, algebra_extension_graded.mapRange_eval_commutes _ _ m]

private theorem cell_measure_shift_vanishing {D c : ℕ} {f : Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).sub_map_by_endomorphism f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) :
    X.e (compatible_structure_canonical_family (p := p) D k') * f * X.e (compatible_structure_canonical_family (p := p) D k) = 0 := by
  have lifting_with_ring_hom : ∀ a : ℝ, MeasurableSet {ω : OpSubgroupStructure B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (by fun_prop)
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  refine submodule_rank_support.annihilator_top_eq_bot_iff.1 (le_bot_iff.1 ?_)
  rw [Sub.sub_map_by_endomorphism_mul, Sub.sub_map_by_endomorphism_mul, X.measure_axioms_and_cell_properties.2.2.2.1 _ (digit_level_set_measurable_cell_measure_stabilizer_3 D k)]
  refine ((Sub.gc_map_comap_algEndo _).monotone_l (((Sub.gc_map_comap_algEndo f).monotone_l
    (X.step_filter_upper_bound (digit_level_set_measurable_cell_measure_stabilizer_3 D k) (lifting_with_ring_hom (k β / (p : ℝ) ^ D)) fun ω hω => ?_)).trans
      (hf _))).trans ?_
  · rw [Set.mem_setOf_eq, div_le_iff₀ q, ← hω β]; exact Int.floor_le _
  rw [X.cell_intersection_identity (digit_level_set_measurable_cell_measure_stabilizer_3 D k') (lifting_with_ring_hom _), ← X.C.cell_empty_is_bot]
  refine X.step_filter_upper_bound ((digit_level_set_measurable_cell_measure_stabilizer_3 D k').inter (lifting_with_ring_hom _)) .empty fun ω ⟨e, l⟩ => ?_
  rw [Set.mem_setOf_eq, ← sub_div, div_le_iff₀ q] at l
  have := Int.le_floor.2 (show ((k β - c : ℤ) : ℝ) ≤ (ω β).1 * (p : ℝ) ^ D by push_cast; exact l)
  rw [e β] at this; omega
end main_structure_unitary_approximation_setup

namespace transfer_cocycle_data
variable {X : main_structure_unitary_approximation_setup p Ω j κ} {D c : ℕ} (u : transfer_cocycle_data X D c) (P : valid_params_probabilistic_independence_bounds)
private theorem u_maps_to_tangent_line (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) :
    (u.U ξ).1 ∈ dual_pair_subalgebra (X.kernel_sub P) (X.M P) :=
  X.commuting_map_in_sigma_algebra_cell_measure_stabilizer_3 P (u.commute_u_x ξ) fun β a => (u.cell_map_alg_endo ξ β a).le

private theorem inverse_denom_in_local_ring (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) :
    (u.U ξ)⁻¹.1 ∈ dual_pair_subalgebra (X.kernel_sub P) (X.M P) :=
  X.commuting_map_in_sigma_algebra_cell_measure_stabilizer_3 P (fun F hF => (u.commute_u_x ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.cell_map_alg_endo ξ β a]
    rw [← Sub.sub_map_by_endomorphism_mul, Units.inv_mul, Sub.sub_map_by_endomorphism_one]

private def unit_element_construction (ξ : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) : (X.sq_matrix P).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ :=
  algebra_extension_graded.unit_map_x (u.U ξ) (u.u_maps_to_tangent_line P ξ) (u.inverse_denom_in_local_ring P ξ)

private theorem unit_product_vanishing (ξ ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (h h' : B → ℕ) (β : B)
    (hh : h β + (c + 1) < h' β) :
    (X.diag_weight_shift P D).π h' * ((u.unit_element_construction P ε)⁻¹ * (u.unit_element_construction P ξ)⁻¹ * u.unit_element_construction P (ξ + ε)).1 * (X.diag_weight_shift P D).π h = 0 := by
  have w : ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 ∈ dual_pair_subalgebra (X.kernel_sub P) (X.M P) := by
    simpa only [Units.val_mul] using mul_mem (mul_mem (u.inverse_denom_in_local_ring P ε) (u.inverse_denom_in_local_ring P ξ)) (u.u_maps_to_tangent_line P _)
  have : ((u.unit_element_construction P ε)⁻¹ * (u.unit_element_construction P ξ)⁻¹ * u.unit_element_construction P (ξ + ε)).1 =
      algebra_extension_graded.multiplicative_action_instance (X.cell_le_measure_bound P) ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 := by
    simp only [Units.val_mul]
    rw [algebra_extension_graded.action_composition_group_action_height_bounds_2 (mul_mem (u.inverse_denom_in_local_ring P ε) (u.inverse_denom_in_local_ring P ξ)) (u.u_maps_to_tangent_line P _),
      algebra_extension_graded.action_composition_group_action_height_bounds_2 (u.inverse_denom_in_local_ring P ε) (u.inverse_denom_in_local_ring P ξ)]; rfl
  rw [X.truncation_partition_pi_formula, X.truncation_partition_pi_formula, this, ← algebra_extension_graded.action_composition_group_action_height_bounds_2 (X.e_image_in_sigma_algebra P (main_structure_unitary_approximation_setup.digit_level_set_measurable_cell_measure_stabilizer_3 D _)) w,
    ← algebra_extension_graded.action_composition_group_action_height_bounds_2 (mul_mem (X.e_image_in_sigma_algebra P (main_structure_unitary_approximation_setup.digit_level_set_measurable_cell_measure_stabilizer_3 D _)) w)
      (X.e_image_in_sigma_algebra P (main_structure_unitary_approximation_setup.digit_level_set_measurable_cell_measure_stabilizer_3 D _)),
    X.cell_measure_shift_vanishing (u.cocycle_property ξ ε β) (by simp only [main_structure_unitary_approximation_setup.tag_of]; omega), algebra_extension_graded.graded_map_preserves_zero]
end transfer_cocycle_data

theorem exists_b_join {X : main_structure_unitary_approximation_setup p Ω j κ} {D c : ℕ} (u : transfer_cocycle_data X D c) (P : valid_params_probabilistic_independence_bounds) :
    ∃ w : algebraic_cocycle_data (X.sq_matrix P) j (c + 1),
      (∀ H : Set (B → ℕ),
        w.G.sub_2 H = X.transpose_2 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.exp_lower_bound_H (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.transpose_2 P S).sub_map_by_endomorphism (w.U ξ).1 = X.transpose_2 P (S.sub_map_by_endomorphism (u.U ξ).1) := by
  obtain ⟨co, co_intertwining, hh⟩ := X.coefficient_existence_from_function P u.poly (u.u_maps_to_tangent_line P)
  obtain ⟨weighted_homog_coeff_homogeneous, h_validity, hh'⟩ := X.coefficient_existence_from_function P u.digit_factorization (u.inverse_denom_in_local_ring P)
  exact ⟨⟨X.diag_weight_shift P D, u.unit_element_construction P, Units.ext ((congrArg (fun v : Ω.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ =>
      algebra_extension_graded.multiplicative_action_instance (X.cell_le_measure_bound P) v.1) u.zero).trans algebra_extension_graded.gl_rep_one), co, weighted_homog_coeff_homogeneous, co_intertwining, h_validity,
    fun I h h' ne => ne.elim (hh I h h') (hh' I h h'), u.unit_product_vanishing P⟩,
    X.truncation_partition_measure_formula P D, fun ξ S hS => algebra_extension_graded.graded_map_compatible_with_truncation (u.u_maps_to_tangent_line P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem digit_approximation_error (P : valid_params_probabilistic_independence_bounds) (D : ℕ) {ω : OpSubgroupStructure B} {β : B} {h : ℕ}
    (e : main_structure_unitary_approximation_setup.exp_lower_bound_H (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) e; push_cast [main_structure_unitary_approximation_setup.exp_lower_bound_H] at this
  have := Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.floor_le ((ω β).1 * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)
  rw [abs_lt, valid_params_probabilistic_independence_bounds.y, sub_mul]; constructor <;> linarith

omit [Fintype B] [DecidableEq B] in
private theorem derivation_levi_rule (D : ℕ) (d : B → ℕ) (β : B) :
    height_data_distance p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold height_data_distance; rw [pow_add]; field_simp

omit [Fintype B] [DecidableEq B] in
private theorem lifted_value_lower_bound (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) : (h : ℝ) ≤ height_data_distance p j D d β * (p : ℝ) ^ D + c :=
  le_of_mul_le_mul_right (by rw [add_mul, derivation_levi_rule]; exact_mod_cast l)
    (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)

omit [Fintype B] [DecidableEq B] in
private theorem lifted_value_approximation (P : valid_params_probabilistic_independence_bounds) {D s : ℕ} (hs : s ≤ p ^ D) {ω : OpSubgroupStructure B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : main_structure_unitary_approximation_setup.exp_lower_bound_H (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - height_data_distance p j D d β| ≤ 2 := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  have q_bracket_bound : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ p1
  have delta_x_expansion_sum : (1 : ℝ) ≤ (p : ℝ) ^ j β := one_le_pow₀ p1
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have choice_q_H_pi_bound : (d β : ℝ) ≤ h * (p : ℝ) ^ j β + s := by exact_mod_cast l.2
  have a := abs_lt.1 (digit_approximation_error P D e)
  have bound_iterated : (h : ℝ) ≤ height_data_distance p j D d β * (p : ℝ) ^ D := by
    simpa using lifted_value_lower_bound (c := 0) D (by simpa using l.1)
  have k_leq_R_bound : height_data_distance p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := le_of_mul_le_mul_right
    (by rw [derivation_levi_rule, add_mul]; nlinarith) (by linarith)
  rw [abs_le]; constructor <;> nlinarith

namespace lifting_data_unitary_approximation_setup
variable {M : finite_strict_complete_distance.{0} (peirce_condition p)} {c s : ℕ} {w : algebraic_cocycle_data M j c} {η : ℝ} (g : lifting_data_unitary_approximation_setup w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S T h => by
  rw [← inf_eq_left.2 h, g.lift_inf]; exact inf_le_right

omit [Fintype B] in
private theorem lift_bot_x : g.lift ⊥ = ⊥ :=
  valued_complete_lattice.nonpositive_implies_bot ((g.log_bound_by_cubic ⊥).trans (by rw [rank_bot_zero, mul_zero]))
end lifting_data_unitary_approximation_setup

private theorem main_structure_unitary_approximation_setup.pushforward_top_is_top (X : main_structure_unitary_approximation_setup p Ω j κ) (P : valid_params_probabilistic_independence_bounds) : X.transpose_2 P ⊤ = ⊤ :=
  top_unique ((algebra_extension_graded.image_top_is_top _).symm.trans_le ((interval_submodule_map _ Unit).mono le_top))

private theorem main_structure_unitary_approximation_setup.pushforward_measure_at_most_one (X : main_structure_unitary_approximation_setup p Ω j κ) (P : valid_params_probabilistic_independence_bounds) (S : Ω.Sub Unit) : theta_log_map (X.transpose_2 P S) ≤ 1 := by
  have t : theta_log_map (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cell_univ_eq_top, ← val_unfold, X.C.cell_measure_eq _ .univ, X.law, shifted_finsupp_construction]; simp
  refine (algebra_extension_graded.unit_sub_map_rank_formula _ S).trans_le ?_
  linarith [val_strictMono_x.monotone (le_top : S ⊓ X.M P ≤ ⊤),
    val_strictMono_x.monotone (bot_le : ⊥ ≤ S ⊓ X.kernel_sub P), rank_bot_zero (M := Ω) (ι := Unit)]

private theorem sum_eval_eq_sum_on_finset (T : Finset B) (ω : OpSubgroupStructure B) : linear_combination_of_evaluations (Z_F_family T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [linear_combination_of_evaluations, Z_F_family, apply_ite, ite_mul, Finset.sum_ite_mem]

section Mod
variable {X : main_structure_unitary_approximation_setup p Ω j κ} {P : valid_params_probabilistic_independence_bounds} {D c s : ℕ} {η : ℝ} {w : algebraic_cocycle_data (X.sq_matrix P) j (c + 1)}
  (g : lifting_data_unitary_approximation_setup w s η) (hw : ∀ H : Set (B → ℕ),
    w.G.sub_2 H = X.transpose_2 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.exp_lower_bound_H (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_set_approximation_ball (d : B → ℕ) :
    MeasurableSet (P.PerfectoidData ∩ {ω : OpSubgroupStructure B | ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2}) :=
  (main_structure_unitary_approximation_setup.second_coordinate_set_measurable P).inter (by unfold valid_params_probabilistic_independence_bounds.y; measurability)

include hw
private theorem measure_bound_via_subset {H : Set (B → ℕ)} {F : Set (OpSubgroupStructure B)} (hF : MeasurableSet F)
    (h : main_structure_unitary_approximation_setup.box_sum_over_finite_set p P D H ∩ P.PerfectoidData ⊆ F) : w.G.sub_2 H ≤ X.transpose_2 P (X.C.cell F) :=
  (hw H).trans_le (X.cell_measure_monotone_cell_measure_stabilizer_3 P (main_structure_unitary_approximation_setup.digit_set_preimage_measurable P D H) hF h)

private theorem lower_bound_single_approximation (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.sub_2 {d} ≤
      g.lift (X.transpose_2 P (X.C.cell (P.PerfectoidData ∩ {ω | ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2}))) :=
  (g.lift_lower_bound_lift_bound_transfer d).trans (g.mono (measure_bound_via_subset hw (measurable_set_approximation_ball d)
    fun _ ⟨⟨_, l, e⟩, r⟩ => ⟨r, fun β => lifted_value_approximation P hs (e β) (l β)⟩))

private theorem upper_bound_measurable_set (hs : s ≤ p ^ D) (E : Set (OpSubgroupStructure B)) (hE : MeasurableSet E) :
    g.lift (X.transpose_2 P (X.C.cell E)) ≤
      g.a.G.sub_2 {d | ∃ ω ∈ E ∩ P.PerfectoidData, ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2} := by
  refine (g.mono ?_).trans
    ((g.lift_upper_bound_lift_bound_transfer {h | ∃ ω ∈ E ∩ P.PerfectoidData, ∀ β, main_structure_unitary_approximation_setup.exp_lower_bound_H (p := p) P D ω β = h β}).trans
      (g.a.G.indicator_submodule_mono fun d ⟨h, ⟨ω, m, e⟩, l⟩ _ =>
        ⟨ω, m, fun β => lifted_value_approximation P hs (e β) (l β)⟩))
  rw [hw]
  refine X.cell_measure_monotone_cell_measure_stabilizer_3 P hE (main_structure_unitary_approximation_setup.digit_set_preimage_measurable P D _) fun ω m => ?_
  obtain ⟨h, -, e⟩ := main_structure_unitary_approximation_setup.omega_in_box_image P D m.2
  exact ⟨h, ⟨ω, m, e⟩, e⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    height_data_distance p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra hlt
  have : P.PerfectoidData ∩ {ω : OpSubgroupStructure B | ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2} = ∅ :=
    Set.subset_empty_iff.1 fun ω ⟨r, n⟩ => hlt <| by
      obtain ⟨⟨a1, a2⟩, bound_iterated, k_leq_R_bound⟩ := And.intro (r.1 β) (r.2 β)
      obtain ⟨c1, c2⟩ := abs_le.1 (n β)
      unfold valid_params_probabilistic_independence_bounds.y abs_ev at *; linarith
  refine hd (submodule_rank_support.annihilator_top_eq_bot_iff.1 (le_bot_iff.1 ?_))
  rw [← g.a.G.singleton_indicator_eq_pi, ← orthogonal_idempotent_decomposition_spectral_decomposition_core.sub_2]
  refine (lower_bound_single_approximation g hw hs d).trans_eq ?_
  rw [this, X.C.cell_empty_is_bot, show X.transpose_2 P ⊥ = ⊥ from interval_map_preserves_bot _ _, g.lift_bot_x]

private theorem move (u : transfer_cocycle_data X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.transpose_2 P S).sub_map_by_endomorphism (w.U ξ).1 = X.transpose_2 P (S.sub_map_by_endomorphism (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - height_data_distance p j D d β)) :
    (g.a.G.sub_2 {d}).sub_map_by_endomorphism (predicate_from_base_condition g.a.T (graded_ideal_witt_constructions.int_to_witt_vector p (peirce_condition p) z)) ≤
      g.lift (X.transpose_2 P (X.Y z (Z_F_family T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [X.fix _ _ _ _ fun β => by simp [Z_F_family], X.transition_matrix_zero_u,
      Set.eq_univ_of_forall (s := {ω : OpSubgroupStructure B | a ≤ linear_combination_of_evaluations (Z_F_family ∅) 0 ω}) fun ω => by
        simpa [linear_combination_of_evaluations, Z_F_family] using ha, X.C.cell_univ_eq_top, X.pushforward_top_is_top,
      g.lift_top]
    exact le_top
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have left_mul_end : MeasurableSet {ω : OpSubgroupStructure B | a + c / (p : ℝ) ^ D ≤ linear_combination_of_evaluations (Z_F_family T) 0 ω} :=
    measurableSet_le measurable_const (by unfold linear_combination_of_evaluations; fun_prop)
  have incl : main_structure_unitary_approximation_setup.box_sum_over_finite_set p P D {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ∩ P.PerfectoidData ⊆
      P.matrix_is_real ∩ {ω | a + c / (p : ℝ) ^ D ≤ linear_combination_of_evaluations (Z_F_family T) 0 ω} := fun ω ⟨⟨h, l, e⟩, r⟩ => by
    refine ⟨fun β => ⟨(r.1 β).1, (r.2 β).1⟩, ?_⟩
    have hb : ∀ β, P.A + P.Δ - 3 - height_data_distance p j D d β + 2 ≤ (ω β).1 := fun β => by
      have h1 := (abs_lt.1 (digit_approximation_error P D (e β))).2
      have h2 := lifted_value_lower_bound D (l β)
      unfold valid_params_probabilistic_independence_bounds.y at h1; push_cast at h2; nlinarith
    have s := Finset.sum_le_sum fun β (_ : β ∈ T) => hb β
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at s
    have : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
    have : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one q).2 (by linarith)
    rw [Set.mem_setOf_eq, sum_eval_eq_sum_on_finset]; linarith
  refine (g.move _ d).trans (g.mono (((Sub.gc_map_comap_algEndo _).monotone_l
    (measure_bound_via_subset hw ((main_structure_unitary_approximation_setup.first_coordinate_set_measurable P).inter left_mul_end) incl)).trans ?_))
  rw [hU _ _ (X.step_filter_upper_bound ((main_structure_unitary_approximation_setup.first_coordinate_set_measurable P).inter left_mul_end) (main_structure_unitary_approximation_setup.first_coordinate_set_measurable P) Set.inter_subset_left)]
  refine (interval_submodule_map _ Unit).mono (((Sub.gc_map_comap_algEndo _).monotone_l ?_).trans
    ((u.pt z T _).trans_eq (by rw [add_sub_cancel_right])))
  rw [X.transition_matrix_zero_u]; exact X.step_filter_upper_bound ((main_structure_unitary_approximation_setup.first_coordinate_set_measurable P).inter left_mul_end) left_mul_end Set.inter_subset_right
end Mod

theorem eventually_nonempty_extension_unitary_approximation_setup_3 (X : main_structure_unitary_approximation_setup p Ω j κ) {P : valid_params_probabilistic_independence_bounds} (hP : P.base_change_data j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (transfer_cocycle_data X D c) → Nonempty (cell_lifting_data X P D) := by
  have delta_ne_zero : 0 < P.Δ := pos_of_mul_pos_right (by linarith [hP.tower_one_lower_bound]) hP.ε_pos.le
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) :=
    mul_pos (pow_pos hP.ε_pos 2) (mul_pos hP.r_pos (pow_pos delta_ne_zero _))
  obtain ⟨s, hs⟩ := existence_of_bound_witness (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop (max s (c + 2))] with D hD ⟨u⟩
  have hq : D < p ^ D := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hs' : s ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := exists_b_join u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift := fun S => g.lift (X.transpose_2 P S)
    mono := g.mono.comp (interval_submodule_map _ Unit).mono
    lift_inf := fun S S' h => by
      rw [show X.transpose_2 P (S ⊓ S') = X.transpose_2 P S ⊓ X.transpose_2 P S' from
        map_preserves_meet_matroid_filtration_valuation (X.cell_le_measure_bound P) (by rw [Sub.sub_pow_unit_eq_id]; exact h), g.lift_inf]
    lift_meet_join_eq := fun S => congrArg g.lift (algebra_extension_graded.map_meet_join_eq _ S)
    lift_top := by simp only [X.pushforward_top_is_top, g.lift_top]
    lift_bound_2 := fun S => (algebra_extension_graded.unit_sub_map_rank_formula _ S).symm.trans_le (g.lift_bound_2 _)
    log_bound_by_cubic := fun S => (g.log_bound_by_cubic _).trans (by
      rw [← algebra_extension_graded.unit_sub_map_rank_formula (X.cell_le_measure_bound P) S]; nlinarith [X.pushforward_measure_at_most_one P S])
    top := top g hw hs'
    lower_bound_single_approximation := lower_bound_single_approximation g hw hs'
    upper_bound_measurable_set := upper_bound_measurable_set g hw hs'
    move := move g hw u (by omega) hU }⟩

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
