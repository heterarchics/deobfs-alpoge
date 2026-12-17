module

public import Proofs.polarization_cardinality
public import Proofs.measurable_band_sets
import Proofs.algebra_extension_graded
import Proofs.idempotent_support_lattice
import Proofs.indicator_matrix_submodule

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ}

namespace main_structure_unitary_approximation_setup
variable (X : main_structure_unitary_approximation_setup p Ω j κ)
theorem measure_axioms : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.map_algEndo (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.is_orthogonal_at_level S ↔ ∀ E, MeasurableSet E → Sub.map_algEndo (X.e E) S ≤ S := (measure_extension_existence X.C).choose_spec
theorem le_M (P : sieve_parameter_conditions) : X.kernel_sub P ≤ X.M P :=
  X.C.cell_monotone_ae (P.measurableSet_P_band_measure_sets_2.diff P.measurableSet_P_band_measure_sets_5) P.measurableSet_P_band_measure_sets_2 Set.sdiff_subset.eventuallyLE
abbrev omega_construction (P : sieve_parameter_conditions) : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p) := Ω.quotient_module_matroid_filtration_valuation (X.kernel_sub P) (X.M P) (X.le_M P)
abbrev alg_ev_map (P : sieve_parameter_conditions) (S : Ω.Sub Unit) : (X.omega_construction P).Sub Unit := quotient_subspace_map (X.le_M P) Unit S
def floor_difference (P : sieve_parameter_conditions) (D : ℕ) (ω : Schanuel_constants B) (β : B) : ℤ := ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem cell_monotone {E F : Set (Schanuel_constants B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cell_monotone_ae hE hF h.eventuallyLE

private theorem cell_galois_apply {E F : Set (Schanuel_constants B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).map_algEndo (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.measure_axioms.2.2.2.1 F hF, ← Sub.map_algEndo_mul, ← X.measure_axioms.2.1 E F hE hF, X.measure_axioms.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (E : Set (Schanuel_constants B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).map_algEndo f ≤ X.C.cell E

variable {X} in
private theorem Stab.stab_inter {f : Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {E F : Set (Schanuel_constants B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.cell_inter_inf E F hE.1 hF.1]
  exact le_inf ((submodule_rank_support.sub_map_le_of_le f inf_le_left).trans hE.2) ((submodule_rank_support.sub_map_le_of_le f inf_le_right).trans hF.2)

variable {X} in
private theorem Stab.stab_union {f : Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {E F : Set (Schanuel_constants B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.cell_additive E F hE.1 hF.1]
  exact (Sub.gc_map_comap_algEndo f).l_sup.trans_le (sup_le_sup hE.2 hF.2)

private theorem stab_finset_inter {f : Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {E : B → Set (Schanuel_constants B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.cell_univ_eq_top.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).stab_inter ih

private theorem stab_finset_union {f : Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {E : B → Set (Schanuel_constants B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.cell_empty_eq_bot]; exact (Sub.gc_map_comap_algEndo f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).stab_union ih

private theorem stab_of_commute_cell_measure_stabilizer {f : Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {E : Set (Schanuel_constants B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.measure_axioms.2.2.2.1 E hE, ← Sub.map_algEndo_mul, h.eq]
  exact submodule_rank_support.support_product_le_left _ _

omit [Fintype B] [DecidableEq B] in
private theorem measurable_fst_comp (β : B) : Measurable fun ω : Schanuel_constants B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
private theorem measurable_snd_comp (β : B) : Measurable fun ω : Schanuel_constants B => (ω β).2 := (measurable_pi_apply β).snd

private theorem commuting_map_in_sigma_algebra_cell_measure_stabilizer_2 (P : sieve_parameter_conditions) {f : Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (boolean_component_weight : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (psi_beta ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).map_algEndo f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ stabilizer_subalgebra_unitary_approximation_setup (X.kernel_sub P) (X.M P) := by
  have product_cardinality_term : ∀ β (a : ℝ), X.Stab f {ω | a ≤ psi_beta ω β} := fun β a =>
    have hF : MeasurableSet {v : B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.stab_of_commute_cell_measure_stabilizer (measurable_unitary_approximation_setup hF) (boolean_component_weight _ hF)
  have sum_x_coords : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (measurable_snd_comp β), hx β a⟩
  have hM : X.Stab f P.lower_bound_set := by
    convert X.stab_finset_inter (fun β => (product_cardinality_term β P.A).stab_inter (sum_x_coords β 0)) Finset.univ using 1
    ext ω
    simp [sieve_parameter_conditions.lower_bound_set]
  have hK : X.Stab f (P.lower_bound_set \ P.band_bounded_set) := by
    convert hM.stab_inter (X.stab_finset_union (fun β => (product_cardinality_term β (P.A + P.Δ)).stab_union (sum_x_coords β P.R)) Finset.univ) using 1
    ext ω
    simp only [sieve_parameter_conditions.lower_bound_set, sieve_parameter_conditions.band_bounded_set, sieve_parameter_conditions.band_set, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩

private theorem cylinder_set_in_sigma_algebra (P : sieve_parameter_conditions) {E : Set (Schanuel_constants B)} (hE : MeasurableSet E) : X.e E ∈ stabilizer_subalgebra_unitary_approximation_setup (X.kernel_sub P) (X.M P) :=
  ⟨(X.measure_axioms.2.2.2.2 _).1 (X.C.cell_is_decomposable P.measurableSet_P_band_measure_sets_2) E hE,
    (X.measure_axioms.2.2.2.2 _).1 (X.C.cell_is_decomposable (P.measurableSet_P_band_measure_sets_2.diff P.measurableSet_P_band_measure_sets_5)) E hE⟩

private theorem cell_measure_monotone_cell_measure_stabilizer_2 (P : sieve_parameter_conditions) {E F : Set (Schanuel_constants B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.band_bounded_set ⊆ F) : X.alg_ev_map P (X.C.cell E) ≤ X.alg_ev_map P (X.C.cell F) := by
  have hM : MeasurableSet (P.lower_bound_set : Set (Schanuel_constants B)) := P.measurableSet_P_band_measure_sets_2
  have hK := hM.diff P.measurableSet_P_band_measure_sets_5
  rw [algebra_extension_graded.map_le_iff_le_sup, M, kernel_sub, ← X.C.cell_inter_inf _ _ hE hM, ← X.C.cell_inter_inf _ _ hF hM,
    ← X.C.cell_additive _ _ (hF.inter hM) hK]
  refine X.cell_monotone (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.band_bounded_set
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

private def cylinder_indicator (P : sieve_parameter_conditions) (E : Set (Schanuel_constants B)) : (X.omega_construction P).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := algebra_extension_graded.base_tag_true (X.le_M P) (X.e E)

private theorem sub_val_top_eq_cell_measure (P : sieve_parameter_conditions) {E : Set (Schanuel_constants B)} (hE : MeasurableSet E) :
    Sub.map_algEndo (X.cylinder_indicator P E) ⊤ = X.alg_ev_map P (X.C.cell E) := by
  have hM : MeasurableSet (P.lower_bound_set : Set (Schanuel_constants B)) := P.measurableSet_P_band_measure_sets_2
  have cut : (X.M P).map_algEndo (X.e E) = X.C.cell (E ∩ P.lower_bound_set) := X.cell_galois_apply hE hM
  rw [← algebra_extension_graded.map_a_is_top (X.le_M P), cylinder_indicator, algebra_extension_graded.map_comap_commute (X.cylinder_set_in_sigma_algebra P hE) le_rfl, cut]
  exact le_antisymm (X.cell_measure_monotone_cell_measure_stabilizer_2 P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.cell_measure_monotone_cell_measure_stabilizer_2 P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)

private theorem cylinder_indicator_null_is_zero (P : sieve_parameter_conditions) {E : Set (Schanuel_constants B)} (hE : MeasurableSet E) (h : E ∩ P.band_bounded_set ⊆ ∅) : X.cylinder_indicator P E = 0 := by
  rw [← submodule_rank_support.sub_map_top_iff_eq_zero, X.sub_val_top_eq_cell_measure P hE, ← le_bot_iff, ← map_preserves_bot_matroid_filtration_valuation (X.le_M P) Unit, ← X.C.cell_empty_eq_bot]
  exact X.cell_measure_monotone_cell_measure_stabilizer_2 P hE .empty h

private theorem cylinder_indicator_multiplicative (P : sieve_parameter_conditions) {E F : Set (Schanuel_constants B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    X.cylinder_indicator P (E ∩ F) = X.cylinder_indicator P E * X.cylinder_indicator P F := by
  rw [cylinder_indicator, X.measure_axioms.2.1 E F hE hF, algebra_extension_graded.mulVec_mul_assoc (X.cylinder_set_in_sigma_algebra P hE) (X.cylinder_set_in_sigma_algebra P hF), cylinder_indicator, cylinder_indicator]

private theorem cylinder_indicator_additive (P : sieve_parameter_conditions) {E F : Set (Schanuel_constants B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : X.cylinder_indicator P (E ∪ F) = X.cylinder_indicator P E + X.cylinder_indicator P F := by
  rw [cylinder_indicator, X.measure_axioms.2.2.1 E F hE hF h, algebra_extension_graded.mulVec_add_2 (X.cylinder_set_in_sigma_algebra P hE) (X.cylinder_set_in_sigma_algebra P hF), cylinder_indicator, cylinder_indicator]

private theorem cylinder_indicator_support_congruence (P : sieve_parameter_conditions) {E F : Set (Schanuel_constants B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.band_bounded_set = F ∩ P.band_bounded_set) : X.cylinder_indicator P E = X.cylinder_indicator P F := by
  have hR : MeasurableSet (P.band_bounded_set : Set (Schanuel_constants B)) := P.measurableSet_P_band_measure_sets_5
  have cut : ∀ E, MeasurableSet E → X.cylinder_indicator P E = X.cylinder_indicator P (E ∩ P.band_bounded_set) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.band_bounded_set]
    rw [X.cylinder_indicator_additive P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.cylinder_indicator_null_is_zero P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]

variable (p) in
private def ef (P : sieve_parameter_conditions) (D : ℕ) (H : Set (B → ℕ)) : Set (Schanuel_constants B) := {ω | ∃ h ∈ H, ∀ β, floor_difference (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem digit_level_set_measurable_cell_measure_stabilizer_2 (D : ℕ) (k : B → ℤ) : MeasurableSet (fin_prod_embedding (p := p) D k) := by
  have m : Measurable fun (ω : Schanuel_constants B) β => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
    Measurable.of_eval fun β => ((measurable_fst_comp β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem digit_constraint_set_measurable (P : sieve_parameter_conditions) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (ef p P D H) := by
  have m : Measurable (floor_difference (p := p) P D : Schanuel_constants B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_fst_comp β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p) in
private def tag_of (P : sieve_parameter_conditions) (D : ℕ) (h : B → ℕ) : B → ℤ := fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem singleton_constraint_eq_level_set (P : sieve_parameter_conditions) (D : ℕ) (h : B → ℕ) : ef p P D {h} = fin_prod_embedding (p := p) D (tag_of p P D h) := by
  ext ω
  simp only [ef, fin_prod_embedding, tag_of, floor_difference, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem digit_constraint_set_union (P : sieve_parameter_conditions) (D : ℕ) (H H' : Set (B → ℕ)) :
    ef p P D (H ∪ H') = ef p P D H ∪ ef p P D H' := by
  ext ω
  simp only [ef, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem digit_constraint_set_disjoint (P : sieve_parameter_conditions) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (ef p P D H) (ef p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, idempotent_commutes_with_a⟩ ⟨b, hb, matrix_dim⟩
  obtain rfl : a = b := funext fun β => Nat.cast_injective (R := ℤ) ((idempotent_commutes_with_a β).symm.trans (matrix_dim β))
  exact Set.disjoint_left.1 h ha hb

variable (p B) in
private def box (P : sieve_parameter_conditions) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem mem_box_of_support (P : sieve_parameter_conditions) (D : ℕ) {ω : Schanuel_constants B} (hω : ω ∈ P.band_bounded_set) : ω ∈ ef p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have lift_growth_bounds_height_bound_implication_chain : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have boolean_component_weight := hω.1 β
    have hx := hω.2 β
    simp only [psi_beta] at boolean_component_weight
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [boolean_component_weight.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [boolean_component_weight.2, hx.1]) hq)⟩
  refine ⟨fun β => (floor_difference (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := lift_growth_bounds_height_bound_implication_chain β
    rw [Finset.mem_range, floor_difference]
    omega
  · have := lift_growth_bounds_height_bound_implication_chain β
    simp only [floor_difference]
    omega

omit [Fact p.Prime] in
private theorem intersect_box_support_eq (P : sieve_parameter_conditions) (D : ℕ) (H : Set (B → ℕ)) :
    ef p P D (H ∩ box B p P D) ∩ P.band_bounded_set = ef p P D H ∩ P.band_bounded_set := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := mem_box_of_support (p := p) P D hω
  obtain rfl : h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩

private theorem sum_over_singletons (P : sieve_parameter_conditions) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.cylinder_indicator P (ef p P D {h}) = X.cylinder_indicator P (ef p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.cylinder_indicator_null_is_zero P (digit_constraint_set_measurable P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, digit_constraint_set_union, X.cylinder_indicator_additive P
      (digit_constraint_set_measurable P D _) (digit_constraint_set_measurable P D _) (digit_constraint_set_disjoint P D (Set.disjoint_singleton_left.2 hs))]

private theorem nonzero_weight_in_box (P : sieve_parameter_conditions) (D : ℕ) (h : B → ℕ) (ne : X.cylinder_indicator P (ef p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.cylinder_indicator_null_is_zero P (digit_constraint_set_measurable P D _) ?_)
  rw [← intersect_box_support_eq]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb

private def finsupp_from_box (P : sieve_parameter_conditions) (D : ℕ) : (B → ℕ) →₀ (X.omega_construction P).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra :=
  Finsupp.onFinset (box B p P D) (fun h => X.cylinder_indicator P (ef p P D {h})) (X.nonzero_weight_in_box P D)

private theorem finsupp_sum_eq_one (P : sieve_parameter_conditions) (D : ℕ) : (X.finsupp_from_box P D).sum (fun _ f => f) = 1 := by
  rw [finsupp_from_box, Finsupp.onFinset_sum _ fun _ => rfl, sum_over_singletons,
    X.cylinder_indicator_support_congruence P (digit_constraint_set_measurable P D _) .univ, cylinder_indicator, X.measure_axioms.1, algebra_extension_graded.mulVec_one_x]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => mem_box_of_support P D

private def partition_of_unity_cell_measure_stabilizer (P : sieve_parameter_conditions) (D : ℕ) : orthogonal_idempotent_decomposition_unitary_approximation_setup (X.omega_construction P) (B → ℕ) where
  π := X.finsupp_from_box P D
  idem h := (X.cylinder_indicator_multiplicative P (digit_constraint_set_measurable P D _) (digit_constraint_set_measurable P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  greedy_orthogonal_outside h h' ne := (X.cylinder_indicator_multiplicative P (digit_constraint_set_measurable P D _) (digit_constraint_set_measurable P D _)).symm.trans (by
    rw [(digit_constraint_set_disjoint P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.cylinder_indicator_null_is_zero P .empty Set.inter_subset_left)
  total := X.finsupp_sum_eq_one P D

private theorem pi_eval_formula (P : sieve_parameter_conditions) (D : ℕ) (h : B → ℕ) :
    (X.partition_of_unity_cell_measure_stabilizer P D).π h = algebra_extension_graded.base_tag_true (X.le_M P) (X.e (fin_prod_embedding (p := p) D (tag_of p P D h))) := by
  rw [← singleton_constraint_eq_level_set]
  rfl

private theorem cell_measure_formula (P : sieve_parameter_conditions) (D : ℕ) (H : Set (B → ℕ)) :
    (X.partition_of_unity_cell_measure_stabilizer P D).sub_2 H = X.alg_ev_map P (X.C.cell (ef p P D H)) := by
  classical
  have pr : (X.partition_of_unity_cell_measure_stabilizer P D).probability_x H = X.cylinder_indicator P (ef p P D H) := by
    change (X.finsupp_from_box P D).sum _ = _
    rw [finsupp_from_box, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, sum_over_singletons]
    refine X.cylinder_indicator_support_congruence P (digit_constraint_set_measurable P D _) (digit_constraint_set_measurable P D _) ?_
    rw [← intersect_box_support_eq P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [orthogonal_idempotent_decomposition_unitary_approximation_setup.sub_2, pr, X.sub_val_top_eq_cell_measure P (digit_constraint_set_measurable P D H)]

private theorem coefficient_existence (P : sieve_parameter_conditions) {D : ℕ} {F : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p) → Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hF : X.digit_factorization_property D F)
    (keep : ∀ ξ, F ξ ∈ stabilizer_subalgebra_unitary_approximation_setup (X.kernel_sub P) (X.M P)) :
    ∃ co : graded_ideal_witt_constructions.grid_index_type (shifted_j j) →₀ (X.omega_construction P).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, (∀ ξ, algebra_extension_graded.base_tag_true (X.le_M P) (F ξ) = triple_from_xy co ξ) ∧
      ∀ I h h', (X.partition_of_unity_cell_measure_stabilizer P D).π h' * co I * (X.partition_of_unity_cell_measure_stabilizer P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + graded_ideal_witt_constructions.level_weight p I β := by
  refine algebra_extension_graded.ghost_is_polynomial_aeval (X.partition_of_unity_cell_measure_stabilizer P D) _ (fun I h h' => ∀ β, h' β * p ^ j β = h β * p ^ j β + graded_ideal_witt_constructions.level_weight p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (tag_of p P D h) (tag_of p P D h')
  have m := X.cylinder_set_in_sigma_algebra P (digit_level_set_measurable_cell_measure_stabilizer_2 (p := p) D (tag_of p P D h))
  have m' := X.cylinder_set_in_sigma_algebra P (digit_level_set_measurable_cell_measure_stabilizer_2 (p := p) D (tag_of p P D h'))
  have mem : ∀ I, co I ∈ stabilizer_subalgebra_unitary_approximation_setup (X.kernel_sub P) (X.M P) :=
    algebra_extension_graded.taylor_coeff_in_submodule (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ algebra_extension_graded.mulVec_zero_2, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [tag_of] at this
    zify
    linear_combination -this
  · rw [algebra_extension_graded.taylor_commutes_with_map _ co mem, ← val, algebra_extension_graded.mulVec_mul_assoc (mul_mem m' (keep ξ)) m, algebra_extension_graded.mulVec_mul_assoc m' (keep ξ), pi_eval_formula, pi_eval_formula]

private theorem gap_vanishing {D c : ℕ} {f : Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).map_algEndo f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) : X.e (fin_prod_embedding (p := p) D k') * f * X.e (fin_prod_embedding (p := p) D k) = 0 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have m : ∀ a : ℝ, MeasurableSet {ω : Schanuel_constants B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (measurable_fst_comp β)
  have up : X.C.cell (fin_prod_embedding (p := p) D k) ≤ X.C.cell {ω | k β / (p : ℝ) ^ D ≤ (ω β).1} :=
    X.cell_monotone (digit_level_set_measurable_cell_measure_stabilizer_2 D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← submodule_rank_support.sub_map_top_iff_eq_zero, Sub.map_algEndo_mul, Sub.map_algEndo_mul, X.measure_axioms.2.2.2.1 _ (digit_level_set_measurable_cell_measure_stabilizer_2 D k),
    ← le_bot_iff]
  refine (submodule_rank_support.sub_map_le_of_le _ ((submodule_rank_support.sub_map_le_of_le f up).trans (hf _))).trans ?_
  rw [X.cell_galois_apply (digit_level_set_measurable_cell_measure_stabilizer_2 D k') (m _), ← X.C.cell_empty_eq_bot]
  refine X.cell_monotone ((digit_level_set_measurable_cell_measure_stabilizer_2 D k').inter (m _)) .empty fun ω hω => ?_
  have low : k β / (p : ℝ) ^ D - c / (p : ℝ) ^ D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have : k β - c ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end main_structure_unitary_approximation_setup

namespace transfer_cocycle_data
variable {X : main_structure_unitary_approximation_setup p Ω j κ} {D c : ℕ} (u : transfer_cocycle_data X D c) (P : sieve_parameter_conditions)
private theorem unit_in_M (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) : (u.U ξ).1 ∈ stabilizer_subalgebra_unitary_approximation_setup (X.kernel_sub P) (X.M P) :=
  X.commuting_map_in_sigma_algebra_cell_measure_stabilizer_2 P (u.commute_u_x ξ) fun β a => (u.cell_map_alg_endo ξ β a).le

private theorem inverse_unit_in_M (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) : (u.U ξ)⁻¹.1 ∈ stabilizer_subalgebra_unitary_approximation_setup (X.kernel_sub P) (X.M P) :=
  X.commuting_map_in_sigma_algebra_cell_measure_stabilizer_2 P (fun F hF => (u.commute_u_x ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.cell_map_alg_endo ξ β a]
    rw [← Sub.map_algEndo_mul, Units.inv_mul, Sub.map_algEndo_one]

private def unit_construction (ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) : (X.omega_construction P).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ := algebra_extension_graded.unit_map_x (u.U ξ) (u.unit_in_M P ξ) (u.inverse_unit_in_M P ξ)

private theorem product_vanishing (ξ ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (h h' : B → ℕ) (β : B) (hh : h β + (c + 1) < h' β) :
    (X.partition_of_unity_cell_measure_stabilizer P D).π h' * ((u.unit_construction P ε)⁻¹ * (u.unit_construction P ξ)⁻¹ * u.unit_construction P (ξ + ε)).1 * (X.partition_of_unity_cell_measure_stabilizer P D).π h = 0 := by
  have m := fun h => X.cylinder_set_in_sigma_algebra P (main_structure_unitary_approximation_setup.digit_level_set_measurable_cell_measure_stabilizer_2 (p := p) D (main_structure_unitary_approximation_setup.tag_of p P D h))
  have scaled_cross_difference := mul_mem (u.inverse_unit_in_M P ε) (u.inverse_unit_in_M P ξ)
  have int_matrix_to_complex_matrix := mul_mem scaled_cross_difference (u.unit_in_M P (ξ + ε))
  have eq : ((u.unit_construction P ε)⁻¹ * (u.unit_construction P ξ)⁻¹ * u.unit_construction P (ξ + ε)).1 =
      algebra_extension_graded.base_tag_true (X.le_M P) ((u.U ε)⁻¹.1 * (u.U ξ)⁻¹.1 * (u.U (ξ + ε)).1) := by
    rw [algebra_extension_graded.mulVec_mul_assoc scaled_cross_difference (u.unit_in_M P _), algebra_extension_graded.mulVec_mul_assoc (u.inverse_unit_in_M P ε) (u.inverse_unit_in_M P ξ)]
    rfl
  rw [eq, main_structure_unitary_approximation_setup.pi_eval_formula, main_structure_unitary_approximation_setup.pi_eval_formula, ← algebra_extension_graded.mulVec_mul_assoc (m h') int_matrix_to_complex_matrix, ← algebra_extension_graded.mulVec_mul_assoc (mul_mem (m h') int_matrix_to_complex_matrix) (m h),
    ← Units.val_mul, ← Units.val_mul, X.gap_vanishing (u.conjugation_element_witt_ring_over_predicate_3 ξ ε β) (by simp only [main_structure_unitary_approximation_setup.tag_of]; omega), algebra_extension_graded.mulVec_zero_2]
end transfer_cocycle_data

theorem exists_sup_shift {X : main_structure_unitary_approximation_setup p Ω j κ} {D c : ℕ} (u : transfer_cocycle_data X D c) (P : sieve_parameter_conditions) :
    ∃ w : algebraic_cocycle_data (X.omega_construction P) j (c + 1),
      (∀ H : Set (B → ℕ), w.G.sub_2 H = X.alg_ev_map P (X.C.cell {ω | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.alg_ev_map P S).map_algEndo (w.U ξ).1 = X.alg_ev_map P (S.map_algEndo (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.coefficient_existence P u.poly (u.unit_in_M P)
  obtain ⟨weighted_homog_coeff_homogeneous, val', hom'⟩ := X.coefficient_existence P u.digit_factorization (u.inverse_unit_in_M P)
  have zero : u.unit_construction P 0 = 1 := Units.ext ((congrArg (fun v : Ω.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ => algebra_extension_graded.base_tag_true _ v.1) u.zero).trans algebra_extension_graded.mulVec_one_x)
  exact ⟨⟨X.partition_of_unity_cell_measure_stabilizer P D, u.unit_construction P, zero, co, weighted_homog_coeff_homogeneous, val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.product_vanishing P⟩, X.cell_measure_formula P D, fun ξ S hS => algebra_extension_graded.map_comap_commute (u.unit_in_M P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem digit_approximation_error (P : sieve_parameter_conditions) (D : ℕ) {ω : Schanuel_constants B} {β : B} {h : ℕ} (e : main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [main_structure_unitary_approximation_setup.floor_difference, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', sieve_parameter_conditions.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem real_bound_from_nat_inequality (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ height_data_distance p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (height_data_distance p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [height_data_distance, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem approximation_error_bound_unitary_approximation_setup_2 (P : sieve_parameter_conditions) {D s : ℕ} (hs : s ≤ p ^ D) {ω : Schanuel_constants B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - height_data_distance p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ height_data_distance p j D d β * (p : ℝ) ^ D := by
    simpa using real_bound_from_nat_inequality (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : height_data_distance p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : height_data_distance p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [height_data_distance, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (digit_approximation_error P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace lifting_data_unitary_approximation_setup
variable {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {c s : ℕ} {w : algebraic_cocycle_data M j c} {η : ℝ} (g : lifting_data_unitary_approximation_setup w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot_x : g.lift ⊥ = ⊥ :=
  valued_complete_lattice.val_nonpos_eq_bot (L := g.N.Sub Unit) ((g.valuation_linear_upper_bound ⊥).trans_eq (by rw [val_bot_eq_zero_matroid_filtration_valuation, mul_zero]))
end lifting_data_unitary_approximation_setup

private theorem main_structure_unitary_approximation_setup.cell_measure_at_most_one (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (S : Ω.Sub Unit) : log_cubed_bound (X.alg_ev_map P S) ≤ 1 := by
  have top : log_cubed_bound (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cell_univ_eq_top, ← val_unfold, X.C.cell_measure_eq _ .univ, X.law, probReal_univ]
  have h₁ : log_cubed_bound (S ⊓ X.M P) ≤ log_cubed_bound (⊤ : Ω.Sub Unit) := val_strictMono_x.monotone le_top
  have h₂ : 0 ≤ log_cubed_bound (S ⊓ X.kernel_sub P) := ENNReal.toReal_nonneg
  rw [algebra_extension_graded.measure_of_step_eq_measure_inf_diff]
  linarith

private theorem sum_of_first_components (T : Finset B) (ω : Schanuel_constants B) : linear_2 (finset_sum_zf T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [linear_2, finset_sum_zf, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : main_structure_unitary_approximation_setup p Ω j κ} {P : sieve_parameter_conditions} {D c s : ℕ} {η : ℝ} {w : algebraic_cocycle_data (X.omega_construction P) j (c + 1)} (g : lifting_data_unitary_approximation_setup w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.sub_2 H = X.alg_ev_map P (X.C.cell {ω | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_approximation_set_unitary_approximation_setup (d : B → ℕ) :
    MeasurableSet (P.band_bounded_set ∩ {ω : Schanuel_constants B | ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2}) := by
  refine P.measurableSet_P_band_measure_sets_5.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_P_y).sub_const _).abs measurable_const

include hw
private theorem measure_bound_via_subset {H : Set (B → ℕ)} {F : Set (Schanuel_constants B)} (hF : MeasurableSet F)
    (h : main_structure_unitary_approximation_setup.ef p P D H ∩ P.band_bounded_set ⊆ F) : w.G.sub_2 H ≤ X.alg_ev_map P (X.C.cell F) :=
  (hw H).trans_le (X.cell_measure_monotone_cell_measure_stabilizer_2 P (main_structure_unitary_approximation_setup.digit_constraint_set_measurable P D H) hF h)

private theorem singleton_measure_lower_bound (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.sub_2 {d} ≤ g.lift (X.alg_ev_map P (X.C.cell (P.band_bounded_set ∩ {ω | ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2}))) := by
  refine (g.singleton_lift_bound d).trans (g.mono (measure_bound_via_subset hw (measurable_approximation_set_unitary_approximation_setup d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => approximation_error_bound_unitary_approximation_setup_2 P hs (e β) (hh β)⟩

private theorem cell_measure_upper_bound_unitary_approximation_setup (hs : s ≤ p ^ D) (E : Set (Schanuel_constants B)) (hE : MeasurableSet E) : g.lift (X.alg_ev_map P (X.C.cell E)) ≤
    g.a.G.sub_2 {d | ∃ ω ∈ E ∩ P.band_bounded_set, ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2} := by
  have cover : X.alg_ev_map P (X.C.cell E) ≤ w.G.sub_2 {h | ∃ ω ∈ E ∩ P.band_bounded_set, ∀ β, main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.cell_measure_monotone_cell_measure_stabilizer_2 P hE (main_structure_unitary_approximation_setup.digit_constraint_set_measurable (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := main_structure_unitary_approximation_setup.mem_box_of_support (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.lift_of_set_bound _).trans (g.a.G.fixed_points_monotone ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => approximation_error_bound_unitary_approximation_setup_2 P hs (e β) (hd β)⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : height_data_distance p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.band_bounded_set ∩ {ω : Schanuel_constants B | ∀ β, |P.y ω β - height_data_distance p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, of_target⟩ => ?_
    have h₁ := (abs_le.1 (of_target β)).1
    have h₂ := (hω.1 β).1
    simp only [sieve_parameter_conditions.y, psi_beta] at h₁ h₂
    linarith [(hω.2 β).2]
  have := singleton_measure_lower_bound g hw hs d
  rw [empty, X.C.cell_empty_eq_bot, main_structure_unitary_approximation_setup.alg_ev_map, map_preserves_bot_matroid_filtration_valuation, g.lift_bot_x, le_bot_iff, orthogonal_idempotent_decomposition_unitary_approximation_setup.sub_2, orthogonal_idempotent_decomposition_unitary_approximation_setup.indicator_singleton_x,
    submodule_rank_support.sub_map_top_iff_eq_zero] at this
  exact hd this

private theorem move (u : transfer_cocycle_data X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.alg_ev_map P S).map_algEndo (w.U ξ).1 = X.alg_ev_map P (S.map_algEndo (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - height_data_distance p j D d β)) :
    (g.a.G.sub_2 {d}).map_algEndo (triple_from_xy g.a.T (graded_ideal_witt_constructions.int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z)) ≤ g.lift (X.alg_ev_map P (X.Y z (finset_sum_zf T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (finset_sum_zf ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [finset_sum_zf], X.transition_matrix_zero_u, ← X.C.cell_univ_eq_top]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sum_of_first_components] using ha)
    rw [this, main_structure_unitary_approximation_setup.alg_ev_map, map_preserves_top_matroid_filtration_valuation, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.lower_bound_set : Set (Schanuel_constants B)) := P.measurableSet_P_band_measure_sets_2
  have hL : MeasurableSet {ω : Schanuel_constants B | a + c / (p : ℝ) ^ D ≤ linear_2 (finset_sum_zf T) 0 ω} :=
    measurableSet_le measurable_const (measurable_pair_of_nnreal_functions _ _)
  have cover : w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.alg_ev_map P (X.M P ⊓ X.Y 0 (finset_sum_zf T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (finset_sum_zf T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.lower_bound_set ∩ {ω | a + c / (p : ℝ) ^ D ≤ linear_2 (finset_sum_zf T) 0 ω}) := by
      rw [X.transition_matrix_zero_u]
      exact (X.C.cell_inter_inf _ _ hM hL).symm
    rw [cut]
    refine measure_bound_via_subset hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - height_data_distance p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (digit_approximation_error P D (e β))).2
      have h₂ := real_bound_from_nat_inequality (j := j) D (hh β)
      have h₃ : P.y ω β ≤ height_data_distance p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [sieve_parameter_conditions.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sum_of_first_components]
    linarith
  refine (g.move _ d).trans (g.mono ((submodule_rank_support.sub_map_le_of_le _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (quotient_subspace_map _ Unit).mono ((submodule_rank_support.sub_map_le_of_le _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

theorem eventually_nonempty_extension_unitary_approximation_setup_2 (X : main_structure_unitary_approximation_setup p Ω j κ) {P : sieve_parameter_conditions} (hP : P.valid_encoding_structure_conditional_midpoint_protocol j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (transfer_cocycle_data X D c) → Nonempty (cell_lifting_data X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.sigma_tendsto_at_top])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := exists_s_nonempty (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D h_pow h_entropy_bound_4 ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := exists_sup_shift u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.alg_ev_map P S)
    mono := g.mono.comp (quotient_subspace_map (X.le_M P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, main_structure_unitary_approximation_setup.alg_ev_map, lift_inf_of_le_a_pow _ ((Sub.sub_pow_unit_eq_id _).trans_le h)]
    lift_meet_join_eq S := congrArg g.lift (algebra_extension_graded.map_meet_join_eq _ S)
    lift_top := by rw [main_structure_unitary_approximation_setup.alg_ev_map, map_preserves_top_matroid_filtration_valuation, g.lift_top]
    lift_bound_2 S := (algebra_extension_graded.measure_of_step_eq_measure_inf_diff _ S).ge.trans (g.lift_bound_2 _)
    valuation_linear_upper_bound S := by
      rw [← algebra_extension_graded.measure_of_step_eq_measure_inf_diff (X.le_M P)]
      refine (g.valuation_linear_upper_bound _).trans ?_
      nlinarith [X.cell_measure_at_most_one P S]
    top := top g hw (h_pow.trans pow)
    singleton_measure_lower_bound := singleton_measure_lower_bound g hw (h_pow.trans pow)
    cell_measure_upper_bound_unitary_approximation_setup := cell_measure_upper_bound_unitary_approximation_setup g hw (h_pow.trans pow)
    move := move g hw u (h_entropy_bound_4.trans pow) hU }⟩

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
