module

public import Proofs.flat_representations_integrability
public import Proofs.sub_unit_predicate_lattice

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
namespace Flat
variable {L : Type*} [valued_complete_lattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : step_function_structure_entropy_decomposition_determinant L} {A B : Set Ω} {S T : L}

theorem set_indicator_representation.lift_ae_eq_implies_eq (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation A T) : S = T := by
  have h := congrArg (fun w : step_function_structure_entropy_decomposition_determinant L => w.step 1) (Flat.lift_ae_eq_implies_eq hS.rep hT.rep)
  simpa only [step_eq_self_when_a_in_zero_one _ one_pos le_rfl] using h

theorem set_indicator_representation.congr (hS : Φ.set_indicator_representation A S) (h : A = B) : Φ.set_indicator_representation B S := h ▸ hS

theorem weight_inverse_exists (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : is_orthogonal_pair x y := by
  have h := Φ.add hx hy
  simp only [add_neg_cancel] at h
  exact Flat.lift_ae_eq_implies_eq h (Flat.integrable_zero_2 Φ)

theorem transitive_via (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : good_matrix_predicate x y z := by
  rw [(weight_inverse_exists hx hy).bilinear_form_tau_equivalence, Φ.invariant_2 hz hx, Φ.invariant_2 hz hy]
  simp [integral_neg]

theorem neg_is_difference_algebraic_closure (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : is_orthogonal_pair x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨y', hy'⟩ := Φ.ex (f := fun ω => -f ω) (Φ.measurable_coe_x hx).neg (Φ.memLp hx).neg
  rw [(weight_inverse_exists hx hy').disjoint_unique_complement h (transitive_via hx hy' hy)]
  exact hy'

variable [IsFiniteMeasure ν]
theorem flat_empty_represents_bot (Φ : Flat L ν) : Φ.set_indicator_representation ∅ ⊥ := by
  obtain ⟨S, hS⟩ := flat_relation_exists Φ MeasurableSet.empty
  have e : S = ⊥ := by
    by_contra kernel_nonzero
    have boolean_component_weight := valued_lattice.strict (bot_lt_iff_ne_bot.2 kernel_nonzero)
    rw [hS.val_eq_real, valued_complete_lattice.val_bot] at boolean_component_weight
    simp at boolean_component_weight
  exact e ▸ hS

theorem flat_univ_represents_top (Φ : Flat L ν) : Φ.set_indicator_representation univ ⊤ := by
  obtain ⟨S, hS⟩ := flat_relation_exists Φ MeasurableSet.univ
  have e : S = ⊤ := by
    by_contra kernel_nonzero
    have boolean_component_weight := valued_lattice.strict (lt_top_iff_ne_top.2 kernel_nonzero)
    rw [hS.val_eq_real, total_measure_eq Φ] at boolean_component_weight
    exact lt_irrefl (lift_sum_formula L) boolean_component_weight
  exact e ▸ hS

theorem set_indicator_representation.spanned_finset_sup {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L}
    (h : ∀ j ∈ s, Φ.set_indicator_representation (E j) (U j)) : Φ.set_indicator_representation (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using flat_empty_represents_bot Φ
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).height_sup_le_bounded_arithmetic_instances_3 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem set_indicator_representation.is_compl (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation Aᶜ T) : IsCompl S T :=
  IsCompl.of_eq (((hS.good_map_inter hT).congr (inter_compl_self A)).lift_ae_eq_implies_eq (flat_empty_represents_bot Φ))
    (((hS.height_sup_le_bounded_arithmetic_instances_3 hT).congr (union_compl_self A)).lift_ae_eq_implies_eq (flat_univ_represents_top Φ))

theorem set_indicator_representation.split {U : L} (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation Aᶜ T) (hU : Φ.set_indicator_representation B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  ((((hU.good_map_inter hS).height_sup_le_bounded_arithmetic_instances_3 (hU.good_map_inter hT)).congr (inter_union_compl B A)).lift_ae_eq_implies_eq hU).symm

theorem rep_from_measurable_l2 (hf : Measurable f) (h2 : MemLp f 2 ν)
    (h : ∀ a, Φ.set_indicator_representation (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨y, hy⟩ := Φ.ex hf h2
  rw [← step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (flat_step_relation hy a).lift_ae_eq_implies_eq (h a))]
  exact hy

theorem translate_step (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.translate_step c) := by
  refine rep_from_measurable_l2 ((Φ.measurable_coe_x hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a => ?_
  rw [shift_step_eq_translate]
  refine (flat_step_relation hx (a - c)).congr ?_
  ext ω
  simp
end Flat

theorem pairwise_orthogonality.realize_pair_on_flat {L : Type*} [valued_complete_lattice L] {J : Type} [Fintype J] {x x' : J → step_function_structure_entropy_decomposition_determinant L}
    (h : pairwise_orthogonality x x') : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν)
      (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have hc : pairwise_orthogonality (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨by rintro (j | j); exacts [h.weight_inverse_exists j, (h.weight_inverse_exists j).symm], ?_⟩
    rintro (i | i) (k | k)
    · exact h.transitive_via i k
    · exact (h.transitive_via i k).symm
    · exact ⟨(h.transitive_via i k).1.symm, (h.transitive_via i k).2.symm⟩
    · exact ⟨(h.transitive_via i k).2.symm, (h.transitive_via i k).1.symm⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := hc.existence_of_flat_representative
  exact ⟨J ⊕ J → ℝ, inferInstance, ν, hν, Φ, fun j ω => ω (Sum.inl j),
    fun j => ⟨hΦ (.inl j), Flat.neg_is_difference_algebraic_closure (hΦ (.inl j)) (hΦ (.inr j)) (h.weight_inverse_exists j)⟩⟩

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant
