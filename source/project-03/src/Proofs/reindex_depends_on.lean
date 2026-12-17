module

public import Proofs.independent_uniform_measure
import Proofs.index_agreement_congruence

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable {Γ Δ Θ : Type}

namespace independent_family_measure
abbrev dependent_fin_family_type (I : Finset pair_index_type_entropy_decomposition_determinant) : Type := (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))

theorem reindex_roundtrip (I : Finset pair_index_type_entropy_decomposition_determinant) (x : dependent_fin_family_type I) : coordinate_projection_probabilistic_independence_bounds I (embedding_difference_extension I x) = x :=
  funext fun n => dite_eq_left n.2

theorem depends_on_reindex_eq {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (ω : product_finite_type) :
    Z (embedding_difference_extension I (coordinate_projection_probabilistic_independence_bounds I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn

theorem reindex_depends_on (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ h => funext fun n => h n n.2

theorem reindex_is_local (I : Finset pair_index_type_entropy_decomposition_determinant) : Loc (coordinate_projection_probabilistic_independence_bounds I) := ⟨I, reindex_depends_on I⟩

theorem depends_on_composition {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {S : Set pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z S) (h' : measurable_wrt Z' Z) :
    DependsOn Z' S := fun _ _ e => h' _ _ (h e)

theorem depends_on_pair_union {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (h' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant)) : DependsOn (computable_pair_computable_function_closure_5_2 Z Z') ((I ∪ I' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [show n ∈ I from hn]))
    (h' fun n hn => e n (by simp [show n ∈ I' from hn]))

theorem relation_composition_right (Z : product_finite_type → Γ) (f : Γ → Δ) : measurable_wrt (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem measurable_set_factors_through_independent_family_measure_2 {Z : product_finite_type → Γ} {A : product_finite_type → Prop} (h : measurable_wrt A Z) : ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun a => ⟨ω, rfl, a⟩, fun ⟨ω', e, a⟩ => h ω' ω e ▸ a⟩⟩
end independent_family_measure

theorem depends_on_iff_ker_containment {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} :
    DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ↔ tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h (theta_non_degenerate.agrees_on_finset_iff.1 e), fun h _ _ e => h (theta_non_degenerate.agrees_on_finset_iff.2 e)⟩

theorem Loc.pair_is_dependent {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : measurable_wrt Z' Z) : Loc Z' :=
  h.imp fun _ hI => independent_family_measure.depends_on_composition hI h'
theorem Loc.comp {Z : product_finite_type → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) := h.pair_is_dependent (independent_family_measure.relation_composition_right Z f)
theorem Loc.computable_pair_computable_function_closure_5_2 {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') : Loc (computable_pair_computable_function_closure_5_2 Z Z') :=
  let ⟨_, hI⟩ := h
  let ⟨_, hI'⟩ := h'
  ⟨_, independent_family_measure.depends_on_pair_union hI hI'⟩
theorem Loc.Sub_prod {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩
theorem Loc.delta_bounded_finite_range {Z : product_finite_type → Γ} (h : Loc Z) : (Set.range Z).Finite := by
  obtain ⟨I, hI⟩ := h
  refine (Set.finite_range fun x => Z (embedding_difference_extension I x)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨coordinate_projection_probabilistic_independence_bounds I ω, independent_family_measure.depends_on_reindex_eq hI ω⟩

theorem rename_ker_eq_move (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : Setoid.ker (loc_rename g Z) = tree_node_tree_pullback_submodule.move g.1 (Setoid.ker Z) := rfl
theorem perm_kernel_eq (I : Finset pair_index_type_entropy_decomposition_determinant) : Setoid.ker (coordinate_projection_probabilistic_independence_bounds I) = setoid_ker_on_subset I := rfl
theorem rename_fixes_iff_kernel {g : equiv_relabeling_as_monodromy_matrix} {Z : product_finite_type → Γ} : loc_rename g Z = Z ↔ g ∈ stab_u (Setoid.ker Z) := by
  refine ⟨fun h ω => ?_, fun h => funext fun ω => ?_⟩
  · simpa using (congrFun h (g.1 ω)).symm
  · simpa using (h (g.1.symm ω)).symm

namespace independent_family_measure
theorem rename_mul (g h : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_rename (g * h) Z = loc_rename g (loc_rename h Z) := rfl
theorem rename_inv (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_rename g (loc_rename g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)

theorem rename_preserves_depends_on {g : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) {Z : product_finite_type → Γ}
    (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : DependsOn (loc_rename g Z) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ e => h (theta_non_degenerate.agrees_on_finset_iff.1 (hg.inv_2.2 _ _ (theta_non_degenerate.agrees_on_finset_iff.2 e)))

theorem loc_finite_support {Z : product_finite_type → Γ} (h : Loc Z) (g : equiv_relabeling_as_monodromy_matrix) :
    ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ∧ Renaming g.1 I := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := g.2
  exact ⟨I ∪ J, hI.mono (by simp), left_kernel_of_one_minus_eps.mono Finset.subset_union_right⟩

theorem loc_common_support {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ∧ DependsOn Z' (I : Set pair_index_type_entropy_decomposition_determinant) :=
  let ⟨I, hI⟩ := h.computable_pair_computable_function_closure_5_2 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem perm_measurable (I : Finset pair_index_type_entropy_decomposition_determinant) : Measurable (coordinate_projection_probabilistic_independence_bounds I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.1

theorem perm_map_uniform (I : Finset pair_index_type_entropy_decomposition_determinant) (x : dependent_fin_family_type I) :
    (well_typed_assignment.map (coordinate_projection_probabilistic_independence_bounds I)).real {x} = 1 / Fintype.card (dependent_fin_family_type I) := by
  have h : well_typed_assignment.map (coordinate_projection_probabilistic_independence_bounds I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [ENNReal.toReal_prod]

theorem equiv_invariant_card {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    gl_index_type.probability_x (fun x => p (e x)) = gl_index_type.probability_x p := by
  classical
  unfold gl_index_type.probability_x
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp
end independent_family_measure

theorem Loc.loc_rename {Z : product_finite_type → Γ} (h : Loc Z) (g : equiv_relabeling_as_monodromy_matrix) : Loc (loc_rename g Z) :=
  let ⟨I, hI, hg⟩ := independent_family_measure.loc_finite_support h g
  ⟨I, independent_family_measure.rename_preserves_depends_on hg hI⟩

theorem depends_on_measure_eq_finite_sum {A : product_finite_type → Prop} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn A (I : Set pair_index_type_entropy_decomposition_determinant)) : probability_x A = approx_probability I A := by
  classical
  have e : {ω | A ω} = coordinate_projection_probabilistic_independence_bounds I ⁻¹' (Finset.univ.filter fun x => A (embedding_difference_extension I x) : Finset (independent_family_measure.dependent_fin_family_type I)) := by
    ext ω
    simp [independent_family_measure.depends_on_reindex_eq h]
  rw [probability_x, e, ← map_measureReal_apply (independent_family_measure.perm_measurable I) MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp only [independent_family_measure.perm_map_uniform, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  unfold approx_probability gl_index_type.probability_x
  congr

theorem measure_invariant_under_reindexing (g : equiv_relabeling_as_monodromy_matrix) {A : product_finite_type → Prop} (h : Loc A) : probability_x (loc_rename g A) = probability_x A := by
  obtain ⟨I, hI, hg⟩ := independent_family_measure.loc_finite_support h g
  let f : independent_family_measure.dependent_fin_family_type I → independent_family_measure.dependent_fin_family_type I := fun x => coordinate_projection_probabilistic_independence_bounds I (g.1.symm (embedding_difference_extension I x))
  have inj : Function.Injective f := fun x y e => by
    have := hg.2 _ _ e
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply] at this
    exact (independent_family_measure.reindex_roundtrip I x).symm.trans (Eq.trans this (independent_family_measure.reindex_roundtrip I y))
  rw [depends_on_measure_eq_finite_sum hI, depends_on_measure_eq_finite_sum (independent_family_measure.rename_preserves_depends_on hg hI), approx_probability, approx_probability,
    ← independent_family_measure.equiv_invariant_card (Equiv.ofBijective f inj.bijective_of_finite) fun x => A (embedding_difference_extension I x)]
  exact congrArg gl_index_type.probability_x (funext fun x => (independent_family_measure.depends_on_reindex_eq hI _).symm)

namespace independent_family_measure
theorem density_nonneg_equidistribution_zeta_properties_2 (A : product_finite_type → Prop) : 0 ≤ probability_x A := measureReal_nonneg
theorem measure_le_one (A : product_finite_type → Prop) : probability_x A ≤ 1 := measureReal_le_one
theorem prob_congr_modular_update_probability_2 {A B : product_finite_type → Prop} (h : ∀ ω, A ω ↔ B ω) : probability_x A = probability_x B :=
  congrArg probability_x (funext fun ω => propext (h ω))
theorem measure_of_true {A : product_finite_type → Prop} (h : ∀ ω, A ω) : probability_x A = 1 := by
  rw [probability_x, Set.eq_univ_of_forall (s := {ω | A ω}) h, probReal_univ]
theorem measure_of_false {A : product_finite_type → Prop} (h : ∀ ω, ¬ A ω) : probability_x A = 0 := by
  rw [probability_x, Set.eq_empty_of_forall_notMem (s := {ω | A ω}) h, measureReal_empty]

theorem local_predicate_measurable {A : product_finite_type → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  have e : {ω | A ω} = coordinate_projection_probabilistic_independence_bounds I ⁻¹' {x | A (embedding_difference_extension I x)} := by
    ext ω
    simp [depends_on_reindex_eq hI]
  exact e ▸ perm_measurable I MeasurableSet.of_discrete

theorem card_pos_of_mem {A : product_finite_type → Prop} (h : Loc A) {ω : product_finite_type} (hω : A ω) : 0 < probability_x A := by
  classical
  obtain ⟨I, hI⟩ := h
  rw [depends_on_measure_eq_finite_sum hI, approx_probability, gl_index_type.probability_x]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨coordinate_projection_probabilistic_independence_bounds I ω, ?_⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  simpa [depends_on_reindex_eq hI] using hω

theorem probability_fiber_decomposition {Z : product_finite_type → Γ} {A : product_finite_type → Prop} (morphism_evaluation_at_points : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, probability_x (fun ω => Z ω = c ∧ A ω) = probability_x A := by
  have e : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by
    ext ω
    simpa using hs ω
  rw [probability_x, e, measureReal_biUnion_finset]
  · rfl
  · exact fun c _ c' _ ne => Set.disjoint_left.2 fun ω h h' => ne (h.1.symm.trans h'.1)
  · exact fun c _ => local_predicate_measurable ((morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 hA).comp fun x => x.1 = c ∧ x.2)

open Classical in
theorem renaming_invariance_of_count {Z : product_finite_type → Γ} (morphism_evaluation_at_points : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    probability_x (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, probability_x fun ω => Z ω = c := by
  rw [← probability_fiber_decomposition (A := fun ω => P (Z ω)) morphism_evaluation_at_points (morphism_evaluation_at_points.comp P) (s := s.filter P) fun ω h => Finset.mem_filter.2 ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => prob_congr_modular_update_probability_2 fun ω => ⟨And.left, fun e => ⟨e, ?_⟩⟩
  exact (e ▸ (Finset.mem_filter.1 hc).2 : P (Z ω))

theorem local_variable_finite_range {Z : product_finite_type → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.delta_bounded_finite_range.toFinset, fun ω => by simp⟩

theorem card_sum_equals_one {Z : product_finite_type → Γ} (morphism_evaluation_at_points : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, probability_x (fun ω => Z ω = c) = 1 := by
  have h := probability_fiber_decomposition (A := fun _ => True) morphism_evaluation_at_points (morphism_evaluation_at_points.comp fun _ => True) (s := s) fun ω _ => hs ω
  rw [measure_of_true fun _ => trivial] at h
  simpa using h

theorem uniform_variable_measure_eq_counting [Fintype Γ] {E : product_finite_type → Γ} (h : uniform_random_variable E) (P : Γ → Prop) : probability_x (fun ω => P (E ω)) = gl_index_type.probability_x P := by
  rw [renaming_invariance_of_count h.1 P (s := Finset.univ) fun _ => Finset.mem_univ _, gl_index_type.probability_x]
  simp [h.2, div_eq_mul_inv]

theorem measure_independent_events {A A' : product_finite_type → Prop} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn A (I : Set pair_index_type_entropy_decomposition_determinant))
    (h' : DependsOn A' (I' : Set pair_index_type_entropy_decomposition_determinant)) (hd : Disjoint I I') : probability_x (fun ω => A ω ∧ A' ω) = probability_x A * probability_x A' := by
  have coords : ProbabilityTheory.iIndepFun (fun n (ω : product_finite_type) => ω n) well_typed_assignment :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | A (embedding_difference_extension I x)} {x | A' (embedding_difference_extension I' x)} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e : (fun (ω : product_finite_type) (n : I) => ω n) ⁻¹' {x | A (embedding_difference_extension I x)} = {ω | A ω} :=
    Set.ext fun ω => (depends_on_reindex_eq h ω).to_iff
  have e' : (fun (ω : product_finite_type) (n : I') => ω n) ⁻¹' {x | A' (embedding_difference_extension I' x)} = {ω | A' ω} :=
    Set.ext fun ω => (depends_on_reindex_eq h' ω).to_iff
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
end independent_family_measure

end entropy_decomposition_determinant.probabilistic_independence_bounds
