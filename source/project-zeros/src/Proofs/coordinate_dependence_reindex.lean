module

public import Proofs.independent_uniform_measure

import Proofs.agreement_on_index_sets

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

variable {Γ Δ Θ : Type}

namespace independent_family_measure

abbrev dependent_fin_family_type (I : Finset pair_index_type_entropy_decomposition_determinant) : Type := (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))

theorem left_inverse_of (I : Finset pair_index_type_entropy_decomposition_determinant) (x : dependent_fin_family_type I) : coordinate_projection_probabilistic_independence_bounds I (extend_fin_fun I x) = x :=
  funext fun n => by simp [coordinate_projection_probabilistic_independence_bounds, extend_fin_fun, n.2]

theorem depends_on_preserved_under {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (ω : product_finite_type) :
    Z (extend_fin_fun I (coordinate_projection_probabilistic_independence_bounds I ω)) = Z ω :=
  h fun i hi => by simp [coordinate_projection_probabilistic_independence_bounds, extend_fin_fun, Finset.mem_coe.mp hi]

theorem depends_on_projection (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ h => funext fun n => h n n.2

theorem reindex_is_local (I : Finset pair_index_type_entropy_decomposition_determinant) : Loc (coordinate_projection_probabilistic_independence_bounds I) := ⟨I, depends_on_projection I⟩

theorem depends_on_rename {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {S : Set pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z S)
    (h' : measurable_wrt Z' Z) : DependsOn Z' S :=
  fun _ _ e => h' _ _ (h e)

theorem span_depends_on {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {I I' : Finset pair_index_type_entropy_decomposition_determinant}
    (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (h' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (shifted_pair Z Z') ((I ∪ I' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ e => Prod.ext (h fun i hi => e i (by simp [hi])) (h' fun i hi => e i (by simp [hi]))

theorem loc_composed_measurable (Z : product_finite_type → Γ) (f : Γ → Δ) : measurable_wrt (fun ω => f (Z ω)) Z :=
  fun _ _ h => congrArg f h

theorem measurable_set_factors_through_independent_family_measure_3 {Z : product_finite_type → Γ} {A : product_finite_type → Prop} (h : measurable_wrt A Z) :
    ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun hA => ⟨ω, rfl, hA⟩, fun ⟨ω', h₁, h₂⟩ => (h ω' ω h₁).mp h₂⟩⟩

theorem rename_mul (g h : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_action (g * h) Z = loc_action g (loc_action h Z) := rfl

theorem rename_involutive (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_action g (loc_action g⁻¹ Z) = Z := by
  rw [← rename_mul, mul_inv_cancel]; rfl

private theorem subtype_funext_iff_pointwise {p : pair_index_type_entropy_decomposition_determinant → Prop} {x y : product_finite_type} :
    (fun n : {n // p n} => x n) = (fun n : {n // p n} => y n) ↔ ∀ n, p n → x n = y n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem rename_preserves_dependency_on_renamed_set {g : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) {Z : product_finite_type → Γ}
    (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : DependsOn (loc_action g Z) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun x y hxy => h (subtype_funext_iff_pointwise.1 (hg.renaming_inv.2 x y (subtype_funext_iff_pointwise.2 hxy)))

theorem finite_support_union {Z : product_finite_type → Γ} (h : Loc Z) (g : equiv_relabeling_as_monodromy_matrix) :
    ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ∧ Renaming g.1 I :=
  let ⟨J, left_kernel_of_one_minus_eps⟩ := h; let ⟨K, hK⟩ := g.2; ⟨J ∪ K, left_kernel_of_one_minus_eps.mono (by simp), hK.mono (by simp)⟩

theorem two_loc_share_finite_set {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ∧ DependsOn Z' (I : Set pair_index_type_entropy_decomposition_determinant) :=
  let ⟨J, left_kernel_of_one_minus_eps⟩ := h; let ⟨K, hK⟩ := h'; ⟨J ∪ K, left_kernel_of_one_minus_eps.mono (by simp), hK.mono (by simp)⟩

theorem uniform_measure_on_finite_set_is_measurable (I : Finset pair_index_type_entropy_decomposition_determinant) : Measurable (coordinate_projection_probabilistic_independence_bounds I) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem uniform_measure_point_mass (I : Finset pair_index_type_entropy_decomposition_determinant) (x : dependent_fin_family_type I) :
    (well_typed_assignment.map (coordinate_projection_probabilistic_independence_bounds I)).real {x} = 1 / Fintype.card (dependent_fin_family_type I) := by
  rw [show well_typed_assignment.map (coordinate_projection_probabilistic_independence_bounds I) = Measure.pi fun n : I =>
    (PMF.uniformOfFintype (Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant)))).toMeasure from
      Measure.infinitePi_map_restrict _, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_prod, Fintype.card_pi, Finset.prod_inv_distrib]

theorem card_invariant_under_equiv_independent_family_measure {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    gl_index_type.probability_x (fun x => p (e x)) = gl_index_type.probability_x p := by
  classical simp [gl_index_type.probability_x, Fintype.card_congr e, Finset.card_equiv e (t := Finset.univ.filter p)]

theorem nonneg_modular_update_probability (A : product_finite_type → Prop) : 0 ≤ probability_x A := measureReal_nonneg

theorem probability_at_most_one (A : product_finite_type → Prop) : probability_x A ≤ 1 := measureReal_le_one

theorem probability_congr {A B : product_finite_type → Prop} (h : ∀ ω, A ω ↔ B ω) : probability_x A = probability_x B :=
  congrArg probability_x (funext fun ω => propext (h ω))

theorem probability_of_true_event {A : product_finite_type → Prop} (h : ∀ ω, A ω) : probability_x A = 1 := by simp [probability_x, h]

theorem probability_of_false_event {A : product_finite_type → Prop} (h : ∀ ω, ¬ A ω) : probability_x A = 0 := by simp [probability_x, h]

end independent_family_measure

theorem depends_on_iff_ker_partition {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} :
    DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ↔ tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h fun i hi => congrFun e ⟨i, hi⟩, fun h _ _ e => h (funext fun n => e n n.2)⟩

theorem Loc.pair_relation_base {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : measurable_wrt Z' Z) : Loc Z' :=
  let ⟨I, hI⟩ := h; ⟨I, independent_family_measure.depends_on_rename hI h'⟩

theorem Loc.comp {Z : product_finite_type → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) :=
  h.pair_relation_base (independent_family_measure.loc_composed_measurable Z f)

theorem Loc.shifted_pair {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') : Loc (shifted_pair Z Z') :=
  let ⟨I, hI⟩ := h; let ⟨I', hI'⟩ := h'; ⟨I ∪ I', independent_family_measure.span_depends_on hI hI'⟩

theorem Loc.iInf_mem_x {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  classical
  have := Fintype.ofFinite σ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun x y e => funext fun α => hI α fun i hi =>
    e i (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hi⟩)⟩

theorem Loc.step_property_implies_finite_step_range {Z : product_finite_type → Γ} (h : Loc Z) : (Set.range Z).Finite :=
  let ⟨I, hI⟩ := h
  (Set.finite_range fun x : independent_family_measure.dependent_fin_family_type I => Z (extend_fin_fun I x)).subset
    (Set.range_subset_iff.2 fun ω => ⟨coordinate_projection_probabilistic_independence_bounds I ω, independent_family_measure.depends_on_preserved_under hI ω⟩)

theorem ker_action_eq_move (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : Setoid.ker (loc_action g Z) = tree_node_tree_pullback_submodule.move g.1 (Setoid.ker Z) := rfl

theorem ker_indicator_eq_partition (I : Finset pair_index_type_entropy_decomposition_determinant) : Setoid.ker (coordinate_projection_probabilistic_independence_bounds I) = rescaled_eta I := rfl

theorem action_fix_iff_stabilizer {g : equiv_relabeling_as_monodromy_matrix} {Z : product_finite_type → Γ} : loc_action g Z = Z ↔ g ∈ stab_u_alpha (Setoid.ker Z) :=
  ⟨fun h ω => Setoid.ker_def.2 <| Eq.symm <| by simpa [loc_action] using congrFun h (g.1 ω),
    fun h => funext fun ω => by simpa [loc_action] using (Setoid.ker_def.1 (h (g.1.symm ω))).symm⟩

theorem Loc.loc_action {Z : product_finite_type → Γ} (h : Loc Z) (g : equiv_relabeling_as_monodromy_matrix) : Loc (loc_action g Z) :=
  (independent_family_measure.finite_support_union h g).imp fun _ h => independent_family_measure.rename_preserves_dependency_on_renamed_set h.2 h.1

theorem prob_eq_finite_sum {A : product_finite_type → Prop} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn A (I : Set pair_index_type_entropy_decomposition_determinant)) :
    probability_x A = approx_probability I A := by
  classical rw [probability_x, approx_probability, gl_index_type.probability_x, show {ω | A ω} = coordinate_projection_probabilistic_independence_bounds I ⁻¹' ↑({x | A (extend_fin_fun I x)} : Finset _)
    by ext ω; simp [independent_family_measure.depends_on_preserved_under h ω],
    ← map_measureReal_apply (independent_family_measure.uniform_measure_on_finite_set_is_measurable I) (Set.toFinite _).measurableSet,
    ← sum_measureReal_singleton]
  simp only [independent_family_measure.uniform_measure_point_mass, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem prob_action_invariant (g : equiv_relabeling_as_monodromy_matrix) {A : product_finite_type → Prop} (h : Loc A) : probability_x (loc_action g A) = probability_x A := by
  open independent_family_measure in
  obtain ⟨I, hAI, hg⟩ := finite_support_union h g
  let e : dependent_fin_family_type I → dependent_fin_family_type I := fun x => loc_action g (coordinate_projection_probabilistic_independence_bounds I) (extend_fin_fun I x)
  have he : Function.Surjective e := fun y => ⟨coordinate_projection_probabilistic_independence_bounds I ((g : Equiv.Perm product_finite_type) (extend_fin_fun I y)), by
    change loc_action g (coordinate_projection_probabilistic_independence_bounds I) (extend_fin_fun I (coordinate_projection_probabilistic_independence_bounds I _)) = y
    rw [depends_on_preserved_under (rename_preserves_dependency_on_renamed_set hg (depends_on_projection I))]; simp [loc_action, left_inverse_of]⟩
  rw [prob_eq_finite_sum (rename_preserves_dependency_on_renamed_set hg hAI), prob_eq_finite_sum hAI, approx_probability, approx_probability, ← card_invariant_under_equiv_independent_family_measure
    (.ofBijective e ⟨Finite.injective_iff_surjective.mpr he, he⟩) fun y => A (extend_fin_fun I y)]
  exact congrArg _ (funext fun x => (depends_on_preserved_under hAI _).symm)

namespace independent_family_measure

theorem loc_event_measurable {A : product_finite_type → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  convert uniform_measure_on_finite_set_is_measurable I (Set.toFinite {x | A (extend_fin_fun I x)}).measurableSet
  exact Set.ext fun ω => by simp [depends_on_preserved_under hI ω]

theorem prob_positive_if_holds {A : product_finite_type → Prop} (h : Loc A) {ω : product_finite_type} (hω : A ω) : 0 < probability_x A := by
  obtain ⟨I, hI⟩ := h
  rw [prob_eq_finite_sum hI, approx_probability, gl_index_type.probability_x]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨coordinate_projection_probabilistic_independence_bounds I ω⟩)
  exact_mod_cast Finset.card_pos.mpr ⟨coordinate_projection_probabilistic_independence_bounds I ω, by simp [depends_on_preserved_under hI ω, hω]⟩

theorem loc_partition_probability {Z : product_finite_type → Γ} {A : product_finite_type → Prop} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, probability_x (fun ω => Z ω = c ∧ A ω) = probability_x A := by
  have hU : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := Set.ext fun ω => by simpa using hs ω
  simp only [probability_x]
  rw [hU, measureReal_biUnion_finset _ fun c _ =>
    loc_event_measurable (A := fun ω => Z ω = c ∧ A ω) ((one_point_weighted_sum_probabilistic_independence_bounds.shifted_pair hA).comp fun p => p.1 = c ∧ p.2)]
  exact fun c _ d _ hcd => Set.disjoint_left.mpr fun ω h h' => hcd (h.1.symm.trans h'.1)

open Classical in
theorem loc_expectation_finite_sum {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    probability_x (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, probability_x fun ω => Z ω = c := by
  rw [← loc_partition_probability one_point_weighted_sum_probabilistic_independence_bounds (A := fun ω => P (Z ω)) (one_point_weighted_sum_probabilistic_independence_bounds.comp P) (s := s.filter P)
    fun ω h => Finset.mem_filter.mpr ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => probability_congr fun ω => ?_
  exact ⟨And.left, fun h => ⟨h, h ▸ (Finset.mem_filter.mp hc).2⟩⟩

theorem local_variable_finite_range {Z : product_finite_type → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.step_property_implies_finite_step_range.toFinset, fun ω => by simp⟩

theorem prob_sums_to_one {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, probability_x (fun ω => Z ω = c) = 1 := by
  simpa [probability_of_true_event] using
    loc_partition_probability one_point_weighted_sum_probabilistic_independence_bounds (A := fun _ => True) (one_point_weighted_sum_probabilistic_independence_bounds.comp fun _ => True) fun ω _ => hs ω

theorem probability_of_preimage [Fintype Γ] {E : product_finite_type → Γ} (h : uniform_random_variable E) (P : Γ → Prop) :
    probability_x (fun ω => P (E ω)) = gl_index_type.probability_x P := by
  rw [loc_expectation_finite_sum h.1 P fun _ => Finset.mem_univ _]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, gl_index_type.probability_x, mul_one_div]

theorem independent_events_factor {A A' : product_finite_type → Prop} {I I' : Finset pair_index_type_entropy_decomposition_determinant}
    (h : DependsOn A (I : Set pair_index_type_entropy_decomposition_determinant)) (h' : DependsOn A' (I' : Set pair_index_type_entropy_decomposition_determinant)) (hd : Disjoint I I') :
    probability_x (fun ω => A ω ∧ A' ω) = probability_x A * probability_x A' := by
  have hind : ProbabilityTheory.IndepFun (coordinate_projection_probabilistic_independence_bounds I) (coordinate_projection_probabilistic_independence_bounds I') well_typed_assignment := by
    have : ProbabilityTheory.iIndepFun (fun n (ω : product_finite_type) => id (ω n)) well_typed_assignment := by
      unfold well_typed_assignment; exact ProbabilityTheory.iIndepFun_infinitePi fun _ => measurable_id
    exact this.indepFun_finset I I' hd fun n => measurable_pi_apply n
  have hpre {B : product_finite_type → Prop} {J : Finset pair_index_type_entropy_decomposition_determinant} (hB : DependsOn B (J : Set pair_index_type_entropy_decomposition_determinant)) :
      {ω | B ω} = coordinate_projection_probabilistic_independence_bounds J ⁻¹' {x | B (extend_fin_fun J x)} := by
    ext ω; simp [depends_on_preserved_under hB ω]
  simp only [probability_x, Measure.real, Set.ofPred_and, hpre h, hpre h']
  rw [hind.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet, ENNReal.toReal_mul]

end independent_family_measure

end entropy_decomposition_determinant.probabilistic_independence_bounds
