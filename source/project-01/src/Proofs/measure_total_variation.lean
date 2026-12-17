module

public import Proofs.ultrafilter_growth_data
import Proofs.pi_measure_box_reindex

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace entropy_decomposition_determinant.measure_minkowski_constructions

theorem loc_implies_measurable_measure_minkowski_constructions_2 {α : Type} [MeasurableSpace α] {f : product_finite_type → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  have : Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)

private theorem coordinate_projection_loc_measure_minkowski_constructions_2 (n : pair_index_type_entropy_decomposition_determinant) : Loc fun ω : product_finite_type => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩

theorem measurable_swap_2 (g : exists_renaming_subgroup) : Measurable (g.1 : product_finite_type → product_finite_type) :=
  Measurable.of_eval fun n => loc_implies_measurable_measure_minkowski_constructions_2 ((coordinate_projection_loc_measure_minkowski_constructions_2 n).loc_rename g⁻¹)

theorem swap_measure_preserving (g : exists_renaming_subgroup) : homogeneous_prime_annihilator.map g.1 = homogeneous_prime_annihilator := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl : Loc fun ω : product_finite_type => ω ∈ (s : Set pair_index_type_entropy_decomposition_determinant).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm : MeasurableSet ((s : Set pair_index_type_entropy_decomposition_determinant).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h : homogeneous_prime_annihilator.real (g.1 ⁻¹' (s : Set pair_index_type_entropy_decomposition_determinant).pi t) = homogeneous_prime_annihilator.real ((s : Set pair_index_type_entropy_decomposition_determinant).pi t) := probabilistic_independence_bounds.measure_invariant_under_reindexing g⁻¹ hl
  rw [Measure.map_apply (measurable_swap_2 g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n

instance (z : ℝ) : IsProbabilityMeasure (eventually_height_and_prime_bounds_3 z) := pi_measure_box.uniform_on_box_is_probability_pi_measure_box_2 z

section conjecture_implies_weak_conjecture
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem total_variation_nonneg (p q : Measure α) : 0 ≤ commute_with_ring_hom p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem total_variation_symm (p q : Measure α) : commute_with_ring_hom p q = commute_with_ring_hom q p := by simp only [commute_with_ring_hom, abs_sub_comm]
@[simp] theorem total_variation_self_zero (p : Measure α) : commute_with_ring_hom p p = 0 := by simp [commute_with_ring_hom]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem total_variation_bounds_set_diff (A : Set α) : |p.real A - q.real A| ≤ commute_with_ring_hom p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem total_variation_triangle : commute_with_ring_hom p r ≤ commute_with_ring_hom p q + commute_with_ring_hom q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (total_variation_bounds_set_diff p q A) (total_variation_bounds_set_diff q r A))
theorem total_variation_map_le (f : α → β) : commute_with_ring_hom (p.map f) (q.map f) ≤ commute_with_ring_hom p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact total_variation_bounds_set_diff p q _

private theorem measure_bound_via_total_variation (A : Set α) : p A ≤ q A + ENNReal.ofReal (commute_with_ring_hom p q) := by
  have h := (abs_sub_le_iff.1 (total_variation_bounds_set_diff p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (total_variation_nonneg p q), ofReal_measureReal, ofReal_measureReal] at h₂

private theorem prod_measure_real_bound (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (commute_with_ring_hom p q + commute_with_ring_hom p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (commute_with_ring_hom p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => measure_bound_via_total_variation p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (commute_with_ring_hom p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => measure_bound_via_total_variation p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (total_variation_nonneg _ _), ENNReal.toReal_ofReal (total_variation_nonneg _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem total_variation_prod_le_add [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    commute_with_ring_hom (p.prod p') (q.prod q') ≤ commute_with_ring_hom p q + commute_with_ring_hom p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := prod_measure_real_bound p q p' q' hA
  have h₂ := prod_measure_real_bound q p q' p' hA
  rw [total_variation_symm q p, total_variation_symm q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem total_variation_pi_le_sum [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : commute_with_ring_hom (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, commute_with_ring_hom (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], commute_with_ring_hom (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, commute_with_ring_hom (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := total_variation_map_le (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [pi_measure_box.pi_measure_map_embedding_pi_measure_box_2, pi_measure_box.pi_measure_map_embedding_pi_measure_box_2] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => commute_with_ring_hom (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := total_variation_map_le ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [pi_measure_box.prod_pi_option_elim_eq_pi_option_elim_pi_measure_box_2, pi_measure_box.prod_pi_option_elim_eq_pi_option_elim_pi_measure_box_2, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((total_variation_prod_le_add _ _ _ _).trans (add_le_add le_rfl (ih _ _)))

theorem map_dist_le_real_disagreement_set {f g : product_finite_type → α} (hf : Loc f) (hg : Loc g) :
    commute_with_ring_hom (homogeneous_prime_annihilator.map f) (homogeneous_prime_annihilator.map g) ≤ homogeneous_prime_annihilator.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : product_finite_type → α) (A : Set α), homogeneous_prime_annihilator.real (f ⁻¹' A) ≤ homogeneous_prime_annihilator.real (g ⁻¹' A) + homogeneous_prime_annihilator.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 hf) MeasurableSet.of_discrete,
    map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end conjecture_implies_weak_conjecture

theorem measurable_locally_constant_family {σ : Type} {Z : σ → product_finite_type → ℤ} (h : ∀ α, Loc (Z α)) : Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => loc_implies_measurable_measure_minkowski_constructions_2 (h α)

theorem real_disagreement_fintype_union_bound {σ : Type} [Fintype σ] (Z Z' : σ → product_finite_type → ℤ) :
    homogeneous_prime_annihilator.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, homogeneous_prime_annihilator.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)

theorem indep_locally_constant_discrete {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : product_finite_type → α} {g : product_finite_type → β} (h : Indep f g) :
    ProbabilityTheory.IndepFun f g homogeneous_prime_annihilator := by
  have hf := loc_implies_measurable_measure_minkowski_constructions_2 h.1
  have hg := loc_implies_measurable_measure_minkowski_constructions_2 h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2

open Classical in
private theorem map_integer_box_equals_pi {τ : Type} [Fintype τ] {w : τ → ℝ} {E : product_finite_type → ∀ β, pi_measure_box.box (w β)} (hE : proper_analytic_action_data E) :
    homogeneous_prime_annihilator.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := loc_implies_measurable_measure_minkowski_constructions_2 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [pi_measure_box.uniform_on_box_singleton_pi_measure_box_2]
  by_cases hx : ∀ β, x β ∈ pi_measure_box.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : homogeneous_prime_annihilator.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

private theorem exists_independent_integer_family {σ τ : Type} [Fintype σ] [Fintype τ] {Z : product_finite_type → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → product_finite_type → ℤ, (∀ β, Loc (W β)) ∧ (homogeneous_prime_annihilator.map (fun ω β => W β ω) = Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z homogeneous_prime_annihilator := by
  classical
  have : Nonempty (∀ β, pi_measure_box.box (w β)) := ⟨fun β => ⟨0, pi_measure_box.zero_mem_box_pi_measure_box_2 _⟩⟩
  obtain ⟨E, hE, hi⟩ := probabilistic_independence_bounds.integer_module_rank_bound (∀ β, pi_measure_box.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), map_integer_box_equals_pi hE, indep_locally_constant_discrete ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e

theorem exists_approximating_function {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : product_finite_type → α} (h : Loc f)
    (h' : Loc f') : ∃ g : exists_renaming_subgroup, homogeneous_prime_annihilator.real {ω | loc_rename g f ω ≠ f' ω} ≤ commute_with_ring_hom (homogeneous_prime_annihilator.map f) (homogeneous_prime_annihilator.map f') := by
  obtain ⟨I, hI⟩ := h.computable_pair_computable_function_closure_5_2 h'
  have d : DependsOn f (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg Prod.fst (hI e)
  have d' : DependsOn f' (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := probabilistic_independence_bounds.approximate_renaming d d' (ε := commute_with_ring_hom (homogeneous_prime_annihilator.map f) (homogeneous_prime_annihilator.map f')) fun A => by
    have := total_variation_bounds_set_diff (homogeneous_prime_annihilator.map f) (homogeneous_prime_annihilator.map f') A
    rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 h) MeasurableSet.of_discrete,
      map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩

namespace ultrafilter_growth_data
variable {R : ultrafilter_growth_data} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem ultrafilter_J_tendsto_atTop : Tendsto R.J (R.U : Filter ℕ) atTop := R.left_kernel_of_one_minus_eps.mono_left R.hU
theorem bounded_implies_ultrafilter_converges {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.limsup_ratio f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem limit_of_eventually_constant {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.limsup_ratio f = x := h.limUnder_eq

private theorem ratio_bounded_tendsto_and_bounds {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms z)) ∧ 0 ≤ R.weight_function_sieve_bilinear_intersection_axioms z ∧ R.weight_function_sieve_bilinear_intersection_axioms z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i a b left_kernel_of_one_minus_eps
    exact ⟨div_nonneg a left_kernel_of_one_minus_eps.le, (div_le_iff₀ left_kernel_of_one_minus_eps).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms z)) :=
    bounded_implies_ultrafilter_converges (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩

theorem sequence_growth_bounds.nonneg_s {z} (h : R.sequence_growth_bounds z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
theorem sequence_growth_bounds.density_is_limit {z} (h : R.sequence_growth_bounds z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms z)) :=
  (ratio_bounded_tendsto_and_bounds h.nonneg_s h.2.choose_spec.2).1
theorem sequence_growth_bounds.limit_in_zero_two {z} (h : R.sequence_growth_bounds z) : 0 ≤ R.weight_function_sieve_bilinear_intersection_axioms z ∧ R.weight_function_sieve_bilinear_intersection_axioms z < 2 :=
  ⟨(ratio_bounded_tendsto_and_bounds h.nonneg_s h.2.choose_spec.2).2.1,
    (ratio_bounded_tendsto_and_bounds h.nonneg_s h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
theorem characterize_by_limit {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.log_J_squared i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.sequence_growth_bounds z ∧ R.weight_function_sieve_bilinear_intersection_axioms z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, limit_of_eventually_constant h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0]
    with i hi left_kernel_of_one_minus_eps
  exact ((div_lt_iff₀ left_kernel_of_one_minus_eps).1 hi).le

private theorem subexponential_growth_ultrafilter_limit_independence.subexp_growth_bound {u : integer_sequences} (h : R.subexponential_growth_ultrafilter_limit_independence u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 0] with i hi left_kernel_of_one_minus_eps
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) left_kernel_of_one_minus_eps))

theorem subexponential_growth_ultrafilter_limit_independence.tendsto_log_approximation {u : ℕ → ℕ} (h : R.subexponential_growth_ultrafilter_limit_independence (const_nat_is_pred u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))) ∧ 0 ≤ R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i) := by
  obtain ⟨C, valuation_compat_3, hC⟩ := h.subexp_growth_bound
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 0] with i hi left_kernel_of_one_minus_eps
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg valuation_compat_3 left_kernel_of_one_minus_eps
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := ratio_bounded_tendsto_and_bounds (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
theorem subexponential_growth_ultrafilter_limit_independence.add {u v : integer_sequences} (h : R.subexponential_growth_ultrafilter_limit_independence u) (h' : R.subexponential_growth_ultrafilter_limit_independence v) : R.subexponential_growth_ultrafilter_limit_independence (u + v) := by
  obtain ⟨C, valuation_compat_3, hC⟩ := h.subexp_growth_bound
  obtain ⟨D, hD0, hD⟩ := h'.subexp_growth_bound
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hu ratio_le_sum_cross left_kernel_of_one_minus_eps
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
theorem subexponential_growth_ultrafilter_limit_independence.mul {u v : integer_sequences} (h : R.subexponential_growth_ultrafilter_limit_independence u) (h' : R.subexponential_growth_ultrafilter_limit_independence v) : R.subexponential_growth_ultrafilter_limit_independence (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu ratio_le_sum_cross
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
theorem subexponential_growth_ultrafilter_limit_independence.int_neg_primrec {u : integer_sequences} (h : R.subexponential_growth_ultrafilter_limit_independence u) : R.subexponential_growth_ultrafilter_limit_independence (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
theorem const_ultrafilter_limit_independence (c : ℤ) : R.subexponential_growth_ultrafilter_limit_independence fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [ultrafilter_J_tendsto_atTop.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]

theorem zero_ultrafilter_limit_independence : R.negligible_vs_inverse_J fun _ => 0 := isBigO_zero _ _
theorem negligible_vs_inverse_J.add {δ δ' : ℕ → ℝ} (h : R.negligible_vs_inverse_J δ) (h' : R.negligible_vs_inverse_J δ') : R.negligible_vs_inverse_J fun i => δ i + δ' i := IsBigO.add h h'
theorem negligible_vs_inverse_J.fourier_series_smul {δ : ℕ → ℝ} (h : R.negligible_vs_inverse_J δ) (c : ℝ) : R.negligible_vs_inverse_J fun i => c * δ i := IsBigO.const_mul_left h c
theorem negligible_vs_inverse_J.G_sum {δ : σ → ℕ → ℝ} (h : ∀ α, R.negligible_vs_inverse_J (δ α)) : R.negligible_vs_inverse_J fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem negligible_vs_inverse_J.mono' {δ δ' : ℕ → ℝ} (h : R.negligible_vs_inverse_J δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.negligible_vs_inverse_J δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem negligible_vs_inverse_J.mono {δ δ' : ℕ → ℝ} (h : R.negligible_vs_inverse_J δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.negligible_vs_inverse_J δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem negligible_vs_inverse_J.congr' {δ δ' : ℕ → ℝ} (h : R.negligible_vs_inverse_J δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.negligible_vs_inverse_J δ' :=
  IsBigO.congr' h e EventuallyEq.rfl

theorem disagreement_measure_negligible.Le_refl (Z : indexed_integer_family_abbrev) : R.disagreement_measure_negligible Z Z := by simpa [disagreement_measure_negligible] using zero_ultrafilter_limit_independence
theorem disagreement_measure_negligible.symm {Z Z'} (h : R.disagreement_measure_negligible Z Z') : R.disagreement_measure_negligible Z' Z := by simpa only [disagreement_measure_negligible, ne_comm] using h
theorem disagreement_measure_negligible.comp {Z Z' : σ → indexed_integer_family_abbrev} (h : ∀ α, R.disagreement_measure_negligible (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.disagreement_measure_negligible (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (negligible_vs_inverse_J.G_sum h).mono (fun _ => measureReal_nonneg) fun i =>
    le_trans (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc)) (real_disagreement_fintype_union_bound (Z · i) (Z' · i))

theorem vector_disagreement_negligible.symm {Z Z' : σ → indexed_integer_family_abbrev} (h : R.vector_disagreement_negligible Z Z') : R.vector_disagreement_negligible Z' Z :=
  negligible_vs_inverse_J.congr' h (Eventually.of_forall fun _ => total_variation_symm _ _)
theorem locally_equal_implies_equal_in_law {Z Z' : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.disagreement_measure_negligible (Z α) (Z' α)) : R.vector_disagreement_negligible Z Z' :=
  (negligible_vs_inverse_J.G_sum h).mono (fun _ => total_variation_nonneg _ _) fun i =>
    (map_dist_le_real_disagreement_set (probabilistic_independence_bounds.Loc.Sub_prod (l · i)) (probabilistic_independence_bounds.Loc.Sub_prod (l' · i))).trans (real_disagreement_fintype_union_bound (Z · i) (Z' · i))
theorem smul_preserves_equal_in_law {Z : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i)) (g : ideal_saturation_main_theorems) : R.vector_disagreement_negligible (fun α => g • Z α) Z := by
  refine zero_ultrafilter_limit_independence.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := homogeneous_prime_annihilator) (measurable_locally_constant_family (l · i)) (measurable_swap_2 (g i)⁻¹)
  rw [swap_measure_preserving] at h
  rw [h]
  exact (total_variation_self_zero _).symm

theorem indexed_family_independence.relation_preserved_under_equivalence {Z Z' : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.vector_disagreement_negligible Z Z') : R.indexed_family_independence Z' z :=
  ⟨l', h.2.1, (negligible_vs_inverse_J.add hl.symm h.2.2).mono (fun _ => total_variation_nonneg _ _) fun _ => total_variation_triangle _ _ _⟩
theorem indexed_family_independence.congr_right_2 {Z Z' : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (h' : R.indexed_family_independence Z' z) : R.vector_disagreement_negligible Z Z' :=
  (negligible_vs_inverse_J.add h.2.2 h'.2.2).mono (fun _ => total_variation_nonneg _ _) fun _ =>
    (total_variation_triangle _ _ _).trans_eq (congrArg _ (total_variation_symm _ _))
theorem indexed_family_independence.smul {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (g : ideal_saturation_main_theorems) : R.indexed_family_independence (fun α => g • Z α) z :=
  h.relation_preserved_under_equivalence (fun α i => (h.1 α i).loc_rename (g i)) (smul_preserves_equal_in_law h.1 g).symm

theorem indexed_family_independence.measurable_function_in_law {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.negligible_vs_inverse_J fun i => commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α i)).map (F i)) := by
  refine negligible_vs_inverse_J.mono h.2.2 (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := total_variation_map_le (homogeneous_prime_annihilator.map fun ω α => Z α i ω) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (measurable_locally_constant_family (h.1 · i))] at this

theorem indexed_family_independence.comp {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (e : τ ↪ σ) : R.indexed_family_independence (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [pi_measure_box.pi_measure_map_embedding_pi_measure_box_2, Function.comp_apply] using h.measurable_function_in_law fun _ x β => x (e β)⟩
theorem indexed_family_independence.implies_pointwise {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (α : σ) : R.distribution_approximation (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩

theorem distribution_approximation.implies_equal_in_distribution {Z z} (h : R.distribution_approximation Z z) : R.negligible_vs_inverse_J fun i => commute_with_ring_hom (homogeneous_prime_annihilator.map (Z i)) (eventually_height_and_prime_bounds_3 (z i)) := by
  simpa only [pi_measure_box.pi_unit_map_eq_self] using indexed_family_independence.measurable_function_in_law h fun _ x => x ()

theorem equal_in_distribution_implies {Z : indexed_integer_family_abbrev} {z} (l : ∀ i, Loc (Z i)) (hz : R.sequence_growth_bounds z)
    (h : R.negligible_vs_inverse_J fun i => commute_with_ring_hom (homogeneous_prime_annihilator.map (Z i)) (eventually_height_and_prime_bounds_3 (z i))) : R.distribution_approximation Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => total_variation_nonneg _ _) fun i => ?_⟩
  have := total_variation_map_le (homogeneous_prime_annihilator.map (Z i)) (eventually_height_and_prime_bounds_3 (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_2 (l i)), pi_measure_box.map_unit_eq_pi_unit] at this

theorem distribution_approximation.fin_le_prefix {Z z} (h : R.distribution_approximation Z z) : R.equiv_structure Z fun i => Real.exp (z i) := by
  refine h.implies_equal_in_distribution.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := total_variation_bounds_set_diff (homogeneous_prime_annihilator.map (Z i)) (eventually_height_and_prime_bounds_3 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (eventually_height_and_prime_bounds_3 _),
    pi_measure_box.uniform_on_box_complement_zero, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem indexed_family_independence.implies_independent {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.joint_independence (Z α) (Z ∘ e) := by
  have h₀ := h.measurable_function_in_law fun _ x => (x α, fun β => x (e β))
  have h₁ := h.measurable_function_in_law fun _ x => x α
  have h₂ := h.measurable_function_in_law fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => total_variation_nonneg _ _) fun i => (total_variation_triangle _ _ _).trans (add_le_add le_rfl ?_)
  rw [pi_measure_box.pi_measure_map_split _ α e he, total_variation_symm]
  exact total_variation_prod_le_add _ _ _ _
theorem joint_independence.comp {Z : indexed_integer_family_abbrev} {V : σ → indexed_integer_family_abbrev} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.joint_independence Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.joint_independence Z fun β i ω => f β i fun α => V α i ω := by
  refine negligible_vs_inverse_J.mono h (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := total_variation_map_le (homogeneous_prime_annihilator.map fun ω => (Z i ω, fun α => V α i ω)) ((homogeneous_prime_annihilator.map (Z i)).prod (homogeneous_prime_annihilator.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((loc_implies_measurable_measure_minkowski_constructions_2 (l i)).prodMk (measurable_locally_constant_family (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_locally_constant_family (l' · i))] at this
theorem indep_fun_implies {Z : indexed_integer_family_abbrev} {V : σ → indexed_integer_family_abbrev} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) homogeneous_prime_annihilator) : R.joint_independence Z V := by
  refine zero_ultrafilter_limit_independence.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (loc_implies_measurable_measure_minkowski_constructions_2 (l i)).aemeasurable
    (measurable_locally_constant_family (l' · i)).aemeasurable).1 (h i), total_variation_self_zero]
theorem indexed_family_independence.option {V : σ → indexed_integer_family_abbrev} {v} (h : R.indexed_family_independence V v) {Z z} (morphism_evaluation_at_points : R.distribution_approximation Z z) (hi : R.joint_independence Z V) :
    R.indexed_family_independence (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (negligible_vs_inverse_J.add hi (morphism_evaluation_at_points.implies_equal_in_distribution.add h.2.2)).mono (fun _ => total_variation_nonneg _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [morphism_evaluation_at_points.1 (), h.1 α]
  · rintro (_ | α)
    exacts [morphism_evaluation_at_points.2.1 (), h.2.1 α]
  have h₁ := total_variation_map_le (homogeneous_prime_annihilator.map fun ω => (Z i ω, fun α => V α i ω))
    ((eventually_height_and_prime_bounds_3 (z i)).prod (Measure.pi fun α => eventually_height_and_prime_bounds_3 (v α i))) fun c (o : Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((loc_implies_measurable_measure_minkowski_constructions_2 (morphism_evaluation_at_points.1 () i)).prodMk (measurable_locally_constant_family (h.1 · i))),
    pi_measure_box.prod_pi_option_elim_eq_pi_option_elim_pi_measure_box_2] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((total_variation_triangle _ _ _).trans (add_le_add le_rfl (total_variation_prod_le_add _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl

theorem equal_in_law_implies_scalar_witness {Z Z' : σ → indexed_integer_family_abbrev} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.vector_disagreement_negligible Z Z') : ∃ g : ideal_saturation_main_theorems, ∀ α, R.disagreement_measure_negligible (g • Z α) (Z' α) := by
  choose g hg using fun i => exists_approximating_function (probabilistic_independence_bounds.Loc.Sub_prod (h · i)) (probabilistic_independence_bounds.Loc.Sub_prod (h' · i))
  refine ⟨g, fun α => negligible_vs_inverse_J.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)

private theorem exists_independent_family_with_product_measure {Z : σ → indexed_integer_family_abbrev} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.sequence_growth_bounds (w β)) :
    ∃ W : τ → indexed_integer_family_abbrev, R.indexed_family_independence W w ∧ (∀ i, homogeneous_prime_annihilator.map (fun ω β => W β i ω) = Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) homogeneous_prime_annihilator := by
  choose W hl analyticity_hyp_2 hi using fun i => exists_independent_integer_family (probabilistic_independence_bounds.Loc.Sub_prod (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, analyticity_hyp_2, hi⟩
  simpa only [analyticity_hyp_2, total_variation_self_zero] using zero_ultrafilter_limit_independence

theorem exists_independent_single_family {Z : σ → indexed_integer_family_abbrev} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.sequence_growth_bounds w) :
    ∃ W : indexed_integer_family_abbrev, R.distribution_approximation W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) homogeneous_prime_annihilator := by
  obtain ⟨W, hW, -, hi⟩ := exists_independent_family_with_product_measure h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.implies_pointwise (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem exists_independent_family_with_extension_property {Z : σ → indexed_integer_family_abbrev} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.sequence_growth_bounds (w β)) :
    ∃ W : τ → indexed_integer_family_abbrev, R.indexed_family_independence W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) homogeneous_prime_annihilator) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.indexed_family_independence (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.indexed_family_independence (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, analyticity_hyp_2, hi⟩ := exists_independent_family_with_product_measure h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => total_variation_nonneg _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have def_height_bounds_and_constructions_5 := measurable_locally_constant_family (hY.1 · i)
  have threshold_max_approximation_framework := measurable_locally_constant_family (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) homogeneous_prime_annihilator :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := total_variation_map_le (homogeneous_prime_annihilator.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => eventually_height_and_prime_bounds_3 (y γ i)).prod (Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (def_height_bounds_and_constructions_5.prodMk threshold_max_approximation_framework), pi_measure_box.pi_prod_sum_elim_eq_pi_sum_elim_pi_measure_box_2,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map def_height_bounds_and_constructions_5.aemeasurable threshold_max_approximation_framework.aemeasurable).1 hind, analyticity_hyp_2] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((total_variation_prod_le_add _ _ _ _).trans_eq (by rw [total_variation_self_zero, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl

private def subgroup_of_fixing_elements (I : Finset pair_index_type_entropy_decomposition_determinant) : Subgroup exists_renaming_subgroup where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem simultaneously_diagonalizable.exists_subgroup_equal_to_set {ι : Type} {H : ι → Set ideal_saturation_main_theorems} (h : simultaneously_diagonalizable H) (a : ι) :
    ∃ K : Subgroup ideal_saturation_main_theorems, (K : Set ideal_saturation_main_theorems) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => subgroup_of_fixing_elements (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl
end ultrafilter_growth_data

end entropy_decomposition_determinant.measure_minkowski_constructions
