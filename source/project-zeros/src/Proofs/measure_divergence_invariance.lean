module

public import Proofs.ultrafilter_growth
import Proofs.pi_measure_product_laws

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace entropy_decomposition_determinant.measure_minkowski_constructions

theorem loc_implies_measurable_measure_minkowski_constructions_3 {α : Type} [MeasurableSpace α] {f : product_finite_type → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  simpa only [Function.comp_def, entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.depends_on_preserved_under hI] using
    (measurable_of_countable fun x => f (extend_fin_fun I x)).comp
        (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.uniform_measure_on_finite_set_is_measurable I)
private theorem coordinate_projection_loc_measure_minkowski_constructions_3 (n : pair_index_type_entropy_decomposition_determinant) : Loc fun ω : product_finite_type => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩
theorem group_action_measurable (g : exists_renaming_subgroup) : Measurable (g.1 : product_finite_type → product_finite_type) :=
  measurable_pi_iff.2 fun m => loc_implies_measurable_measure_minkowski_constructions_3 ((coordinate_projection_loc_measure_minkowski_constructions_3 m).loc_action g⁻¹)
theorem measure_invariant_under_group (g : exists_renaming_subgroup) : well_typed_assignment.map g.1 = well_typed_assignment := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun C hC => ?_) (by simp [Measure.map_apply (group_action_measurable g)])
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  have := entropy_decomposition_determinant.probabilistic_independence_bounds.prob_action_invariant g⁻¹ (A := fun ω : product_finite_type => ω ∈ cylinder s S)
    ⟨s, fun x y h => by simp only [mem_cylinder]; congr 1; exact funext fun i => h i i.2⟩
  rw [Measure.map_apply (group_action_measurable g) (hS.cylinder s)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
instance (z : ℝ) : IsProbabilityMeasure (uniform_measure_on_symmetric_interval z) := pi_measure_box.uniform_on_box_is_probability_pi_measure_box_3 z

section conjecture_implies_weak_conjecture
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β]
theorem divergence_nonneg_measure_minkowski_constructions (p q : Measure α) : 0 ≤ total_variation_distance p q :=
  Real.iSup_nonneg fun _ => abs_nonneg _
theorem divergence_symmetric (p q : Measure α) : total_variation_distance p q = total_variation_distance q p :=
  congrArg iSup (funext fun _ => abs_sub_comm _ _)
@[simp] theorem divergence_self_zero (p : Measure α) : total_variation_distance p p = 0 := by
  simp [total_variation_distance]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure
    r]
theorem abs_real_diff_le_total_variation (A : Set α) : |p.real A - q.real A| ≤ total_variation_distance p q :=
  le_ciSup (f := fun B => |p.real B - q.real B|) ⟨1, by
    rintro _ ⟨B, rfl⟩
    exact abs_sub_le_iff.2 ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩⟩ A
theorem total_variation_triangle_inequality : total_variation_distance p r ≤ total_variation_distance p q + total_variation_distance q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_real_diff_le_total_variation p q A)
      (abs_real_diff_le_total_variation q r A))
theorem total_variation_map_leq (f : α → β) : total_variation_distance (p.map f) (q.map f) ≤ total_variation_distance p q :=
  ciSup_le fun B => by
    rw [map_measureReal_apply .of_discrete .of_discrete,
        map_measureReal_apply .of_discrete .of_discrete]
    exact abs_real_diff_le_total_variation p q _
private theorem real_measure_leq_add_total_variation (A : Set α) : p A ≤ q A + ENNReal.ofReal (total_variation_distance p q) := by
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := q), ← ENNReal.ofReal_add measureReal_nonneg
      (divergence_nonneg_measure_minkowski_constructions p q)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(le_abs_self _).trans (abs_real_diff_le_total_variation p q A)])
private theorem prod_real_measure_leq_add_total_variation (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A +
        (total_variation_distance p q + total_variation_distance p' q') := by
  have n := divergence_nonneg_measure_minkowski_constructions p q
  have n' := divergence_nonneg_measure_minkowski_constructions p' q'
  have s1 : p.prod p' A ≤ q.prod p' A + ENNReal.ofReal (total_variation_distance p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => real_measure_leq_add_total_variation p q _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have s2 : q.prod p' A ≤ q.prod q' A + ENNReal.ofReal (total_variation_distance p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => real_measure_leq_add_total_variation p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_measureReal,
    add_comm (ENNReal.ofReal (total_variation_distance p q)), ← add_assoc]
  exact s1.trans (by gcongr)
theorem total_variation_prod_leq_sum [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure
    q'] :
    total_variation_distance (p.prod p') (q.prod q') ≤ total_variation_distance p q + total_variation_distance p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    rw [show A = ⋃ b : β, {a | (a, b) ∈ A} ×ˢ {b} by ext ⟨a, b⟩; simp]
    exact .iUnion fun b => MeasurableSet.of_discrete.prod .of_discrete
  have h1 := prod_real_measure_leq_add_total_variation p q p' q' hA
  have h2 := prod_real_measure_leq_add_total_variation q p q' p' hA
  rw [divergence_symmetric q, divergence_symmetric q'] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem total_variation_pi_leq_sum [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a,
    IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : total_variation_distance (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, total_variation_distance (μ a) (ν a) := by
  classical
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α)
    [∀ a, IsProbabilityMeasure (μ a)] [∀ a, IsProbabilityMeasure (ν a)],
    total_variation_distance (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, total_variation_distance (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ' τ' _ e ih μ ν _ _
    letI := Fintype.ofEquiv τ' e.symm
    rw [← (measurePreserving_piCongrLeft (μ := μ) e).map_eq,
      ← (measurePreserving_piCongrLeft (μ := ν) e).map_eq,
      ← e.sum_comp fun a => total_variation_distance (μ a) (ν a)]
    exact (total_variation_map_leq _ _ _).trans (ih (fun a => μ (e a)) fun a => ν (e a))
  · intro μ ν _ _
    simp [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  · intro σ' _ ih μ ν _ _
    have e : ∀ κ : Option σ' → Measure α, κ = fun o => o.elim (κ none) fun a => κ (some a) :=
      fun κ => funext fun o => by cases o <;> rfl
    conv_lhs => rw [e μ, e ν, ← pi_measure_box.prod_pi_option_elim_eq_pi_option_elim_pi_measure_box_3, ← pi_measure_box.prod_pi_option_elim_eq_pi_option_elim_pi_measure_box_3]
    rw [Fintype.sum_option]
    exact (total_variation_map_leq _ _ _).trans ((total_variation_prod_leq_sum _ _ _ _).trans (add_le_add_right (ih _ _) _))
theorem map_total_variation_leq_disagreement_prob {f g : product_finite_type → α} (hf : Loc f) (hg : Loc g) :
    total_variation_distance (well_typed_assignment.map f) (well_typed_assignment.map g) ≤ well_typed_assignment.real {ω | f ω ≠ g ω} := by
  refine ciSup_le fun A => abs_sub_le_iff.2 ⟨?_, ?_⟩ <;>
    rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_3 hf) .of_discrete,
      map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_3 hg) .of_discrete, sub_le_iff_le_add'] <;>
    exact (measureReal_mono fun ω h => by by_cases e : f ω = g ω <;> simp_all).trans
      (measureReal_union_le _ _)
end conjecture_implies_weak_conjecture

theorem measurable_indexed_local_process {σ : Type} {Z : σ → product_finite_type → ℤ} (h : ∀ α, Loc
    (Z α)) : Measurable fun ω α => Z α ω :=
  measurable_pi_iff.2 fun α => loc_implies_measurable_measure_minkowski_constructions_3 (h α)
theorem prob_disagreement_pi_leq_sum {σ : Type} [Fintype σ] (Z Z' : σ → product_finite_type → ℤ) :
    well_typed_assignment.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, well_typed_assignment.real {ω | Z α ω ≠ Z' α ω} :=
  (measureReal_mono fun ω hω => by simpa [funext_iff] using hω).trans
      (measureReal_iUnion_fintype_le _)
theorem indep_discrete_measurable_space_implies_indep_fun {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : product_finite_type → α} {g : product_finite_type → β}
        (h : Indep f g) :
    ProbabilityTheory.IndepFun f g well_typed_assignment := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_prob_mul h (· ∈ s) (· ∈ t)
  rwa [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
open Classical in
private theorem box_measure_map_eq_pi {τ : Type} [Fintype τ] {w : τ → ℝ} {E : product_finite_type → ∀ β, pi_measure_box.box
    (w β)} (hE : uniform_random_variable E) :
    well_typed_assignment.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => uniform_measure_on_symmetric_interval (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) :=
    measurable_pi_iff.2 fun β => loc_implies_measurable_measure_minkowski_constructions_3 (hE.1.comp fun e => (e β : ℤ))
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [Measure.map_apply hm (measurableSet_singleton x), ← Set.univ_pi_singleton, Measure.pi_pi]
  by_cases hx : ∀ β, x β ∈ pi_measure_box.box (w β)
  · have e := hE.2 fun β => ⟨x β, hx β⟩
    have : (fun ω β => (E ω β : ℤ)) ⁻¹' Set.univ.pi (fun β => {x β}) = {ω | E ω = fun β => ⟨x β,
        hx β⟩} := by
      ext ω; simp [funext_iff, Subtype.ext_iff]
    rw [this, ← ofReal_measureReal]
    simp only [entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x] at e
    rw [e]
    simp [pi_measure_box.uniform_on_box_singleton_pi_measure_box_3, hx, Fintype.card_pi]
    rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨0,
        pi_measure_box.zero_mem_box_pi_measure_box_3 _⟩)),
      ENNReal.ofReal_natCast]
  · push_neg at hx
    obtain ⟨β, hβ⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ β) (by rw [pi_measure_box.uniform_on_box_singleton_pi_measure_box_3, if_neg hβ])]
    exact measure_mono_null (fun ω h => hβ (Set.mem_singleton_iff.1 (h β trivial) ▸
        (E ω β).2)) measure_empty
private theorem existence_of_compatible_box {σ τ : Type} [Fintype σ] [Fintype τ] {Z : product_finite_type → σ → ℤ} (h : Loc Z)
    (w : τ → ℝ) :
    ∃ W : τ → product_finite_type → ℤ, (∀ β, Loc (W β)) ∧ (well_typed_assignment.map (fun ω β => W β ω) = Measure.pi fun β => uniform_measure_on_symmetric_interval
        (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z well_typed_assignment := by
  classical
  haveI : Nonempty (∀ β, pi_measure_box.box (w β)) := ⟨fun β => ⟨0, pi_measure_box.zero_mem_box_pi_measure_box_3 _⟩⟩
  obtain ⟨E, hE, hi⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (∀ β, pi_measure_box.box (w β)) h
  exact ⟨fun β ω => E ω β, fun β => hE.1.comp fun e => (e β : ℤ), box_measure_map_eq_pi hE,
    indep_discrete_measurable_space_implies_indep_fun (hi.mono (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.loc_composed_measurable E fun e β => (e β : ℤ))
      (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self Z))⟩
theorem exists_approximating_function_bounded_by_tv {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : product_finite_type → α}
    (h : Loc f)
    (h' : Loc f') : ∃ g : exists_renaming_subgroup, well_typed_assignment.real {ω | loc_action g f ω ≠ f' ω} ≤ total_variation_distance (well_typed_assignment.map f) (well_typed_assignment.map f') := by
  obtain ⟨I, hI, hI'⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.two_loc_share_finite_set h h'
  obtain ⟨g, -, hg⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.approximate_renaming_dependent hI hI' fun A => by
    have := abs_real_diff_le_total_variation (well_typed_assignment.map f) (well_typed_assignment.map f') A
    rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_3 h) .of_discrete,
      map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_3 h') .of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩
namespace ultrafilter_growth_data
variable {R : ultrafilter_growth_data} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendsto_R_J_atTop : Tendsto R.J (R.U : Filter ℕ) atTop :=
  R.left_kernel_of_one_minus_eps.mono_left R.hU
theorem bounded_seq_converges_along_R_U {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.ultralimit f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (Filter.le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem ultralimit_unique {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.ultralimit f = x :=
  h.limUnder_eq
private theorem ratio_tendsto_bounded {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.S_bound z)) ∧ 0 ≤ R.S_bound z ∧ R.S_bound z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, R.tendsto_R_J_atTop.eventually_gt_atTop 0] with i a b left_kernel_of_one_minus_eps
    exact ⟨div_nonneg a left_kernel_of_one_minus_eps.le, (div_le_iff₀ left_kernel_of_one_minus_eps).2 b⟩
  have hT := R.bounded_seq_converges_along_R_U (C := c) (hb.mono fun i hi => abs_le.2 ⟨by linarith [hi.1, hi.2], hi.2⟩)
  exact ⟨hT, ge_of_tendsto hT (hb.mono fun i => And.left), le_of_tendsto hT
      (hb.mono fun i => And.right)⟩
theorem sequence_growth_bounds.s_nonneg {z} (h : R.sequence_growth_bounds z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun i hi => (sq_nonneg _).trans hi
theorem sequence_growth_bounds.limit_converges_to_c {z} (h : R.sequence_growth_bounds z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝
    (R.S_bound z)) :=
  (R.ratio_tendsto_bounded h.s_nonneg h.2.choose_spec.2).1
theorem sequence_growth_bounds.limit_bounded_by_two {z} (h : R.sequence_growth_bounds z) : 0 ≤ R.S_bound z ∧ R.S_bound z < 2 :=
  have := R.ratio_tendsto_bounded h.s_nonneg h.2.choose_spec.2
  ⟨this.2.1, this.2.2.trans_lt h.2.choose_spec.1⟩
theorem property_from_lower_bound_and_limit {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.log_J_squared i ≤ z i)
    (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.sequence_growth_bounds z ∧ R.S_bound z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, R.ultralimit_unique h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)),
    R.tendsto_R_J_atTop.eventually_gt_atTop 0] with i a left_kernel_of_one_minus_eps
  exact ((div_lt_iff₀ left_kernel_of_one_minus_eps).1 a).le
private theorem subexponential_growth_ultrafilter_limit_independence.subexponential_growth_bound_ultrafilter_limit_independence {u : integer_sequences} (h : R.subexponential_growth_ultrafilter_limit_independence u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, R.tendsto_R_J_atTop.eventually_ge_atTop 0] with i a left_kernel_of_one_minus_eps
  exact a.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) left_kernel_of_one_minus_eps))
theorem subexponential_growth_ultrafilter_limit_independence.log_limit_convergence {u : ℕ → ℕ} (h : R.subexponential_growth_ultrafilter_limit_independence (c_of_sub_eval u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.S_bound fun i => Real.log (u i))) ∧ 0 ≤ R.S_bound fun i => Real.log (u i) := by
  obtain ⟨C, hC, hb⟩ := subexponential_growth_ultrafilter_limit_independence.subexponential_growth_bound_ultrafilter_limit_independence h
  have := R.ratio_tendsto_bounded (z := fun i => Real.log (u i)) (c := C)
    (.of_forall fun i => Real.log_natCast_nonneg _) ?_
  · exact ⟨this.1, this.2.1⟩
  filter_upwards [hb, R.tendsto_R_J_atTop.eventually_ge_atTop 0] with i hi left_kernel_of_one_minus_eps
  rcases Nat.eq_zero_or_pos (u i) with h0 | h0
  · simp [h0, mul_nonneg hC left_kernel_of_one_minus_eps]
  · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
    simpa [c_of_sub_eval] using hi
theorem subexponential_growth_ultrafilter_limit_independence.add {u v : integer_sequences} (h : R.subexponential_growth_ultrafilter_limit_independence u) (h' : R.subexponential_growth_ultrafilter_limit_independence v) : R.subexponential_growth_ultrafilter_limit_independence (u + v) := by
  obtain ⟨C, hC, hu⟩ := subexponential_growth_ultrafilter_limit_independence.subexponential_growth_bound_ultrafilter_limit_independence h
  obtain ⟨C', hC', boolean_component_weight⟩ := subexponential_growth_ultrafilter_limit_independence.subexponential_growth_bound_ultrafilter_limit_independence h'
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hu, boolean_component_weight, R.tendsto_R_J_atTop.eventually_ge_atTop 1] with i a b left_kernel_of_one_minus_eps
  rw [add_mul _ 1, one_mul, Real.exp_add]
  simp only [Pi.add_apply, Int.cast_add]
  linarith [abs_add_le (u i : ℝ) (v i), Real.exp_le_exp.2 (show C * R.J i ≤
      (C + C') * R.J i by nlinarith),
    Real.exp_le_exp.2 (show C' * R.J i ≤ (C + C') * R.J i by nlinarith),
    mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp (R.J i) by linarith [Real.add_one_le_exp (R.J i)])
      (Real.exp_pos ((C + C') * R.J i)).le]
theorem subexponential_growth_ultrafilter_limit_independence.mul {u v : integer_sequences} (h : R.subexponential_growth_ultrafilter_limit_independence u) (h' : R.subexponential_growth_ultrafilter_limit_independence v) : R.subexponential_growth_ultrafilter_limit_independence (u * v) := by
  obtain ⟨C, hu⟩ := h
  obtain ⟨C', boolean_component_weight⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [hu, boolean_component_weight] with i a b
  simp only [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul a b (abs_nonneg _) (Real.exp_pos _).le
theorem subexponential_growth_ultrafilter_limit_independence.tag_negate {u : integer_sequences} (h : R.subexponential_growth_ultrafilter_limit_independence u) : R.subexponential_growth_ultrafilter_limit_independence (-u) := by
  simpa [ultrafilter_growth_data.subexponential_growth_ultrafilter_limit_independence] using h
theorem constant_is_subexponential (c : ℤ) : R.subexponential_growth_ultrafilter_limit_independence fun _ => c := by
  refine ⟨|(c : ℝ)|, ?_⟩
  filter_upwards [R.tendsto_R_J_atTop.eventually_ge_atTop 1] with i left_kernel_of_one_minus_eps
  nlinarith [Real.add_one_le_exp (|(c : ℝ)| * R.J i), abs_nonneg (c : ℝ)]

theorem zero_is_small : R.negligible_vs_inverse_J fun _ => 0 :=
  isBigO_zero _ _
theorem negligible_vs_inverse_J.add {δ δ' : ℕ → ℝ} (h : R.negligible_vs_inverse_J δ) (h' : R.negligible_vs_inverse_J δ') : R.negligible_vs_inverse_J fun i => δ i + δ' i :=
  IsBigO.add h h'
theorem negligible_vs_inverse_J.small_scalar_mul {δ : ℕ → ℝ} (h : R.negligible_vs_inverse_J δ) (c : ℝ) : R.negligible_vs_inverse_J fun i => c * δ i :=
  h.const_mul_left c
theorem negligible_vs_inverse_J.marginalize {δ : σ → ℕ → ℝ} (h : ∀ α, R.negligible_vs_inverse_J (δ α)) : R.negligible_vs_inverse_J fun i => ∑ α, δ α i :=
  (IsBigO.sum fun α _ => h α).congr_left fun i => Finset.sum_apply i _ _
theorem negligible_vs_inverse_J.mono' {δ δ' : ℕ → ℝ} (h : R.negligible_vs_inverse_J δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.negligible_vs_inverse_J δ :=
  (IsBigO.of_bound 1 (by
    filter_upwards [h0, hle] with i a b
    rw [Real.norm_of_nonneg a, Real.norm_of_nonneg (a.trans b)]
    linarith)).trans h
theorem negligible_vs_inverse_J.mono {δ δ' : ℕ → ℝ} (h : R.negligible_vs_inverse_J δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i,
    δ i ≤ δ' i) : R.negligible_vs_inverse_J δ :=
  h.mono' (.of_forall h0) (.of_forall hle)
theorem negligible_vs_inverse_J.congr' {δ δ' : ℕ → ℝ} (h : R.negligible_vs_inverse_J δ) (e : ∀ᶠ i in (R.U : Filter ℕ),
    δ i = δ' i) : R.negligible_vs_inverse_J δ' :=
  IsBigO.congr' h e .rfl

theorem disagreement_measure_negligible.norm_self_le (Z : indexed_integer_family_abbrev) : R.disagreement_measure_negligible Z Z := by
  unfold ultrafilter_growth_data.disagreement_measure_negligible
  simpa using R.zero_is_small
theorem disagreement_measure_negligible.symm {Z Z'} (h : R.disagreement_measure_negligible Z Z') : R.disagreement_measure_negligible Z' Z :=
  negligible_vs_inverse_J.congr' h (.of_forall fun i => congrArg well_typed_assignment.real (Set.ext fun _ => ne_comm))
theorem disagreement_measure_negligible.comp {Z Z' : σ → indexed_integer_family_abbrev} (h : ∀ α, R.disagreement_measure_negligible (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.disagreement_measure_negligible (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (negligible_vs_inverse_J.marginalize (δ := fun α i => well_typed_assignment.real {ω | Z α i ω ≠ Z' α i ω}) h).mono (fun i => measureReal_nonneg)
    fun i =>
    (prob_disagreement_pi_leq_sum (fun α => Z α i) fun α => Z' α i).trans' (measureReal_mono fun ω hω e => hω
        (congrArg (f i) e))

theorem vector_disagreement_negligible.symm {Z Z' : σ → indexed_integer_family_abbrev} (h : R.vector_disagreement_negligible Z Z') : R.vector_disagreement_negligible Z' Z :=
  negligible_vs_inverse_J.congr' h (.of_forall fun i => divergence_symmetric _ _)
theorem of_ultrafilter_limit_independence {Z Z' : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.disagreement_measure_negligible (Z α) (Z' α)) : R.vector_disagreement_negligible Z Z' :=
  (negligible_vs_inverse_J.marginalize h).mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i =>
    (map_total_variation_leq_disagreement_prob (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.iInf_mem_x (l · i)) (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.iInf_mem_x (l' · i))).trans
        (prob_disagreement_pi_leq_sum _ _)
theorem smul_ultrafilter_limit_independence_4 {Z : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i)) (g : ideal_saturation_main_theorems) : R.vector_disagreement_negligible
    (fun α => g • Z α) Z := by
  refine zero_is_small.congr' (.of_forall fun i => ?_)
  have e : (well_typed_assignment.map fun ω α => (g • Z α) i ω) = well_typed_assignment.map fun ω α => Z α i ω := by
    conv_rhs => rw [← measure_invariant_under_group (g i)⁻¹]
    rw [Measure.map_map (measurable_indexed_local_process (l · i)) (group_action_measurable _)]
    rfl
  simp only [e, divergence_self_zero]

theorem indexed_family_independence.transfer_ultrafilter_limit_independence {Z Z' : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.vector_disagreement_negligible Z Z') : R.indexed_family_independence Z' z :=
  ⟨l', h.2.1, (negligible_vs_inverse_J.add hl.symm h.2.2).mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => total_variation_triangle_inequality _ _ _⟩
theorem indexed_family_independence.unique_ultrafilter_limit_independence {Z Z' : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z)
    (h' : R.indexed_family_independence Z' z) : R.vector_disagreement_negligible Z Z' :=
  (negligible_vs_inverse_J.add h.2.2 h'.2.2).mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i =>
    (total_variation_triangle_inequality _ (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α i)) _).trans (by rw [divergence_symmetric (Measure.pi _)])
theorem indexed_family_independence.smul {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (g : ideal_saturation_main_theorems) : R.indexed_family_independence
    (fun α => g • Z α) z :=
  h.transfer_ultrafilter_limit_independence (fun α i => (h.1 α i).loc_action (g i)) (smul_ultrafilter_limit_independence_4 h.1 g).symm
theorem indexed_family_independence.distribution {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.negligible_vs_inverse_J fun i => total_variation_distance (well_typed_assignment.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => uniform_measure_on_symmetric_interval
        (z α i)).map (F i)) :=
  h.2.2.mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => by
    have e : well_typed_assignment.map (fun ω => F i fun α => Z α i ω) = (well_typed_assignment.map fun ω α => Z α i ω).map (F i) :=
      (Measure.map_map .of_discrete (measurable_indexed_local_process (h.1 · i))).symm
    rw [e]
    exact total_variation_map_leq _ _ _
theorem indexed_family_independence.comp {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (e : τ ↪ σ) : R.indexed_family_independence (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), h.2.2.mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => by
    have := total_variation_map_leq (well_typed_assignment.map fun ω α => Z α i ω) (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α i)) fun x b => x
        (e b)
    rwa [pi_measure_box.pi_measure_map_embedding_pi_measure_box_3, Measure.map_map .of_discrete (measurable_indexed_local_process
        (h.1 · i))] at this⟩
theorem indexed_family_independence.proj_ultrafilter_limit_independence {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (α : σ) : R.equidistribution_bound_probabilistic_independence_bounds (Z α) (z α) :=
  h.comp ⟨fun _ => α, fun _ _ _ => rfl⟩
theorem equidistribution_bound_probabilistic_independence_bounds.implies_ultrafilter_limit_independence {Z z} (h : R.equidistribution_bound_probabilistic_independence_bounds Z z) : R.negligible_vs_inverse_J fun i => total_variation_distance (well_typed_assignment.map (Z i)) (uniform_measure_on_symmetric_interval
    (z i)) :=
  h.2.2.mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => by
    have := total_variation_map_leq (well_typed_assignment.map fun ω (_ : Unit) => Z i ω) (Measure.pi fun _ : Unit => uniform_measure_on_symmetric_interval
        (z i)) fun x => x ()
    rwa [pi_measure_box.pi_unit_map_eq, Measure.map_map .of_discrete (measurable_indexed_local_process
        (Z := fun _ : Unit => Z i) fun _ => h.1 () i)] at this
theorem indep_pi_cong_ae {Z : indexed_integer_family_abbrev} {z} (l : ∀ i, Loc (Z i)) (hz : R.sequence_growth_bounds z)
    (h : R.negligible_vs_inverse_J fun i => total_variation_distance (well_typed_assignment.map (Z i)) (uniform_measure_on_symmetric_interval (z i))) : R.equidistribution_bound_probabilistic_independence_bounds Z z :=
  ⟨fun _ => l, fun _ => hz, h.mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => by
    have := total_variation_map_leq (well_typed_assignment.map (Z i)) (uniform_measure_on_symmetric_interval (z i)) fun x (_ : Unit) => x
    rwa [Measure.map_map .of_discrete (loc_implies_measurable_measure_minkowski_constructions_3 (l i)), pi_measure_box.map_unit_eq_pi_unit] at this⟩
theorem equidistribution_bound_probabilistic_independence_bounds.congr_ae_exp {Z z} (h : R.equidistribution_bound_probabilistic_independence_bounds Z z) : R.morphism_structure Z fun i => Real.exp (z i) :=
  h.implies_ultrafilter_limit_independence.mono (fun i => measureReal_nonneg) fun i => by
    have := (le_abs_self _).trans (abs_real_diff_le_total_variation (well_typed_assignment.map (Z i)) (uniform_measure_on_symmetric_interval (z i)) {x | Real.exp
        (z i) < |(x : ℝ)|})
    rwa [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_3 (h.1 () i)) .of_discrete, measureReal_def (uniform_measure_on_symmetric_interval _),
      pi_measure_box.uniform_on_box_large_values_zero, ENNReal.toReal_zero, sub_zero] at this

theorem indexed_family_independence.indep_of_indep_compl {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.joint_independence (Z α) (Z ∘ e) :=
  (((h.distribution fun _ x => (x α, fun b => x (e b))).add (h.distribution fun _ x => x α)).add
    (h.distribution fun _ x b => x (e b))).mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => by
    simp only [pi_measure_box.pi_measure_split_coordinate _ α e he]
    exact (total_variation_triangle_inequality _ (((Measure.pi fun α => uniform_measure_on_symmetric_interval (z α i)).map fun x => x α).prod
      ((Measure.pi fun α => uniform_measure_on_symmetric_interval (z α i)).map fun x b => x (e b))) _).trans ((add_le_add_right
      ((total_variation_prod_leq_sum _ _ _ _).trans_eq (congrArg₂ (· + ·) (divergence_symmetric _ _) (divergence_symmetric _ _))) _).trans_eq
      (add_assoc _ _ _).symm)
theorem joint_independence.comp {Z : indexed_integer_family_abbrev} {V : σ → indexed_integer_family_abbrev} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : R.joint_independence Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.joint_independence Z fun β i ω => f β i fun α => V α i ω :=
  h.mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => by
    have range_e_mulvec_iff_fixed := measurable_indexed_local_process (l' · i)
    have := total_variation_map_leq (well_typed_assignment.map fun ω => (Z i ω, fun α => V α i ω))
      ((well_typed_assignment.map (Z i)).prod (well_typed_assignment.map fun ω α => V α i ω)) (Prod.map id fun v β => f β i v)
    rwa [Measure.map_map .of_discrete ((loc_implies_measurable_measure_minkowski_constructions_3 (l i)).prodMk range_e_mulvec_iff_fixed),
      ← Measure.map_prod_map _ _ measurable_id .of_discrete, Measure.map_id,
      Measure.map_map .of_discrete range_e_mulvec_iff_fixed] at this
theorem indep_of_indep_fun {Z : indexed_integer_family_abbrev} {V : σ → indexed_integer_family_abbrev} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) well_typed_assignment) : R.joint_independence Z V :=
  zero_is_small.congr' (.of_forall fun i => by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (loc_implies_measurable_measure_minkowski_constructions_3 (l i)).aemeasurable
      (measurable_indexed_local_process (l' · i)).aemeasurable).1 (h i), divergence_self_zero])
theorem indexed_family_independence.option {V : σ → indexed_integer_family_abbrev} {v} (h : R.indexed_family_independence V v) {Z z} (one_point_weighted_sum_probabilistic_independence_bounds : R.equidistribution_bound_probabilistic_independence_bounds Z z)
    (hi : R.joint_independence Z V) :
    R.indexed_family_independence (fun o : Option σ => o.elim Z V) fun o => o.elim z v :=
  ⟨fun o => o.rec (one_point_weighted_sum_probabilistic_independence_bounds.1 ()) h.1, fun o => o.rec (one_point_weighted_sum_probabilistic_independence_bounds.2.1 ()) h.2.1,
    ((negligible_vs_inverse_J.add hi one_point_weighted_sum_probabilistic_independence_bounds.implies_ultrafilter_limit_independence).add h.2.2).mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => by
    have mp := (loc_implies_measurable_measure_minkowski_constructions_3 (one_point_weighted_sum_probabilistic_independence_bounds.1 () i)).prodMk (measurable_indexed_local_process (h.1 · i))
    have := total_variation_map_leq (well_typed_assignment.map fun ω => (Z i ω, fun α => V α i ω))
      ((uniform_measure_on_symmetric_interval (z i)).prod (Measure.pi fun α => uniform_measure_on_symmetric_interval (v α i))) fun c
          (o : Option σ) => o.elim c.1 c.2
    rw [pi_measure_box.prod_pi_option_elim_eq_pi_option_elim_pi_measure_box_3, Measure.map_map .of_discrete mp] at this
    refine le_trans (le_of_eq ?_) (this.trans ((total_variation_triangle_inequality _ ((well_typed_assignment.map (Z i)).prod
      (well_typed_assignment.map fun ω α => V α i ω)) _).trans ?_))
    · congr 2
      · funext ω o; cases o <;> rfl
      · funext o; cases o <;> rfl
    · exact (add_le_add_right (total_variation_prod_leq_sum _ _ _ _) _).trans_eq (add_assoc _ _ _).symm⟩

theorem exists_smul_equiv {Z Z' : σ → indexed_integer_family_abbrev} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.vector_disagreement_negligible Z Z') : ∃ g : ideal_saturation_main_theorems, ∀ α, R.disagreement_measure_negligible (g • Z α) (Z' α) := by
  choose g hg using fun i => exists_approximating_function_bounded_by_tv (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.iInf_mem_x (h · i)) (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.iInf_mem_x
      (h' · i))
  exact ⟨g, fun α => negligible_vs_inverse_J.mono hl (fun i => measureReal_nonneg) fun i =>
    (hg i).trans' (measureReal_mono fun ω hω e => hω (congrFun e α))⟩
private theorem exists_indep_family_with_pi_dist {Z : σ → indexed_integer_family_abbrev} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β,
    R.sequence_growth_bounds (w β)) :
    ∃ W : τ → indexed_integer_family_abbrev, R.indexed_family_independence W w ∧ (∀ i, well_typed_assignment.map (fun ω β => W β i ω) = Measure.pi fun β => uniform_measure_on_symmetric_interval
        (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) well_typed_assignment := by
  choose W hl hm hi using fun i => existence_of_compatible_box (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.iInf_mem_x (h · i)) fun β => w β i
  exact ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, zero_is_small.congr' (.of_forall fun i => by
    simp only [hm i, divergence_self_zero])⟩, hm, hi⟩
theorem entropy_dual_neg {Z : σ → indexed_integer_family_abbrev} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.sequence_growth_bounds w) :
    ∃ W : indexed_integer_family_abbrev, R.equidistribution_bound_probabilistic_independence_bounds W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) well_typed_assignment := by
  obtain ⟨W, hW, -, hi⟩ := exists_indep_family_with_pi_dist (τ := Unit) h fun _ => hw
  exact ⟨W (), hW, fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem exists_indep_family_sum_elim {Z : σ → indexed_integer_family_abbrev} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.sequence_growth_bounds
    (w β)) :
    ∃ W : τ → indexed_integer_family_abbrev, R.indexed_family_independence W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) well_typed_assignment) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.indexed_family_independence (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.indexed_family_independence (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hm, hi⟩ := exists_indep_family_with_pi_dist h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨fun a => a.rec hY.1 hW.1, fun a => a.rec hY.2.1 hW.2.1,
    hY.2.2.mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => ?_⟩⟩
  have mF : Measurable fun (v : σ → ℤ) γ => f γ i v := .of_discrete
  have def_height_bounds_and_constructions_5 : Measurable fun ω γ => f γ i fun α => Z α i ω := mF.comp (measurable_indexed_local_process (h · i))
  have threshold_max_approximation_framework := measurable_indexed_local_process (hW.1 · i)
  have := total_variation_map_leq (well_typed_assignment.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => uniform_measure_on_symmetric_interval (y γ i)).prod (Measure.pi fun β => uniform_measure_on_symmetric_interval
        (w β i))) fun c x => Sum.elim c.1 c.2 x
  rw [pi_measure_box.pi_prod_sum_elim_eq_pi_sum_elim_pi_measure_box_3, Measure.map_map .of_discrete (def_height_bounds_and_constructions_5.prodMk threshold_max_approximation_framework),
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map def_height_bounds_and_constructions_5.aemeasurable threshold_max_approximation_framework.aemeasurable).1
      ((hi i).symm.comp mF measurable_id), hm i] at this
  refine le_trans (le_of_eq ?_) (this.trans ((total_variation_prod_leq_sum _ _ _ _).trans_eq (by simp)))
  congr 2
  · funext ω x; cases x <;> rfl
  · funext x; cases x <;> rfl
private def subgroup_of_fixing_elements (I : Finset pair_index_type_entropy_decomposition_determinant) : Subgroup exists_renaming_subgroup where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem simultaneously_diagonalizable.indexed_set_is_subgroup {ι : Type} {H : ι → Set ideal_saturation_main_theorems} (h : simultaneously_diagonalizable H) (a : ι) :
    ∃ K : Subgroup ideal_saturation_main_theorems, (K : Set ideal_saturation_main_theorems) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  exact ⟨Subgroup.pi Set.univ fun i => (subgroup_of_fixing_elements (I a i)).comap (MulAut.conj (g i)⁻¹).toMonoidHom,
      by
    rw [hH a]; ext k; simp [Subgroup.mem_pi, subgroup_of_fixing_elements]; exact Iff.rfl⟩
end ultrafilter_growth_data

end entropy_decomposition_determinant.measure_minkowski_constructions
