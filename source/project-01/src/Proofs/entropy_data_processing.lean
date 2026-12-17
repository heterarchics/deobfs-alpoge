module

public import Proofs.uniform_measure_variation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds
open ultrafilter_growth_data

theorem bigO_transitivity_via_nonneg {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g :=
  (IsBigO.of_bound' (h.mono fun i hi => by
    rw [Real.norm_of_nonneg (h0 i)]; exact hi.trans (le_abs_self _))).trans ha

variable {R : ultrafilter_growth_data} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem constant_over_J_is_negligible (C : ℝ) : R.negligible_vs_inverse_J fun i => C / R.J i := by
  simpa only [mul_one_div, negligible_vs_inverse_J] using (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C

theorem J_eventually_positive : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i := ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0

theorem ratio_2u_over_exp_is_negligible {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.negligible_vs_inverse_J fun i => 2 * u i / Real.exp (z i) := by
  refine bigO_transitivity_via_nonneg (constant_over_J_is_negligible 2) (fun i => by positivity) ?_
  filter_upwards [hu, J_eventually_positive] with i h left_kernel_of_one_minus_eps
  rw [div_le_div_iff₀ (Real.exp_pos _) left_kernel_of_one_minus_eps]
  linarith

theorem map_composition_discrete_entropy_asymptotic_bounds_2 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : product_finite_type → α}
    (l : Loc Z) (f : α → β) : (homogeneous_prime_annihilator.map Z).map f = homogeneous_prime_annihilator.map fun ω => f (Z ω) :=
  Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_2 l)

theorem data_processing_inequality_discrete {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : product_finite_type → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => f (Z ω)) (p.map f) ≤ commute_with_ring_hom (homogeneous_prime_annihilator.map Z) p := by
  rw [← map_composition_discrete_entropy_asymptotic_bounds_2 l]
  exact total_variation_map_le _ _ _

theorem entropy_invariance_under_unit_map {Z : product_finite_type → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = commute_with_ring_hom (homogeneous_prime_annihilator.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  refine le_antisymm ?_ ?_
  · have h := data_processing_inequality_discrete l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rwa [e.symm.map_eq] at h
  · have h := data_processing_inequality_discrete (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rwa [e.map_eq] at h

theorem equivalence_loc_and_distribution_bound {Z : indexed_integer_family_abbrev} {z} : R.distribution_approximation Z z ↔
    (∀ i, Loc (Z i)) ∧ R.sequence_growth_bounds z ∧ R.negligible_vs_inverse_J fun i => commute_with_ring_hom (homogeneous_prime_annihilator.map (Z i)) (eventually_height_and_prime_bounds_3 (z i)) := by
  constructor
  · rintro ⟨l, hz, h⟩
    exact ⟨l (), hz (), by simpa only [entropy_invariance_under_unit_map (l () _)] using h⟩
  · rintro ⟨l, hz, h⟩
    exact ⟨fun _ => l, fun _ => hz, by simpa only [entropy_invariance_under_unit_map (l _)] using h⟩

def joint_entropy_with_auxiliary (R : ultrafilter_growth_data) (Z : indexed_integer_family_abbrev) (z : ℕ → ℝ) (V : τ → indexed_integer_family_abbrev) : Prop :=
  R.negligible_vs_inverse_J fun i => commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => (Z i ω, fun β => V β i ω)) ((eventually_height_and_prime_bounds_3 (z i)).prod (homogeneous_prime_annihilator.map fun ω β => V β i ω))

theorem r_and_indep_implies_joint_entropy {Z : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (h : R.distribution_approximation Z z) (hi : R.joint_independence Z V) : joint_entropy_with_auxiliary R Z z V := by
  refine bigO_transitivity_via_nonneg (hi.add (equivalence_loc_and_distribution_bound.1 h).2.2) (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)
  refine (total_variation_triangle _ ((homogeneous_prime_annihilator.map (Z i)).prod (homogeneous_prime_annihilator.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  simpa using total_variation_prod_le_add (homogeneous_prime_annihilator.map (Z i)) (eventually_height_and_prime_bounds_3 (z i)) (homogeneous_prime_annihilator.map fun ω β => V β i ω) (homogeneous_prime_annihilator.map fun ω β => V β i ω)

theorem joint_entropy_with_auxiliary.joint_entropy_implies_r_and_indep {Z : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (h : joint_entropy_with_auxiliary R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.sequence_growth_bounds z) : R.distribution_approximation Z z ∧ R.joint_independence Z V := by
  have h₁ : R.negligible_vs_inverse_J fun i => commute_with_ring_hom (homogeneous_prime_annihilator.map (Z i)) (eventually_height_and_prime_bounds_3 (z i)) := by
    refine bigO_transitivity_via_nonneg h (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)
    have := data_processing_inequality_discrete ((l i).computable_pair_computable_function_closure_5_2 (probabilistic_independence_bounds.Loc.Sub_prod fun β => l' β i)) Prod.fst
      ((eventually_height_and_prime_bounds_3 (z i)).prod (homogeneous_prime_annihilator.map fun ω β => V β i ω))
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
  refine ⟨equivalence_loc_and_distribution_bound.2 ⟨l, hz, h₁⟩,
    bigO_transitivity_via_nonneg (IsBigO.add h h₁) (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)⟩
  refine (total_variation_triangle _ ((eventually_height_and_prime_bounds_3 (z i)).prod (homogeneous_prime_annihilator.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  rw [total_variation_symm (homogeneous_prime_annihilator.map (Z i))]
  simpa using total_variation_prod_le_add (eventually_height_and_prime_bounds_3 (z i)) (homogeneous_prime_annihilator.map (Z i)) (homogeneous_prime_annihilator.map fun ω β => V β i ω) (homogeneous_prime_annihilator.map fun ω β => V β i ω)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem entropy_shift_bound {Z : product_finite_type → ℤ} {V : product_finite_type → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => (Z ω + f (V ω), V ω)) ((eventually_height_and_prime_bounds_3 z).prod (homogeneous_prime_annihilator.map V)) ≤
      commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => (Z ω, V ω)) ((eventually_height_and_prime_bounds_3 z).prod (homogeneous_prime_annihilator.map V)) +
        (2 * |N| / Real.exp z + homogeneous_prime_annihilator.real {ω | N < |(f (V ω) : ℝ)|}) := by
  refine (total_variation_triangle _ _ _).trans (add_le_add
    (data_processing_inequality_discrete (l.computable_pair_computable_function_closure_5_2 l') (fun c => (c.1 + f c.2, c.2)) ((eventually_height_and_prime_bounds_3 z).prod (homogeneous_prime_annihilator.map V))) ?_)
  refine (total_variation_prod_map_bound (eventually_height_and_prime_bounds_3 z) (eventually_height_and_prime_bounds_3 z) (homogeneous_prime_annihilator.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
    (ε := 2 * |N| / Real.exp z) (by positivity) fun v ratio_le_sum_cross => ?_).trans ?_
  · refine (kl_shift_bound z (f v)).trans ?_
    have hN : |(f v : ℝ)| ≤ |N| := (not_lt.1 ratio_le_sum_cross).trans (le_abs_self _)
    gcongr
  · rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 l') MeasurableSet.of_discrete]
    rfl

theorem entropy_map_bound {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : product_finite_type → α} {V : product_finite_type → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => (f (Z ω), V ω)) (p'.prod (homogeneous_prime_annihilator.map V)) ≤
      commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => (Z ω, V ω)) (p.prod (homogeneous_prime_annihilator.map V)) + commute_with_ring_hom (p.map f) p' := by
  refine (total_variation_triangle _ _ _).trans (add_le_add (data_processing_inequality_discrete (l.computable_pair_computable_function_closure_5_2 l') (Prod.map f id) (p.prod (homogeneous_prime_annihilator.map V))) ?_)
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using total_variation_prod_le_add (p.map f) p' (homogeneous_prime_annihilator.map V) (homogeneous_prime_annihilator.map V)

theorem entropy_div_mod_bound {W X : product_finite_type → ℤ} {V : product_finite_type → β} (lift_p_exists : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) homogeneous_prime_annihilator) :
    commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((product_measure_def x Q).prod (homogeneous_prime_annihilator.map V)) ≤
      (commute_with_ring_hom (homogeneous_prime_annihilator.map W) (eventually_height_and_prime_bounds_3 x) + 2 * Q / Real.exp x) +
        (commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => (X ω, V ω)) ((eventually_height_and_prime_bounds_3 x).prod (homogeneous_prime_annihilator.map V)) + 2 * Q / Real.exp x) := by
  have := uniform_on_integer_interval_is_probability (u := Q) (by exact_mod_cast hQ)
  have h_lift_p_exists : Loc fun ω => W ω / (Q : ℤ) := lift_p_exists.comp (· / (Q : ℤ))
  have l_g_plus_one_le_x : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).computable_pair_computable_function_closure_5_2 l'
  have hi' : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) homogeneous_prime_annihilator :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h₁ := data_processing_inequality_discrete (h_lift_p_exists.computable_pair_computable_function_closure_5_2 l_g_plus_one_le_x) MeasurableEquiv.prodAssoc.symm
    ((eventually_height_and_prime_bounds_3 (x - Real.log Q)).prod ((uniform_on_integer_interval Q).prod (homogeneous_prime_annihilator.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h₁
  refine le_trans h₁ ?_
  rw [show homogeneous_prime_annihilator.map (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 _ _) = _ from hi'.map_prod_eq_prod_map_map (loc_implies_measurable_measure_minkowski_constructions_2 h_lift_p_exists).aemeasurable
    (loc_implies_measurable_measure_minkowski_constructions_2 l_g_plus_one_le_x).aemeasurable]
  refine (total_variation_prod_le_add _ _ _ _).trans (add_le_add ?_ ?_)
  · exact (total_variation_triangle _ _ _).trans (add_le_add (data_processing_inequality_discrete lift_p_exists (· / (Q : ℤ)) _) (kl_quotient_projection_bound x hQ))
  · exact (entropy_map_bound l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (kl_remainder_projection_bound x hQ))
end Index

theorem pair_entropy_from_individual {X Y : indexed_integer_family_abbrev} {x y} (hX : R.distribution_approximation X x) (hY : R.distribution_approximation Y y) (h : R.joint_independence X fun _ : Unit => Y) :
    R.indexed_family_independence ![X, Y] ![x, y] := by
  have := (indexed_family_independence.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds
