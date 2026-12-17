import Proofs.approximation_framework
import Proofs.independent_family_props

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds

theorem depends_on_union_biUnion {ρ : Type} {Z : ρ → integer_valued_function} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : ∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (fun ω α => Z α ω) (I : Set pair_index_type_entropy_decomposition_determinant) := by
  intro x y hxy
  exact funext fun α => h α hxy

theorem map_prod_of_disjoint_dependence_encoding_approximation_entropy_2 {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ] [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : saturation_set → Γ} {g : saturation_set → Δ} {I I' : Finset pair_index_type_entropy_decomposition_determinant}
    (hf : DependsOn f (I : Set pair_index_type_entropy_decomposition_determinant)) (hg : DependsOn g (I' : Set pair_index_type_entropy_decomposition_determinant)) (hd : Disjoint I I') :
    e7_structure.map (fun ω => (f ω, g ω)) = (e7_structure.map f).prod (e7_structure.map g) :=
  (indep_discrete_measurable_space_implies_indep_fun (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_of_disjoint_index_sets hf hg hd)).map_prod_eq_prod_map_map
    (loc_implies_measurable_measure_minkowski_constructions_3 ⟨I, hf⟩).aemeasurable (loc_implies_measurable_measure_minkowski_constructions_3 ⟨I', hg⟩).aemeasurable

theorem entropy_bound_with_locality {σ τ : Type} [Fintype σ] [Fintype τ] (is_admissible_algebraic_number : saturation_set → σ → ℤ) (tau_membership_condition filtration_index_type : saturation_set → τ → ℤ) (w N : τ → ℝ)
    (zmod_q_independence : Loc is_admissible_algebraic_number) (box_nat : Loc tau_membership_condition) (pairwise_condition : Loc filtration_index_type) (hN : ∀ β, 0 ≤ N β)
    (hind : e7_structure.map (fun ω => (filtration_index_type ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))) =
      (Measure.pi fun β => uniform_measure_on_symmetric_interval (w β)).prod (e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))) :
    trace_sequence (e7_structure.map fun ω => (filtration_index_type ω + tau_membership_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω)))
                    ((Measure.pi fun β => uniform_measure_on_symmetric_interval (w β)).prod (e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + e7_structure.real {ω | ∃ β, N β < |(tau_membership_condition ω β : ℝ)|} := by
  have lambda_slope : Loc fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω) := zmod_q_independence.pair_height_add box_nat
  have h_shifted_pair : Loc fun ω => (filtration_index_type ω, (is_admissible_algebraic_number ω, tau_membership_condition ω)) := pairwise_condition.pair_height_add lambda_slope
  have hm : (e7_structure.map fun ω => (filtration_index_type ω + tau_membership_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))) =
      ((Measure.pi fun β => uniform_measure_on_symmetric_interval (w β)).prod (e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_3 h_shifted_pair)]
    rfl
  have ht_result : (e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      e7_structure.real {ω | ∃ β, N β < |(tau_membership_condition ω β : ℝ)|} := by
    rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_3 lambda_slope) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← ht_result]
  refine prod_map_swap_bound (Measure.pi fun β => uniform_measure_on_symmetric_interval (w β)) (Measure.pi fun β => uniform_measure_on_symmetric_interval (w β))
    (e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v boolean_component_weight => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => boolean_component_weight ⟨β, h⟩
  have e : (Measure.pi fun β => uniform_measure_on_symmetric_interval (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (uniform_measure_on_symmetric_interval (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (total_variation_pi_leq_sum _ _).trans (Finset.sum_le_sum fun β _ => (transport_shift_bound_measure_minkowski_constructions (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β

theorem entropy_bound_via_sum_elim {σ τ : Type} [Fintype σ] [Fintype τ] (is_admissible_algebraic_number : saturation_set → σ → ℤ) (tau_membership_condition filtration_index_type : saturation_set → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (zmod_q_independence : Loc is_admissible_algebraic_number) (box_nat : Loc tau_membership_condition) (pairwise_condition : Loc filtration_index_type) (hN : ∀ β, 0 ≤ N β)
    (hind : e7_structure.map (fun ω => (filtration_index_type ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))) =
      (Measure.pi fun β => uniform_measure_on_symmetric_interval (w β)).prod (e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)))
    (hc : trace_sequence (e7_structure.map is_admissible_algebraic_number) (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α)) ≤ π)
    (ht_result : e7_structure.real {ω | ∃ β, N β < |(tau_membership_condition ω β : ℝ)|} ≤ π') :
    trace_sequence (e7_structure.map fun ω i => Sum.elim (is_admissible_algebraic_number ω) (filtration_index_type ω + tau_membership_condition ω) i) (Measure.pi fun i => uniform_measure_on_symmetric_interval (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have lambda_slope : Loc fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω) := zmod_q_independence.pair_height_add box_nat
  have phi_one_is_lift : Loc fun ω => (filtration_index_type ω + tau_membership_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω)) := (pairwise_condition.pair_height_add lambda_slope).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => uniform_measure_on_symmetric_interval (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := entropy_bound_with_locality is_admissible_algebraic_number tau_membership_condition filtration_index_type w N zmod_q_independence box_nat pairwise_condition hN hind
  have h2 := total_variation_map_leq (e7_structure.map fun ω => (filtration_index_type ω + tau_membership_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))) (P.prod (e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))) g
  have e1 : (e7_structure.map fun ω => (filtration_index_type ω + tau_membership_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))).map g =
      e7_structure.map fun ω i => Sum.elim (is_admissible_algebraic_number ω) (filtration_index_type ω + tau_membership_condition ω) i := by
    rw [Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_3 phi_one_is_lift)]
    rfl
  have e2 : (P.prod (e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))).map g = ((e7_structure.map is_admissible_algebraic_number).prod P).map h := by
    calc (P.prod (e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))).map g
        = ((P.prod (e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((e7_structure.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((e7_structure.map is_admissible_algebraic_number).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (loc_implies_measurable_measure_minkowski_constructions_3 lambda_slope)]
          rfl
  have g_inverse_lipschitz : Measure.pi (fun i => uniform_measure_on_symmetric_interval (Sum.elim z w i)) = ((Measure.pi fun α => uniform_measure_on_symmetric_interval (z α)).prod P).map h := by
    rw [hh, hP, pi_measure_box.pi_prod_sum_elim_eq_pi_sum_elim_pi_measure_box_3]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := total_variation_map_leq ((e7_structure.map is_admissible_algebraic_number).prod P) ((Measure.pi fun α => uniform_measure_on_symmetric_interval (z α)).prod P) h
  have h4 := total_variation_prod_leq_sum (e7_structure.map is_admissible_algebraic_number) (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α)) P P
  rw [divergence_self_zero, add_zero] at h4
  rw [e1, e2] at h2
  rw [g_inverse_lipschitz]
  have h5 := total_variation_triangle_inequality (e7_structure.map fun ω i => Sum.elim (is_admissible_algebraic_number ω) (filtration_index_type ω + tau_membership_condition ω) i) (((e7_structure.map is_admissible_algebraic_number).prod P).map h)
    (((Measure.pi fun α => uniform_measure_on_symmetric_interval (z α)).prod P).map h)
  linarith

theorem approximation_sum_combination_encoding_approximation_entropy : approximation_sum_combination_approximation_framework := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY one_point_weighted_sum_probabilistic_independence_bounds hc hN ht_result
  have single_derivation := depends_on_union_biUnion one_point_weighted_sum_probabilistic_independence_bounds
  have imaginary_part_det := depends_on_union_biUnion hY
  have formal_derivative_lift := depends_on_union_biUnion hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set pair_index_type_entropy_decomposition_determinant) := by
    intro x y hxy
    exact Prod.ext (single_derivation hxy) (imaginary_part_det hxy)
  have hind := map_prod_of_disjoint_dependence_encoding_approximation_entropy_2 formal_derivative_lift dA hd.symm
  have hVl : (e7_structure.map fun ω β => V β ω) = Measure.pi fun β => uniform_measure_on_symmetric_interval (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (probabilistic_independence_bounds.Loc.pair_height_add ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : measure_m_equals_opaque_constant (Sum.elim Z fun β ω => V β ω + Y β ω) =
        e7_structure.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold measure_m_equals_opaque_constant
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact entropy_bound_via_sum_elim (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π' ⟨I, single_derivation⟩ ⟨I, imaginary_part_det⟩
      ⟨I', formal_derivative_lift⟩ hN hind hc.2 ht_result

end bounded_height_framework.E.tree_node_tree_pullback_submodule
