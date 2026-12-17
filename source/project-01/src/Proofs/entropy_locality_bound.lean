import Proofs.approximation_framework
import Proofs.automorphic_independence

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds

theorem depends_on_pointwise_lift {ρ : Type} {Z : ρ → integer_valued_function} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : ∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (fun ω α => Z α ω) (I : Set pair_index_type_entropy_decomposition_determinant) := by
  intro x y hxy
  exact funext fun α => h α hxy

theorem map_prod_of_disjoint_dependence_encoding_approximation_entropy_2 {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ] [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : product_finite_type → Γ} {g : product_finite_type → Δ} {I I' : Finset pair_index_type_entropy_decomposition_determinant}
    (hf : DependsOn f (I : Set pair_index_type_entropy_decomposition_determinant)) (hg : DependsOn g (I' : Set pair_index_type_entropy_decomposition_determinant)) (hd : Disjoint I I') :
    homogeneous_prime_annihilator.map (fun ω => (f ω, g ω)) = (homogeneous_prime_annihilator.map f).prod (homogeneous_prime_annihilator.map g) :=
  (indep_locally_constant_discrete (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds hf hg hd)).map_prod_eq_prod_map_map
    (loc_implies_measurable_measure_minkowski_constructions_2 ⟨I, hf⟩).aemeasurable (loc_implies_measurable_measure_minkowski_constructions_2 ⟨I', hg⟩).aemeasurable

theorem entropy_bound_with_locality {σ τ : Type} [Fintype σ] [Fintype τ] (is_admissible_algebraic_number : product_finite_type → σ → ℤ) (tau_membership_condition lattice_splitting_condition : product_finite_type → τ → ℤ) (w N : τ → ℝ)
    (zmod_q_independence : Loc is_admissible_algebraic_number) (box_nat : Loc tau_membership_condition) (pairwise_condition_2 : Loc lattice_splitting_condition) (hN : ∀ β, 0 ≤ N β)
    (hind : homogeneous_prime_annihilator.map (fun ω => (lattice_splitting_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))) =
      (Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)).prod (homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))) :
    commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => (lattice_splitting_condition ω + tau_membership_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω)))
                           ((Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)).prod (homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + homogeneous_prime_annihilator.real {ω | ∃ β, N β < |(tau_membership_condition ω β : ℝ)|} := by
  have lambda_slope : Loc fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω) := zmod_q_independence.computable_pair_computable_function_closure_5_2 box_nat
  have h_shifted_pair : Loc fun ω => (lattice_splitting_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω)) := pairwise_condition_2.computable_pair_computable_function_closure_5_2 lambda_slope
  have hm : (homogeneous_prime_annihilator.map fun ω => (lattice_splitting_condition ω + tau_membership_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))) =
      ((Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)).prod (homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_2 h_shifted_pair)]
    rfl
  have ht_result : (homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      homogeneous_prime_annihilator.real {ω | ∃ β, N β < |(tau_membership_condition ω β : ℝ)|} := by
    rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 lambda_slope) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← ht_result]
  refine total_variation_prod_map_bound (Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)) (Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β))
    (homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v ratio_le_sum_cross => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => ratio_le_sum_cross ⟨β, h⟩
  have e : (Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (eventually_height_and_prime_bounds_3 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (total_variation_pi_le_sum _ _).trans (Finset.sum_le_sum fun β _ => (kl_shift_bound (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β

theorem entropy_bound_via_sum_elim {σ τ : Type} [Fintype σ] [Fintype τ] (is_admissible_algebraic_number : product_finite_type → σ → ℤ) (tau_membership_condition lattice_splitting_condition : product_finite_type → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (zmod_q_independence : Loc is_admissible_algebraic_number) (box_nat : Loc tau_membership_condition) (pairwise_condition_2 : Loc lattice_splitting_condition) (hN : ∀ β, 0 ≤ N β)
    (hind : homogeneous_prime_annihilator.map (fun ω => (lattice_splitting_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))) =
      (Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)).prod (homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)))
    (hc : commute_with_ring_hom (homogeneous_prime_annihilator.map is_admissible_algebraic_number) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)) ≤ π)
    (ht_result : homogeneous_prime_annihilator.real {ω | ∃ β, N β < |(tau_membership_condition ω β : ℝ)|} ≤ π') :
    commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω i => Sum.elim (is_admissible_algebraic_number ω) (lattice_splitting_condition ω + tau_membership_condition ω) i) (Measure.pi fun i => eventually_height_and_prime_bounds_3 (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have lambda_slope : Loc fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω) := zmod_q_independence.computable_pair_computable_function_closure_5_2 box_nat
  have phi_one_is_lift : Loc fun ω => (lattice_splitting_condition ω + tau_membership_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω)) := (pairwise_condition_2.computable_pair_computable_function_closure_5_2 lambda_slope).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := entropy_bound_with_locality is_admissible_algebraic_number tau_membership_condition lattice_splitting_condition w N zmod_q_independence box_nat pairwise_condition_2 hN hind
  have h2 := total_variation_map_le (homogeneous_prime_annihilator.map fun ω => (lattice_splitting_condition ω + tau_membership_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))) (P.prod (homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))) g
  have e1 : (homogeneous_prime_annihilator.map fun ω => (lattice_splitting_condition ω + tau_membership_condition ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))).map g =
      homogeneous_prime_annihilator.map fun ω i => Sum.elim (is_admissible_algebraic_number ω) (lattice_splitting_condition ω + tau_membership_condition ω) i := by
    rw [Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_2 phi_one_is_lift)]
    rfl
  have e2 : (P.prod (homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))).map g = ((homogeneous_prime_annihilator.map is_admissible_algebraic_number).prod P).map h := by
    calc (P.prod (homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))).map g
        = ((P.prod (homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((homogeneous_prime_annihilator.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((homogeneous_prime_annihilator.map is_admissible_algebraic_number).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (loc_implies_measurable_measure_minkowski_constructions_2 lambda_slope)]
          rfl
  have phi_preserves_sum_condition : Measure.pi (fun i => eventually_height_and_prime_bounds_3 (Sum.elim z w i)) = ((Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)).prod P).map h := by
    rw [hh, hP, pi_measure_box.pi_prod_sum_elim_eq_pi_sum_elim_pi_measure_box_2]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := total_variation_map_le ((homogeneous_prime_annihilator.map is_admissible_algebraic_number).prod P) ((Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)).prod P) h
  have h4 := total_variation_prod_le_add (homogeneous_prime_annihilator.map is_admissible_algebraic_number) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)) P P
  rw [total_variation_self_zero, add_zero] at h4
  rw [e1, e2] at h2
  rw [phi_preserves_sum_condition]
  have h5 := total_variation_triangle (homogeneous_prime_annihilator.map fun ω i => Sum.elim (is_admissible_algebraic_number ω) (lattice_splitting_condition ω + tau_membership_condition ω) i) (((homogeneous_prime_annihilator.map is_admissible_algebraic_number).prod P).map h)
    (((Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)).prod P).map h)
  linarith

theorem approximation_sum_combination_encoding_approximation_entropy : approximation_sum_combination_approximation_framework := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY morphism_evaluation_at_points hc hN ht_result
  have single_derivation := depends_on_pointwise_lift morphism_evaluation_at_points
  have imaginary_part_det := depends_on_pointwise_lift hY
  have formal_derivative_lift := depends_on_pointwise_lift hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set pair_index_type_entropy_decomposition_determinant) := by
    intro x y hxy
    exact Prod.ext (single_derivation hxy) (imaginary_part_det hxy)
  have hind := map_prod_of_disjoint_dependence_encoding_approximation_entropy_2 formal_derivative_lift dA hd.symm
  have hVl : (homogeneous_prime_annihilator.map fun ω β => V β ω) = Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (probabilistic_independence_bounds.Loc.computable_pair_computable_function_closure_5_2 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : ad_equiv_t_scalar_action (Sum.elim Z fun β ω => V β ω + Y β ω) =
        homogeneous_prime_annihilator.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold ad_equiv_t_scalar_action
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact entropy_bound_via_sum_elim (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π' ⟨I, single_derivation⟩ ⟨I, imaginary_part_det⟩
      ⟨I', formal_derivative_lift⟩ hN hind hc.2 ht_result

end bounded_height_framework_2.E.tree_node_tree_pullback_submodule
