import Proofs.gaussian_measure_approximation_2
import Proofs.local_approximation
import Proofs.pi_measure_box_reindex
import Proofs.coloring_equivariance_stability
import Proofs.automorphic_independence

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

def exists_disjoint_split : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset pair_index_type_entropy_decomposition_determinant) (w : τ → ℝ),
  ∃ (V : τ → integer_field_index) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I I' ∧ dependent_family_with_product_measure V w I'

def combined_approximation_bound_multivariate_polynomial_homogeneous : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → integer_field_index)
  (z : σ → ℝ) (π π' : ℝ) (V Y : τ → integer_field_index) (w N : τ → ℝ) (I I' : Finset pair_index_type_entropy_decomposition_determinant),
  dependent_family_with_product_measure V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set pair_index_type_entropy_decomposition_determinant)) →
  (∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) → gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → (∀ β, 0 ≤ N β) →
  probability_x (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  gaussian_tail_bound_condition_multivariate_polynomial_homogeneous (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w)
    (π + π' + ∑ β, 2 * N β / Real.exp (w β))

open Classical in
private theorem box_measure_map_identity {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : product_finite_type → ∀ β, pi_measure_box.box (w β)} (hE : probabilistic_independence_bounds.uniform_random_variable E) :
    well_typed_assignment.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := loc_implies_measurable_measure_minkowski_constructions_2 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [pi_measure_box.uniform_on_box_singleton_pi_measure_box_2]
  by_cases hx : ∀ β, x β ∈ pi_measure_box.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : well_typed_assignment.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem exists_disjoint_split_proved : exists_disjoint_split := by
  intro τ _ I w
  have : Nonempty (∀ β, pi_measure_box.box (w β)) := ⟨fun β => ⟨0, pi_measure_box.zero_mem_box_pi_measure_box_2 _⟩⟩
  obtain ⟨E, J, hd, hE, not_indep_x⟩ := probabilistic_independence_bounds.iterated_step.disjoint_complement_coloring (∀ β, pi_measure_box.box (w β)) I
  exact ⟨fun β ω => (E ω β : ℤ), J, hd,
    fun β _ _ h => congrArg (fun e => ((e β : pi_measure_box.box (w β)) : ℤ)) (not_indep_x h),
    box_measure_map_identity hE⟩

private theorem measure_concentration_bound_multivariate_polynomial_homogeneous {α τ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] [Fintype τ] (μ : Measure (α × (τ → ℤ))) [IsProbabilityMeasure μ] (w N : τ → ℝ)
    (hN : ∀ β, 0 ≤ N β) :
    total_variation_distance (((Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)).prod μ).map fun c => (c.1 + c.2.2, c.2))
                              ((Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)).prod μ) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} := by
  refine total_variation_prod_map_bound (Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)) (Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)) μ
    (fun v x => x + v.2) _
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v boolean_component_weight => ?_
  have e : (Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (eventually_height_and_prime_bounds_3 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β)
      fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (total_variation_pi_le_sum _ _).trans
    (Finset.sum_le_sum fun β _ => (kl_shift_bound (w β) (v.2 β)).trans ?_)
  gcongr
  exact not_lt.1 fun h => boolean_component_weight ⟨β, h⟩

theorem main_result_combined_approximation_bound : combined_approximation_bound_multivariate_polynomial_homogeneous := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY morphism_evaluation_at_points hc hN ht_result
  set is_admissible_algebraic_number : product_finite_type → σ → ℤ := fun ω α => Z α ω
  set tau_membership_condition : product_finite_type → τ → ℤ := fun ω β => Y β ω
  set filtration_index_type : product_finite_type → τ → ℤ := fun ω β => V β ω
  set P := Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)
  set μ := well_typed_assignment.map fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)
  have single_derivation : DependsOn is_admissible_algebraic_number (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ h => funext fun α => morphism_evaluation_at_points α h
  have imaginary_part_det : DependsOn tau_membership_condition (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ h => funext fun β => hY β h
  have formal_derivative_lift : DependsOn filtration_index_type (I' : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ h => funext fun β => hV.1 β h
  have dA : DependsOn (fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω)) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ h =>
    Prod.ext (single_derivation h) (imaginary_part_det h)
  have lambda_slope : Loc fun ω => (is_admissible_algebraic_number ω, tau_membership_condition ω) := ⟨I, dA⟩
  have hind : well_typed_assignment.map (fun ω => (filtration_index_type ω, (is_admissible_algebraic_number ω, tau_membership_condition ω))) = P.prod μ := by
    rw [(indep_locally_constant_discrete (probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds formal_derivative_lift dA hd.symm)).map_prod_eq_prod_map_map
      (loc_implies_measurable_measure_minkowski_constructions_2 ⟨I', formal_derivative_lift⟩).aemeasurable (loc_implies_measurable_measure_minkowski_constructions_2 lambda_slope).aemeasurable]
    exact congrArg (·.prod μ) hV.2
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (probabilistic_independence_bounds.Loc.shifted_pair ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2
  have measurable_admissible_tau : Measurable fun ω => (filtration_index_type ω, (is_admissible_algebraic_number ω, tau_membership_condition ω)) :=
    loc_implies_measurable_measure_minkowski_constructions_2 (probabilistic_independence_bounds.Loc.shifted_pair ⟨I', formal_derivative_lift⟩ lambda_slope)
  have e1 : gaussian_measure_on_integer_field (Sum.elim Z fun β ω => V β ω + Y β ω) =
      ((P.prod μ).map fun c => (c.1 + c.2.2, c.2)).map g := by
    rw [← hind, Measure.map_map Measurable.of_discrete measurable_admissible_tau,
      Measure.map_map Measurable.of_discrete (Measurable.of_discrete.comp measurable_admissible_tau)]
    unfold gaussian_measure_on_integer_field
    congr 1
    funext ω i
    cases i <;> rfl
  have e2 : (P.prod μ).map g = ((well_typed_assignment.map is_admissible_algebraic_number).prod P).map h := by
    have h_radial_scaling_diff : well_typed_assignment.map is_admissible_algebraic_number = μ.map Prod.fst := by
      rw [Measure.map_map measurable_fst (loc_implies_measurable_measure_minkowski_constructions_2 lambda_slope)]
      rfl
    have hfst := Measure.map_prod_map μ P measurable_fst measurable_id
    rw [Measure.map_id] at hfst
    rw [h_radial_scaling_diff, hfst, ← Measure.prod_swap, Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have eval_rename_sum_inr_eq_aeval_map : Measure.pi (fun i => eventually_height_and_prime_bounds_3 (Sum.elim z w i)) =
      ((Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)).prod P).map h := by
    rw [pi_measure_box.pi_prod_sum_elim_eq_pi_sum_elim_pi_measure_box_2]
    congr 1
    funext i
    cases i <;> rfl
  have h4 := total_variation_prod_le_add (well_typed_assignment.map is_admissible_algebraic_number) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)) P P
  rw [total_variation_self_zero, add_zero] at h4
  have h_finrank_bound : μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} ≤ π' := by
    rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 lambda_slope) MeasurableSet.of_discrete]
    exact ht_result
  rw [e1, eval_rename_sum_inr_eq_aeval_map]
  calc _ ≤ _ := total_variation_triangle _ ((P.prod μ).map g) _
    _ ≤ (∑ β, 2 * N β / Real.exp (w β) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|}) + π := by
      refine add_le_add ((total_variation_map_le _ _ g).trans (measure_concentration_bound_multivariate_polynomial_homogeneous μ w N hN)) ?_
      rw [e2]
      exact (total_variation_map_le _ _ h).trans (h4.trans hc.2)
    _ ≤ _ := by linarith

end multivariate_polynomial_homogeneous
