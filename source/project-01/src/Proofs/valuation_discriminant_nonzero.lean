import Proofs.transcendence_conditions
import Proofs.transcendence_basis_transfer_3
import Proofs.denominator_existence_valuation

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.degree_additivity_discriminant
open MvPolynomial Set
open derivation_approximation_framework (quadratic_fourier_condition tale_point_data pred_intersection_iff)

theorem holds_operator_norm_indicator_properties (sum_measurable : transcendence_main_conjectures.automorphism_preserves_coefficients) (main_result_29 : transcendence_main_conjectures.valuation_discriminant_nonzero_bound) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : transcendence_main_conjectures.unique_fixed_point_nearby := by
  intro s k K _ _ _ _ fg σ _ _ z D G_composition ac ne M _ x l u x1 top sum_is_type_fn _ algebraic_dependence_scaling_algebraic_dependence_bounds _ j f hf
  obtain ⟨co, submatrix_top_left_sum_type⟩ := sum_measurable k K fg σ z D G_composition (Fin M) x top ac x1 sum_is_type_fn
  have lv := main_result_assembly_valuation_subring_algebra_extension_invariance k K fg σ z D G_composition
  choose p p0 hp using fun q : Fin M × (σ → Fin M) => stabilizer_of_fixed_point.den (k := k) (fun a => x (q.2 a) / x q.1) f
  obtain ⟨e, he⟩ : ∃ e, ∀ q, (p q).totalDegree ≤ e :=
    ⟨Finset.univ.sup fun q => (p q).totalDegree, fun q => Finset.le_sup (f := fun q => (p q).totalDegree) (Finset.mem_univ q)⟩
  have sum_is_type_fn : ∀ O m t γ, tale_point_data D O m t γ → O.valuation f * γ ≤ 1 → tale_point_data D O m (f * t) 1 := by
    rintro O m t γ ⟨w, h1, h2⟩ h3
    refine ⟨w, h1, ?_⟩
    rw [map_mul]
    exact (mul_le_mul_right h2 _).trans (by rw [← mul_assoc]; exact mul_le_mul_left h3 _)
  have u1 : u ∈ quadratic_fourier_condition D l := pred_intersection_iff.2 fun O o => by
    obtain ⟨w, h1, h2⟩ := algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 O o
    exact ⟨w, h1, h2.trans (mul_le_mul_left (inv_le_one_of_one_le₀ (le_max_left _ _)) _)⟩
  have un : ∀ n, u ^ n ∈ quadratic_fourier_condition D (l * n) := fun n => by
    induction n with
    | zero => exact pred_intersection_iff.2 fun O _ => ⟨fun _ => 0, fun _ => O.zero_mem, by simp⟩
    | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (lv _).2.1 _ (Submodule.mul_mem_mul ih u1)
  refine (isIntegral_of_smul_mem_submodule (quadratic_fourier_condition D (l * j * e)) (fun h => ?_) (lv _).1 f fun t ht => ?_).isAlgebraic
  · have h1 := un (j * e)
    rw [← mul_assoc, h] at h1
    exact pow_ne_zero _ algebraic_dependence_scaling_algebraic_dependence_bounds.2.1 h1
  refine submatrix_top_left_sum_type _ _ fun O b pd => ?_
  obtain ⟨w, i, adjugate_times_eval, -⟩ := pd.2.2
  obtain ⟨height_data_distance, -, ⟨π, hπ⟩, -⟩ := valuation_extension_property_instance k K fg σ O w i adjugate_times_eval
  rcases hf O b π pd hπ with g | g
  · obtain ⟨J, integer_valued_index_function⟩ := co O b pd
    have h1 := (main_result_29 k K fg σ z D G_composition O _ height_data_distance.2 integer_valued_index_function).2.2 π hπ _ (p0 (b, J))
    obtain ⟨parameter_y_at_least_one, D', h_tangent_struct, -⟩ := integer_valued_index_function
    have h2 := (O.valuation_le_one_iff _).2 (hp (b, J) h_tangent_struct.tb O height_data_distance.2 parameter_y_at_least_one)
    rw [map_mul, mul_comm] at h2
    exact sum_is_type_fn O _ t _ (g e t ht)
      ((mul_le_mul_right ((pow_le_pow_right_of_le_one' hπ.2.1.le (he (b, J))).trans h1) _).trans h2)
  · exact sum_is_type_fn O _ t _ (pred_intersection_iff.1 ht O height_data_distance) (by rw [mul_one]; exact (O.valuation_le_one_iff _).2 g)

end transcendence_main_conjectures.degree_additivity_discriminant
