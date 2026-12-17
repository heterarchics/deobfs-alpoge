module
public import Proofs.spectrum_height_data
public import Proofs.bilinear_inverse_existence
public import Proofs.bounded_polynomial_existence
public import Proofs.ring_hom_map_lifting

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω ψ φ : Type}

theorem extended_structure_with_pivot.ring_hom_commutes_with_evaluation_linear_recurrence_and_polynomial_bounds (c : extended_structure_with_pivot s ψ φ) {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (q computable_inv_computable_function_closure_2 : R) (f : φ) (j : extended_fiber_index s.σ.g) : g (c.loc_scale q computable_inv_computable_function_closure_2 f j) = c.loc_scale (g q) (g computable_inv_computable_function_closure_2) f j := by
  rcases j with i | (_ | _)
  · simp only [extended_structure_with_pivot.loc_scale]
    split_ifs <;> simp
  · simp [extended_structure_with_pivot.loc_scale]
  · simp [extended_structure_with_pivot.loc_scale]

private theorem global_covering_structure.extended_spectrum_data.log_denominator_bound {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
    {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} {C : global_covering_structure la X e} {c : extended_structure_with_pivot s ψ φ}
    {lam : fiber_index_type s.σ.g → ℝ} {B : ℝ} (F : C.extended_spectrum_data c lam B) :
    Real.log (F.q : ℝ) ≤ B := by
  have hg : 1 ≤ 8 * (8 * s.σ.g - 8) := by have := s.σ.two_le; omega
  have hq : (2 : ℝ) ≤ F.q := by exact_mod_cast F.prime_pow_ge_two
  have h0 : 0 ≤ Real.log (F.q : ℝ) := Real.log_nonneg (by linarith)
  have h1 := Real.log_le_log (by positivity) F.pow_le
  rw [Real.log_pow, Real.log_exp] at h1
  have h2 : (1 : ℝ) ≤ ((8 * (8 * s.σ.g - 8) : ℕ) : ℝ) := by exact_mod_cast hg
  nlinarith

private theorem global_covering_structure.extended_spectrum_data.log_numerator_bound_linear_recurrence_and_polynomial_bounds {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
    {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} {C : global_covering_structure la X e} {c : extended_structure_with_pivot s ψ φ}
    {lam : fiber_index_type s.σ.g → ℝ} {B : ℝ} (F : C.extended_spectrum_data c lam B) (hB : 0 ≤ B) :
    Real.log (F.U : ℝ) ≤ B := by
  have hU : (2 : ℝ) ≤ F.U := by exact_mod_cast F.U_ge_two
  have h0 : 0 ≤ Real.log (F.U : ℝ) := Real.log_nonneg (by linarith)
  have h1 := F.power_param
  have h2 : 0 ≤ B / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) := by positivity
  linarith [F.log_denominator_bound]

theorem reduced_family_structure.existence_of_bounded_approximation_sequence (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (V : reduced_family_structure hT s d Ω) (c : extended_structure_with_pivot s ψ φ)
    (hp : c.power = s.four_sigma_squared) {δ : ℝ} (hδ : 0 < δ) (F : ∀ o, (V.C o).extended_spectrum_data c (V.lam o) (δ * V.J o)) :
    ∃ t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ V.admissible_family_coefficient_space, ∀ o, (t.pair_data_map (V.branch_scalar o)).validity_conditions_ring_homomorphism_compatibility c ∧
      (V.C o).canonical_table_structure c (V.f o) (F o).U (F o).q (t.pair_data_map (V.branch_scalar o)) := by
  classical
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (zero_le_one.trans (V.lam_ge_1 o))
  have hmax : ∀ o, δ * V.J o ≤ δ * max 1 (V.J o) := fun o =>
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let trivial_action_mod_p : V.admissible_family_coefficient_space := ⟨fun o => ((F o).U : (V.X o).F),
    bounded_subring_linear_recurrence_and_polynomial_bounds.nat_log_bounded (fun o => (F o).U) δ fun o => ((F o).log_numerator_bound_linear_recurrence_and_polynomial_bounds (hB o)).trans (hmax o)⟩
  let inverse_unit_lift : V.admissible_family_coefficient_space := ⟨fun o => ((F o).U : (V.X o).F)⁻¹, bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_ring trivial_action_mod_p.2⟩
  let rational_to_real_matrix : V.admissible_family_coefficient_space := ⟨fun o => ((F o).q : (V.X o).F),
    bounded_subring_linear_recurrence_and_polynomial_bounds.nat_log_bounded (fun o => (F o).q) δ fun o => (F o).log_denominator_bound.trans (hmax o)⟩
  let inverse_unit_def : V.admissible_family_coefficient_space := ⟨fun o => ((F o).q : (V.X o).F)⁻¹, bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_ring rational_to_real_matrix.2⟩
  have hU : trivial_action_mod_p * inverse_unit_lift = 1 := bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).U_ge_two; omega))
  have hq : rational_to_real_matrix * inverse_unit_def = 1 := bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).prime_pow_ge_two; omega))
  obtain ⟨b, h_exists_4, b_witness_3, hbq, bil_inv_bound, hb⟩ := V.existence_bilinear_inverse hs hU hq
  obtain ⟨cls, eval2_homogeneous_scaling_compatible_embedding_lifting, h_analytic_at_6, hcan⟩ := V.existence_of_scaled_table hb fun f => c.loc_scale rational_to_real_matrix inverse_unit_def f
  choose P hP using fun p => V.existence_of_bounded_polynomial hb (c.first p) (c.second p) fun o => (F o).used p
  let char_coeff_map_range : φ → V.admissible_family_coefficient_space := fun f => if c.ε f = 0 then trivial_action_mod_p else inverse_unit_lift
  let h_tag_2 : φ → V.admissible_family_coefficient_space := fun f => if c.ε f = 0 then inverse_unit_lift else trivial_action_mod_p
  let ar : Fin s.β.r → V.admissible_family_coefficient_space := fun i => ⟨fun o => (V.C o).a i, V.lattice_element_is_in_module i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.admissible_family_coefficient_space := fun f i j =>
    (ar j - ar i) * char_coeff_map_range f ^ c.raise f i j * h_tag_2 f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.admissible_family_coefficient_space := fun f i j =>
    char_coeff_map_range f * ⟨fun o => ((pt f i j).1 o)⁻¹, bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_ring (pt f i j).2⟩
  set t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ V.admissible_family_coefficient_space := ⟨b, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.branch_scalar o with boolean_component_weight
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ f, (t.pair_data_map v).small c f = v (char_coeff_map_range f) := fun f => by
    rw [full_data_linear_recurrence_and_polynomial_bounds.small_element_commutes_with_map]
    show v (if c.ε f = 0 then b.U else b.h_coefficient_2) = v (if c.ε f = 0 then trivial_action_mod_p else inverse_unit_lift)
    rw [h_exists_4, b_witness_3]
  have hinv : ∀ f, v (char_coeff_map_range f) * v (h_tag_2 f) = 1 := fun f => by
    show v (if c.ε f = 0 then trivial_action_mod_p else inverse_unit_lift) * v (if c.ε f = 0 then inverse_unit_lift else trivial_action_mod_p) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have smooth_projection : ∀ f, v (h_tag_2 f) = (v (char_coeff_map_range f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (b.branch_scalar i) = (V.C o).a i := fun i => congrFun (hb o).value i
  have existence_special_eigenvector : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (char_coeff_map_range f) ^ c.raise f i j * v (h_tag_2 f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * char_coeff_map_range f ^ c.raise f i j * h_tag_2 f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (char_coeff_map_range f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (char_coeff_map_range f * _) = _
    rw [map_mul]
    rfl
  have h_measure_bound_7 : ∀ l, FinitePlace.mk l (v b.U) ≤ 1 := fun l => by
    rw [h_exists_4, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(hb o).cone_membership_from_bound, h_analytic_at_6 o c.tocovering_data_linear_recurrence_and_polynomial_bounds, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hb o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.pivot_to_indexed_pair)) = v b.q ^ _
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hbq]
    simp [extended_structure_with_pivot.loc_scale]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v b.computable_inv_computable_function_closure_2 ^ _
    have kernel_nonzero : i ≠ c.pivot_to_indexed_pair := by
      rintro rfl
      simp [valuation_subring_structure.pivot_count_bound] at hi
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, bil_inv_bound]
    simp [extended_structure_with_pivot.loc_scale, kernel_nonzero]
  · intro f i j hij
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    show (v (b.branch_scalar j) - v (b.branch_scalar i)) * _ = _ * v (pt f i j)
    rw [hva, hva, existence_special_eigenvector]
    calc _ = ((V.C o).a j - (V.C o).a i) * v (char_coeff_map_range f) ^ c.raise f i j * (v (char_coeff_map_range f) * v (h_tag_2 f)) ^ c.lower f i j := by
          rw [hinv, one_pow, mul_one]
      _ = _ := by ring
  · intro f i j hij
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    show v (pt f i j) * v (cp f i j) = _
    have hu : v (char_coeff_map_range f) ≠ 0 := left_ne_zero_of_mul_eq_one (hinv f)
    have hu' : v (h_tag_2 f) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv f)
    have kernel_nonzero : v (pt f i j) ≠ 0 := by
      rw [existence_special_eigenvector]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ((V.C o).injective.ne hij.symm)) (pow_ne_zero _ hu))
        (pow_ne_zero _ hu')
    rw [hcp, mul_left_comm, mul_inv_cancel₀ kernel_nonzero, mul_one]
  · show v b.U = _
    rw [h_exists_4]
    rfl
  · show v b.h_coefficient_2 = _
    rw [b_witness_3]
    rfl
  · show v b.q = _
    rw [hbq]
    rfl
  · show v b.computable_inv_computable_function_closure_2 = _
    rw [bil_inv_bound]
    rfl
  · intro f η
    have h := hcan o f η
    simp only [c.ring_hom_commutes_with_evaluation_linear_recurrence_and_polynomial_bounds] at h
    exact h
  · intro f i j
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    show v (pt f i j) = _
    rw [existence_special_eigenvector, scaled_power_quotient, div_eq_mul_inv, smooth_projection, inv_pow]
  · intro f i j
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    show v (cp f i j) = v (char_coeff_map_range f) / v (pt f i j)
    rw [hcp, div_eq_mul_inv]
  · intro p l hl intertwining_structured_decomposition_partition_3 z hz
    have hz' : z ∈ ((P p).pair_data_map v).curry_at_pair (b.pair_data_map v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2 l hl intertwining_structured_decomposition_partition_3 (h_measure_bound_7 l) z hz'

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
