module
public import Proofs.bounded_divisor_polynomial
public import Proofs.iterated_coefficient_bound
public import Proofs.iterated_size_bounds_2
import all Proofs.good_reduction_bounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type} {ψ φ : Type}

theorem reduced_family_structure.model_bounded.existence_of_bounded_approximation_sequence (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (hb : s.model_bounded b) (hd : d ≤ b)
    {V : reduced_family_structure hT s d Ω} (hV : V.model_bounded b) (c : extended_structure_with_pivot s ψ φ) (hp : c.power = s.four_sigma_squared) {δ : ℝ}
    (hδ : 0 < δ) (h_delta_prime_bound : δ ≤ 1) (F : ∀ o, (V.C o).extended_spectrum_data c (V.lam o) (δ * V.J o)) :
    ∃ t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ V.admissible_family_coefficient_space, ∀ o, (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).validity_conditions_ring_homomorphism_compatibility c ∧
      (V.C o).canonical_table_structure c (V.f o) (F o).U (F o).q (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) ∧
      (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).base.model_bounded (trivial_size_measure _) (iterated_99_composition^[6] G b) ∧
      (∀ p, ((t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).pair p).model_bounded (trivial_size_measure _) (iterated_99_composition^[6] G b)) ∧
      ∀ p, ∀ z ∈ (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).curry_at_pair c (.inl p),
        (make_size_from_height_scaled (V.X o).F (V.J o)).size z ≤ iterated_99_composition^[6] G b := by
  classical
  have hB1 : ∀ o, 0 ≤ V.J o := fun o => zero_le_one.trans (V.lam_ge_1 o)
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (hB1 o)
  have hmax : ∀ o, δ * V.J o ≤ δ * max 1 (V.J o) := fun o =>
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let compatible_lift_data : V.admissible_family_coefficient_space := ⟨fun o => ((F o).U : (V.X o).F),
    bounded_subring_linear_recurrence_and_polynomial_bounds.nat_log_bounded (fun o => (F o).U) δ fun o => ((F o).log_numerator_bound_linear_recurrence_and_polynomial_bounds (hB o)).trans (hmax o)⟩
  let inverse_unit_lift : V.admissible_family_coefficient_space := ⟨fun o => ((F o).U : (V.X o).F)⁻¹, bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_R compatible_lift_data.2⟩
  let rational_to_real_matrix : V.admissible_family_coefficient_space := ⟨fun o => ((F o).q : (V.X o).F),
    bounded_subring_linear_recurrence_and_polynomial_bounds.nat_log_bounded (fun o => (F o).q) δ fun o => (F o).log_denominator_bound.trans (hmax o)⟩
  let inverse_unit_def : V.admissible_family_coefficient_space := ⟨fun o => ((F o).q : (V.X o).F)⁻¹, bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_R rational_to_real_matrix.2⟩
  have hU : compatible_lift_data * inverse_unit_lift = 1 := bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).U_ge_two; omega))
  have hq : rational_to_real_matrix * inverse_unit_def = 1 := bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).prime_pow_ge_two; omega))
  obtain ⟨e, h_exists_5, b_witness_3, hbq, bil_inv_bound, he, transcendence_linear_dependence_from_unique_derivation⟩ := V.existence_bounded_invertible_tuple hG hs hb hU hq
  obtain ⟨cls, eval2_homogeneous_scaling_compatible_embedding_lifting, h_analytic_at_7, hcan⟩ := V.existence_of_scaled_table he fun f => c.loc_scale rational_to_real_matrix inverse_unit_def f
  have h1 : 1 ≤ b := by have := s.σ.two_le; have := hb.model.genus_2; omega
  have hUs : ∀ o, (make_size_from_height_scaled (V.X o).F (V.J o)).size (V.gen_element_of_index_schanuel_main_existence o e.U) ≤ b := fun o => by
    rw [h_exists_5]
    exact ((F o).size_le_iff (hB o) (mul_le_of_le_one_left (hB1 o) h_delta_prime_bound)).1.trans h1
  choose P hP using fun p => hV.existence_of_bounded_polynomial hG hb hd he hUs (c.first p) (c.second p) fun o => (F o).used p
  let smul_2 : φ → V.admissible_family_coefficient_space := fun f => if c.ε f = 0 then compatible_lift_data else inverse_unit_lift
  let h_tag_2 : φ → V.admissible_family_coefficient_space := fun f => if c.ε f = 0 then inverse_unit_lift else compatible_lift_data
  let ar : Fin s.β.r → V.admissible_family_coefficient_space := fun i => ⟨fun o => (V.C o).a i, V.scaled_element_in_ring i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.admissible_family_coefficient_space := fun f i j =>
    (ar j - ar i) * smul_2 f ^ c.raise f i j * h_tag_2 f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.admissible_family_coefficient_space := fun f i j =>
    smul_2 f * ⟨fun o => ((pt f i j).1 o)⁻¹, bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_R (pt f i j).2⟩
  set t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ V.admissible_family_coefficient_space := ⟨e, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.gen_element_of_index_schanuel_main_existence o with frame_derivative_formula
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ f, (t.pair_data_map v).small c f = v (smul_2 f) := fun f => by
    rw [full_data_linear_recurrence_and_polynomial_bounds.small_element_commutes_with_map]
    show v (if c.ε f = 0 then e.U else e.h_coefficient_2) = v (if c.ε f = 0 then compatible_lift_data else inverse_unit_lift)
    rw [h_exists_5, b_witness_3]
  have hinv : ∀ f, v (smul_2 f) * v (h_tag_2 f) = 1 := fun f => by
    show v (if c.ε f = 0 then compatible_lift_data else inverse_unit_lift) * v (if c.ε f = 0 then inverse_unit_lift else compatible_lift_data) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have smooth_projection : ∀ f, v (h_tag_2 f) = (v (smul_2 f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (e.gen_element_of_index_schanuel_main_existence i) = (V.C o).a i := fun i => congrFun (he o).value i
  have existence_special_eigenvector : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (smul_2 f) ^ c.raise f i j * v (h_tag_2 f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * smul_2 f ^ c.raise f i j * h_tag_2 f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (smul_2 f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (smul_2 f * _) = _
    rw [map_mul]
    rfl
  have h_measure_bound_5 : ∀ l, FinitePlace.mk l (v e.U) ≤ 1 := fun l => by
    rw [h_exists_5, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(he o).cone_membership_from_bound, h_analytic_at_7 o c.tocovering_data_linear_recurrence_and_polynomial_bounds, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨he o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (transcendence_linear_dependence_from_unique_derivation o).mono (hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 le_rfl (by norm_num)),
    fun p => (hP p o).2.2.1, fun p z hz => ?_⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.pivot_to_indexed_pair)) = v e.q ^ _
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hbq]
    simp [extended_structure_with_pivot.loc_scale]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v e.computable_inv_computable_function_closure_2 ^ _
    have kernel_nonzero : i ≠ c.pivot_to_indexed_pair := by
      rintro rfl
      simp [valuation_subring_structure.pivot_count_bound] at hi
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, bil_inv_bound]
    simp [extended_structure_with_pivot.loc_scale, kernel_nonzero]
  · intro f i j hij
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    show (v (e.gen_element_of_index_schanuel_main_existence j) - v (e.gen_element_of_index_schanuel_main_existence i)) * _ = _ * v (pt f i j)
    rw [hva, hva, existence_special_eigenvector]
    calc _ = ((V.C o).a j - (V.C o).a i) * v (smul_2 f) ^ c.raise f i j * (v (smul_2 f) * v (h_tag_2 f)) ^ c.lower f i j := by
          rw [hinv, one_pow, mul_one]
      _ = _ := by ring
  · intro f i j hij
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    show v (pt f i j) * v (cp f i j) = _
    have hu : v (smul_2 f) ≠ 0 := left_ne_zero_of_mul_eq_one (hinv f)
    have hu' : v (h_tag_2 f) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv f)
    have kernel_nonzero : v (pt f i j) ≠ 0 := by
      rw [existence_special_eigenvector]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ((V.C o).injective.ne hij.symm)) (pow_ne_zero _ hu))
        (pow_ne_zero _ hu')
    rw [hcp, mul_left_comm, mul_inv_cancel₀ kernel_nonzero, mul_one]
  · show v e.U = _
    rw [h_exists_5]
    rfl
  · show v e.h_coefficient_2 = _
    rw [b_witness_3]
    rfl
  · show v e.q = _
    rw [hbq]
    rfl
  · show v e.computable_inv_computable_function_closure_2 = _
    rw [bil_inv_bound]
    rfl
  · intro f η
    have h := hcan o f η
    simp only [c.system_action_commutes_with_hom] at h
    exact h
  · intro f i j
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    show v (pt f i j) = _
    rw [existence_special_eigenvector, scaled_power_quotient, div_eq_mul_inv, smooth_projection, inv_pow]
  · intro f i j
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    show v (cp f i j) = v (smul_2 f) / v (pt f i j)
    rw [hcp, div_eq_mul_inv]
  · intro p l hl intertwining_structured_decomposition_partition_3 z hz
    have hz' : z ∈ ((P p).pair_data_map v).curry_at_pair (e.pair_data_map v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.1 l hl intertwining_structured_decomposition_partition_3 (h_measure_bound_5 l) z hz'
  · have hz' : z ∈ ((P p).pair_data_map v).curry_at_pair (e.pair_data_map v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.2.2 z hz'

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
