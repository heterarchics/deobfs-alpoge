module
public import Proofs.regular_lift_coord_map
public import Proofs.bounded_lift_integrality

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial witt_vector_length_two
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p] [IsAlgClosed k] [transcendence_cone_data k K]

def lifted_element_def (a : witt_vector_length_two p k) (t : K) : K :=
  algebraMap k K (witt_coeff_one a) + fermat_quotient_sum p (t - algebraMap k K (witt_coeff_zero_ring_hom a)) (algebraMap k K (witt_coeff_zero_ring_hom a))

open Classical in
def valuation_indicator_function_linear_recurrence_and_polynomial_bounds (t : K) (a : k) (f : K) : place_type_measure_minkowski_constructions k K → K := fun P => if P.1 (t - algebraMap k K a) < 1 then f else 0

variable {M : perfect_ring_data p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [transcendence_cone_data k K] in
theorem lift_vanishing_identity {φ : M.Lift} {t : A} {a : witt_vector_length_two p k}
    (h : φ.digit_value (t - algebraMap (witt_vector_length_two p k) A a) = 0) : φ.digit_value t = lifted_element_def a (M.red t) := by
  conv_lhs => rw [← sub_add_cancel t (algebraMap (witt_vector_length_two p k) A a)]
  rw [φ.lift_coordinate_add, h, φ.lift_coordinate_algebra_map, map_sub, M.residue_map_coe_eq_residue, zero_add, lifted_element_def]

theorem regular_lift_structure.partial_fraction_decomposition_linear_recurrence_and_polynomial_bounds (F : regular_lift_structure M E) (hx : transcendental_separable_field_extension_valuation k M.lift_to_extended_index)
    (hc : ∀ P : place_type_measure_minkowski_constructions k K, M.exponential_value_achieved E P) {t : A} (ht : transcendental_separable_field_extension_valuation k (M.red t)) {ι : Type} [Fintype ι]
    {a : ι → witt_vector_length_two p k} (ha : Function.Injective fun i => witt_coeff_zero_ring_hom (a i))
    (h_branch : ∀ (i : ι) (P : place_type_measure_minkowski_constructions k K), P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) < 1 →
      M.has_bounded_lift E P (t - algebraMap (witt_vector_length_two p k) A (a i)) ∧
        ((P.to_fin_conversion (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) : ℤ) : k) ≠ 0)
    (degree_bound_eq_2 : ∀ P : place_type_measure_minkowski_constructions k K, 1 < P.1 (M.red t) → M.has_bounded_lift E P t ∧ ((P.to_fin_conversion (M.red t) : ℤ) : k) ≠ 0)
    (h_prod_bound : ∀ P : place_type_measure_minkowski_constructions k K, (∀ i, P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) = 1) → P.1 (M.red t) ≤ 1 →
      t ∈ M.bounded_lift_subalgebra E P ∧ finsupp_valuation k (M.red t) P = 0)
    {h : K} (hh : h ∈ def_zsmul_submodule k M.lift_to_extended_index (p + 1)) :
    F.scaled_coord_function h = ∑ i, eval_finite_support_sum k (M.red t) (valuation_indicator_function_linear_recurrence_and_polynomial_bounds (M.red t) (witt_coeff_zero_ring_hom (a i))
      (h / dual_derivation k M.lift_to_extended_index (M.red t) ^ (p + 1) * lifted_element_def (a i) (M.red t))) := by
  classical
  have h_main_bound_4 : ∀ i, M.red (t - algebraMap (witt_vector_length_two p k) A (a i)) = M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i)) :=
    fun i => by rw [map_sub, M.residue_map_coe_eq_residue]
  have hdt : dual_derivation k M.lift_to_extended_index (M.red t) ≠ 0 := (tangent_vector_iff_differential_nonzero hx).1 ht
  have hdi : ∀ i, dual_derivation k M.lift_to_extended_index (M.red (t - algebraMap (witt_vector_length_two p k) A (a i))) ≠ 0 := fun i => by
    rwa [h_main_bound_4, map_sub, Derivation.map_algebraMap, sub_zero]
  have kernel_nonzero : ∀ i, M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i)) ≠ 0 := fun i h0 => hdi i (by rw [h_main_bound_4, h0, map_zero])
  have hconst : ∀ (P : place_type_measure_minkowski_constructions k K) (c : k), P.1 (algebraMap k K c) ≤ 1 := fun P c => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · exact (P.2.2 c hc0).le
  have huniq : ∀ (P : place_type_measure_minkowski_constructions k K) (i j : ι), P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) < 1 →
      P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a j))) < 1 → i = j := by
    intro P i j hi hj
    refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
    have h2 : algebraMap k K (witt_coeff_zero_ring_hom (a i) - witt_coeff_zero_ring_hom (a j)) =
        (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a j))) - (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) := by
      rw [map_sub]; ring
    have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
    rw [← h2, P.2.2 _ hij] at h3
    exact lt_irrefl _ h3
  obtain ⟨lifted_valuation_map, hφt⟩ := M.exists_lift_vanishing_at_u hdt
  choose φ hφ using fun i => M.exists_lift_vanishing_at_u (hdi i)
  obtain ⟨ψ, h_psi_injective_2, h_tendsto⟩ : ∃ ψ : place_type_measure_minkowski_constructions k K → M.Lift,
      (∀ P i, P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) < 1 → ψ P = φ i) ∧
      ∀ P, (∀ i, ¬P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) < 1) → ψ P = lifted_valuation_map := by
    refine ⟨fun P => if hP : ∃ i, P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) < 1 then φ hP.choose else lifted_valuation_map,
      fun P i hi => ?_, fun P hP => ?_⟩
    · have hP : ∃ j, P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a j))) < 1 := ⟨i, hi⟩
      simp only [hP, ↓reduceDIte]
      exact congrArg φ (huniq P _ _ hP.choose_spec hi)
    · have hP' : ¬∃ j, P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a j))) < 1 := not_exists.mpr hP
      simp only [hP', ↓reduceDIte]
  have hψ : ∀ P, M.is_integral_over_adjoin E P (ψ P) := by
    intro P
    have hex : ∃ φ' : M.Lift, M.is_integral_over_adjoin E P φ' := ⟨F.lift P, F.isRegular P⟩
    by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) < 1
    · obtain ⟨i, hi⟩ := hP
      have hb := h_branch i P hi
      rw [← h_main_bound_4 i] at hb
      rw [h_psi_injective_2 P i hi]
      exact perfect_ring_data.has_bounded_lift.integral_lift_vanishing hx hb.1 hb.2 hex (hφ i)
    · rw [not_exists] at hP
      rw [h_tendsto P hP]
      by_cases intertwining_structured_decomposition_partition_3 : 1 < P.1 (M.red t)
      · exact perfect_ring_data.has_bounded_lift.integral_lift_vanishing hx (degree_bound_eq_2 P intertwining_structured_decomposition_partition_3).1 (degree_bound_eq_2 P intertwining_structured_decomposition_partition_3).2 hex hφt
      · rw [not_lt] at intertwining_structured_decomposition_partition_3
        have h1 : ∀ i, P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) = 1 := fun i =>
          le_antisymm (P.1.map_sub_le intertwining_structured_decomposition_partition_3 (hconst P _)) (not_lt.mp (hP i))
        obtain ⟨hmem, gauss_valuation_on_polynomials⟩ := h_prod_bound P h1 intertwining_structured_decomposition_partition_3
        refine perfect_ring_data.is_integral_over_adjoin.zero_at_max_element hx (F.isRegular P) hmem ?_ hφt
        have := congrArg (fun D : valuation_finsupp_type k K => D P) (additive_char_p_frobenius_coefficients_2 hx ht)
        simp only [Finsupp.add_apply, valuation_of_element, gauss_valuation_on_polynomials] at this
        rw [P.v_factors_through_W hdt]
        congr 1
        omega
  have hfin : {P | (ψ P).digit_value t ≠ 0}.Finite := by
    refine (Set.finite_iUnion fun i => polys_coeff_ne_one_finite (kernel_nonzero i)).subset fun P hP => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hno hP
    exact hP (by rw [h_tendsto P fun i => by rw [hno i]; exact lt_irrefl _, hφt])
  have hmem : ∀ i, valuation_indicator_function_linear_recurrence_and_polynomial_bounds (M.red t) (witt_coeff_zero_ring_hom (a i))
      (h / dual_derivation k M.lift_to_extended_index (M.red t) ^ (p + 1) * lifted_element_def (a i) (M.red t)) ∈ valuation_module k K := fun i =>
    bounded_set_finite_exceedance ((polys_coeff_ne_one_finite (kernel_nonzero i)).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [valuation_indicator_function_linear_recurrence_and_polynomial_bounds, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  rw [F.map_formula_via_lifts hx hc hh ht hψ hfin]
  refine Eq.trans ?_ (derivation_finset_sum ht Finset.univ fun i _ => hmem i)
  congr 1
  funext P
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a i))) < 1
  · obtain ⟨i, hi⟩ := hP
    rw [Finset.sum_eq_single i]
    · simp only [valuation_indicator_function_linear_recurrence_and_polynomial_bounds, hi, ↓reduceIte, h_psi_injective_2 P i hi, lift_vanishing_identity (hφ i)]
    · intro j _ hji
      have hj : ¬P.1 (M.red t - algebraMap k K (witt_coeff_zero_ring_hom (a j))) < 1 := fun hj => hji (huniq P j i hj hi)
      simp only [valuation_indicator_function_linear_recurrence_and_polynomial_bounds, hj, ↓reduceIte]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · rw [not_exists] at hP
    rw [h_tendsto P hP, hφt, mul_zero]
    exact (Finset.sum_eq_zero fun i _ => by simp only [valuation_indicator_function_linear_recurrence_and_polynomial_bounds, hP i, ↓reduceIte]).symm

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
