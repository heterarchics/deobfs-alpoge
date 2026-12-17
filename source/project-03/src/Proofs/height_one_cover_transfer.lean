module
public import Proofs.transcendence_basis_decomposition
public import Proofs.exterior_power_derivations
public import Proofs.matrix_shift_polynomial_integrality
public import Proofs.adjoin_evaluation_injectivity
public import Proofs.local_valuation_approx
public import Proofs.height_one_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.local_valuation_approximation_adjoin
open NumberField IsDedekindDomain MvPolynomial

variable {g M : ℕ} {hM : 0 < M} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}

theorem map_at_special_point_is_one (hρ : ρ (X (zero_cocycle hM)) ≠ 0) :
    normalized_evaluation hM ρ (zero_cocycle hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem adjoin_range_is_top_local_valuation_approximation_adjoin : IntermediateField.adjoin L (Set.range (normalized_evaluation hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (intermediate_field_from_ratio hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem equivariant_map_sum_formula {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    [Algebra (intermediate_field_from_ratio hM ρ) K'] (j : L →+* L')
    (hj : (algebraMap L' K').comp j =
      (algebraMap (intermediate_field_from_ratio hM ρ) K').comp (algebraMap L (intermediate_field_from_ratio hM ρ)))
    (a : derivation_rank_kernel_structure g M → L) :
    sum_over_coefficient_times_generator hM ρ (fun c => j (a c)) = algebraMap (intermediate_field_from_ratio hM ρ) K'
      (∑ c, algebraMap L (intermediate_field_from_ratio hM ρ) (a c) * normalized_evaluation hM ρ c) := by
  simp only [sum_over_coefficient_times_generator, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← RingHom.comp_apply (algebraMap L' K') j, hj, RingHom.comp_apply]

theorem equivariant_map_explicit_sum (a : derivation_rank_kernel_structure g M → L) :
    sum_over_coefficient_times_generator hM ρ (L' := L) (K' := intermediate_field_from_ratio hM ρ) a =
      ∑ c, algebraMap L (intermediate_field_from_ratio hM ρ) (a c) * normalized_evaluation hM ρ c := by
  simp [sum_over_coefficient_times_generator]

theorem indicator_single_times_rho_eq_one (hρ : ρ (X (zero_cocycle hM)) ≠ 0) :
    ∑ c, algebraMap L (intermediate_field_from_ratio hM ρ)
      (if c = zero_cocycle hM then 1 else 0) * normalized_evaluation hM ρ c = 1 := by
  simp [apply_ite, ite_mul, map_at_special_point_is_one hρ]

theorem main_result_internal (hA : matrix_shift_integrality) (hP : primitive_element_separating_local_valuation_approximation_adjoin_3) (hU : valuation_approximation_2)
    (hG : height_bounds_product_formula) : local_valuation_approximation_adjoin := by
  intro h_intro_24 _ h_bound_22 _ g M hM L _ _ F _ _ ρ δ hρ total_coeff_degree halg pred_trace
  obtain ⟨A_monotone_in_k_bounded_matrix_rational_approximation, hind, hint⟩ := hA L (intermediate_field_from_ratio hM ρ) g _ (normalized_evaluation hM ρ)
    adjoin_range_is_top_local_valuation_approximation_adjoin pred_trace
  obtain ⟨u, hu⟩ : ∃ u : Fin g → intermediate_field_from_ratio hM ρ,
      u = fun j => ∑ c, algebraMap L _ (A_monotone_in_k_bounded_matrix_rational_approximation j c) * normalized_evaluation hM ρ c := ⟨_, rfl⟩
  rw [← hu] at hind hint
  let a' : Fin (g + 1) → derivation_rank_kernel_structure g M → L :=
    Fin.cons (fun c => if c = zero_cocycle hM then 1 else 0) A_monotone_in_k_bounded_matrix_rational_approximation
  have h_form_2 : ∑ c, algebraMap L (intermediate_field_from_ratio hM ρ) (a' 0 c) * normalized_evaluation hM ρ c = 1 :=
    indicator_single_times_rho_eq_one hρ
  have h_sum_relation : ∀ i, ∑ c, algebraMap L (intermediate_field_from_ratio hM ρ) (a' i.succ c) *
      normalized_evaluation hM ρ c = u i := fun i => by simp [a', hu]
  have hu' : (fun i : Fin g => sum_over_coefficient_times_generator hM ρ (L' := L) (K' := intermediate_field_from_ratio hM ρ)
      (a' i.succ) / sum_over_coefficient_times_generator hM ρ (a' 0)) = u := by
    funext i
    rw [equivariant_map_explicit_sum, equivariant_map_explicit_sum, h_form_2, div_one, h_sum_relation]
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u))
      (intermediate_field_from_ratio hM ρ) := by
    have h := (total_coeff_degree L (intermediate_field_from_ratio hM ρ) a' (by simp) (by rw [hu']; exact hind)).1
    rwa [hu'] at h
  have product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis L u := by
    obtain ⟨x, hx⟩ := pred_trace
    exact hind.isTranscendenceBasis_of_trdeg_le_of_finite hx.cardinalMk_eq_trdeg.ge
  obtain ⟨θ, f, A, B, D, hadj, h_nat_degree_bound_3, bounded_integral_power_and_root, h_bezout, hD⟩ := hP L _ g u hind hfin
  obtain ⟨S, hS⟩ := hG L (intermediate_field_from_ratio hM ρ) g u θ f A B D (derivation_rank_kernel_structure g M)
    (Fin g × derivation_rank_kernel_structure g M) (normalized_evaluation hM ρ) (fun p => A_monotone_in_k_bounded_matrix_rational_approximation p.1 p.2) product_valuation_bound_relation_valuation_construction halg hadj bounded_integral_power_and_root hD
    hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hc : commuting_square_compatible b (algebraMap L (intermediate_field_from_ratio hM ρ)) (algebraMap L' K')
      (algebraMap (intermediate_field_from_ratio hM ρ) K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨aeval_injective, obtain_second_component, h_aeval_zero_11, hf, hB', h_obtain_mid, h_last_3, he, hs⟩ :=
    hS L' K' b (algebraMap _ K') hc w' hw'
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap (intermediate_field_from_ratio hM ρ) K').comp
    (algebraMap L (intermediate_field_from_ratio hM ρ))).toAlgebra
  haveI : IsScalarTower L (intermediate_field_from_ratio hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hj x).symm
  let a'' : Fin (g + 1) → derivation_rank_kernel_structure g M → L' := fun i c => b (a' i c)
  have h_linear_map_3 : ∀ i, sum_over_coefficient_times_generator hM ρ (K' := K') (a'' i) = algebraMap _ K'
      (∑ c, algebraMap L (intermediate_field_from_ratio hM ρ) (a' i c) * normalized_evaluation hM ρ c) :=
    fun i => equivariant_map_sum_formula b hj (a' i)
  have hT : (fun i : Fin g => sum_over_coefficient_times_generator hM ρ (K' := K') (a'' i.succ) /
      sum_over_coefficient_times_generator hM ρ (K' := K') (a'' 0)) = algebraMap _ K' ∘ u := by
    funext i
    rw [h_linear_map_3, h_linear_map_3, h_form_2, map_one, div_one, h_sum_relation]
    rfl
  have htop := exterior_power_derivations.adjoin_range_is_top_exterior_power_derivations b hc
  have h_finite_dim : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap _ K' ∘ u))) K' := by
    have h := (total_coeff_degree L' K' a'' htop (by rw [hT]; exact aeval_injective)).1
    rwa [hT] at h
  obtain ⟨O, obtain_witness_3_2, h_extension_5, hrank⟩ := h_intro_24 L' K' g (algebraMap _ K' ∘ u) w' aeval_injective
    (Algebra.IsAlgebraic.of_finite _ _)
  have h_map_mul_add : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) h_bezout
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨complex_sign_to_zmod2, hres⟩ := hU L' K' g (algebraMap _ K' ∘ u) (algebraMap _ K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O obtain_second_component (h_nat_degree_bound_3.map _) h_aeval_zero_11 h_map_mul_add
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using h_obtain_mid d)
    (by obtain ⟨d, hd⟩ := h_last_3; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    obtain_witness_3_2 h_extension_5 hrank
  obtain ⟨O', ho_prime_exists, eventually_near_zero⟩ := h_bound_22 L' K' g w' O (algebraMap _ K' ∘ u) aeval_injective h_finite_dim obtain_witness_3_2 complex_sign_to_zmod2 hres
  refine ⟨a'', 0, 1, O', by simp, ?_, ?_, ?_, ?_⟩
  · intro i c
    refine Fin.cases ?_ (fun i => ?_) i
    · by_cases h : c = zero_cocycle hM <;> simp [a'', a', h]
    · simpa [a'', a'] using he (i, c)
  · rw [h_linear_map_3, h_form_2, map_one]
    exact one_ne_zero
  · intro c
    rw [h_linear_map_3, h_form_2, map_one, div_one, ← SetLike.mem_coe, ho_prime_exists]
    exact hs O obtain_witness_3_2 c
  · convert eventually_near_zero using 1
    rw [← hT]
    funext i
    simp

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.local_valuation_approximation_adjoin

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer

public theorem main_result_public_height_one_spectrum_transfer_2 : local_valuation_approximation_adjoin :=
  local_valuation_approximation_adjoin.main_result_internal local_valuation_approximation_adjoin.span_to_transcendence_basis_existence_main local_valuation_approximation_adjoin.primitive_element_separating_local_valuation_approximation_adjoin_2
    local_valuation_approximation_adjoin.local_valuation_approximation_unconditional local_valuation_approximation_adjoin.main_result_local_valuation_approximation_adjoin

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer
