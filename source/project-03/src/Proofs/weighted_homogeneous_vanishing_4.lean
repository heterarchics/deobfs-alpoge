module
public import Proofs.mv_polynomial_ideal_membership

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aeval_split_sum_eval (P : structure_weighted_generators g M) (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) :
    aeval P.eval_map_cyclotomic_quotient_ring_construction (int_to_ring_map ℚ G) = aeval P.eval_map_cyclotomic_quotient_ring_construction G := by
  change aeval P.eval_map_cyclotomic_quotient_ring_construction (map (algebraMap ℤ ℚ) G) = _
  exact aeval_map_algebraMap ℚ _ _

private theorem clear_denominators_simultaneous_vanishing_lift {τ : Type} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ, int_to_ring_map ℚ z = C (N : ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [int_to_ring_map, map_monomial, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, C (N₂ : ℤ) * z₁ + C (N₁ : ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, e₁, e₂, int_to_ring_map, map_C, map_C]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring

private theorem weighted_hom_component_commutes_with_map {τ : Type} (w : τ → ℕ) (m : ℕ)
    (z : MvPolynomial τ ℤ) :
    int_to_ring_map ℚ (weightedHomogeneousComponent w m z) = weightedHomogeneousComponent w m (int_to_ring_map ℚ z) := by
  ext e
  simp only [int_to_ring_map, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem weighted_hom_component_vanishes (P : structure_weighted_generators g M)
    {k : MvPolynomial P.witt_polynomial_data_index_type ℚ} (hk : aeval P.eval_map_cyclotomic_quotient_ring_construction k = 0) (m : ℕ) :
    aeval P.eval_map_cyclotomic_quotient_ring_construction (weightedHomogeneousComponent P.action_2 m k) = 0 := by
  obtain ⟨N, hN, z, hz⟩ := clear_denominators_simultaneous_vanishing_lift k
  have norm_nonneg_z : z ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
    rw [structure_weighted_generators.homogeneous_vanishing_ideal_matrix_quadratic_forms, RingHom.mem_ker, ← aeval_split_sum_eval, hz, map_mul, hk, mul_zero]
  have h := P.weighted_component_preserves_ideal norm_nonneg_z m
  rw [structure_weighted_generators.homogeneous_vanishing_ideal_matrix_quadratic_forms, RingHom.mem_ker, ← aeval_split_sum_eval, weighted_hom_component_commutes_with_map, hz,
    weightedHomogeneousComponent_C_mul, map_mul, aeval_C] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact (map_ne_zero (algebraMap ℚ (fraction_ring_of_integral_domain g))).mpr (Nat.cast_ne_zero.mpr hN.ne')

private theorem weighted_homog_zero_component_of_product {τ : Type} {w : τ → ℕ} {T : MvPolynomial τ ℚ} {d : ℕ}
    (hT : T.IsWeightedHomogeneous w d) (hd : 0 < d) (y : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w 0 (T * y) = 0 := by
  classical
  ext e
  have hz : (0 : MvPolynomial τ ℚ).coeff e = 0 := by simp
  rw [coeff_weightedHomogeneousComponent, hz, coeff_mul]
  split_ifs with he
  · refine Finset.sum_eq_zero fun index_map_fin2_to_fin7 hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : T.coeff index_map_fin2_to_fin7.1 = 0
    · rw [ha, zero_mul]
    · have h1 : Finsupp.weight w index_map_fin2_to_fin7.1 = d := hT ha
      have h2 : Finsupp.weight w index_map_fin2_to_fin7.1 + Finsupp.weight w index_map_fin2_to_fin7.2 = 0 := by rw [← map_add, hab, he]
      omega
  · rfl

private theorem constructed_poly_is_weighted_homogeneous (P : structure_weighted_generators g M)
    (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) :
    (int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := P.η) σ₀)).IsWeightedHomogeneous P.action_2 (4 ^ g) := by
  have h := IsWeightedHomogeneous.prod (w := P.action_2) Finset.univ
    (fun s => (X (Sum.inl (σ₀ s)) : MvPolynomial P.witt_polynomial_data_index_type ℚ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℚ P.action_2 (Sum.inl (σ₀ s))
  have hcard : Fintype.card (derivation_rank_kernel_structure g 2) = 4 ^ g := by
    simp only [derivation_rank_kernel_structure, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] at h
  simpa [monomial_product_gaussian_theta_transformations, int_to_ring_map, map_prod] using h

theorem nonvanishing_of_regularized_sum {P : structure_weighted_generators g M} {m : ℕ} (f : Fin m → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hf : ∀ j, f j ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) (h_deformation : ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) (n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ)
    (hreg : ∀ x, int_to_ring_map ℚ (polynomial_from_integer_function (η := P.η) n) * x ∈ extended_ideal_span P f σ₀ → x ∈ extended_ideal_span P f σ₀) :
    weighted_sum_element_gaussian_theta_transformations M n ≠ 0 := by
  intro h0
  have hch : polynomial_from_integer_function (η := P.η) n ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
    rw [structure_weighted_generators.homogeneous_vanishing_ideal_matrix_quadratic_forms, RingHom.mem_ker, P.aeval_polynomial_sum, h0, map_zero]
  obtain ⟨N, hN, obtain_witness_5⟩ := h_deformation _ hch
  have h1 : int_to_ring_map ℚ (N • polynomial_from_integer_function (η := P.η) n) ∈ extended_ideal_span P f σ₀ := by
    have h := Ideal.mem_map_of_mem (int_to_ring_map ℚ) obtain_witness_5
    rw [Ideal.map_span] at h
    refine Ideal.span_mono ?_ h
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨some j, rfl⟩
  rw [map_nsmul] at h1
  have h2 := Submodule.smul_of_tower_mem _ ((N : ℚ)⁻¹) h1
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN.ne')] at h2
  have house_one_le_one_house_function_and_theta_polynomials : (1 : MvPolynomial P.witt_polynomial_data_index_type ℚ) ∈ extended_ideal_span P f σ₀ := hreg 1 (by rwa [mul_one])
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp house_one_le_one_house_function_and_theta_polynomials
  rw [Fintype.sum_option] at hc
  have hw := congrArg (fun p => aeval P.eval_map_cyclotomic_quotient_ring_construction (weightedHomogeneousComponent P.action_2 0 p)) hc
  simp only [map_add, map_sum] at hw
  rw [(isWeightedHomogeneous_one (R := ℚ) P.action_2).weightedHomogeneousComponent_same, map_one] at hw
  have hT : weightedHomogeneousComponent P.action_2 0
      (c none * Option.elim none (int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := P.η) σ₀)) fun j => int_to_ring_map ℚ (f j)) = 0 := by
    rw [Option.elim_none, mul_comm]
    exact weighted_homog_zero_component_of_product (constructed_poly_is_weighted_homogeneous P σ₀)
      (by positivity) _
  have left_kernel_of_one_minus_eps : ∀ j, aeval P.eval_map_cyclotomic_quotient_ring_construction (weightedHomogeneousComponent P.action_2 0
      (c (some j) * Option.elim (some j) (int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := P.η) σ₀)) fun j => int_to_ring_map ℚ (f j))) = 0 := by
    intro j
    refine weighted_hom_component_vanishes P ?_ 0
    rw [Option.elim_some, map_mul, aeval_split_sum_eval, RingHom.mem_ker.mp (hf j), mul_zero]
  simp only [hT, map_zero, zero_add, left_kernel_of_one_minus_eps, Finset.sum_const_zero] at hw
  exact one_ne_zero hw.symm

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
