import Proofs.number_field_counting_bounds_3

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2.adjoin_root_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds NumberField Module IntermediateField
  Polynomial malle_conjecture_number_field_counting

variable {K : Type} [Field K] [Algebra K (AlgebraicClosure ℚ)] {l : ℕ} {z : K}
  {θ : AlgebraicClosure ℚ}

theorem root_of_z_is_integral (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : IsIntegral K θ :=
  IsIntegral.of_pow hl (h ▸ isIntegral_algebraMap)

theorem adjoin_degree_bound_adjoin_simple_root (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : finrank K K⟮θ⟯ ≤ l := by
  rw [adjoin.finrank (root_of_z_is_integral hl h)]
  have hd := minpoly.degree_le_of_ne_zero (A := K) θ (X_pow_sub_C_ne_zero hl z)
    (by simp [h])
  have := Polynomial.natDegree_le_natDegree hd
  rwa [natDegree_X_pow_sub_C] at this

theorem adjoin_finite_dimensional_adjoin_simple_root (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional K K⟮θ⟯ :=
  adjoin.finiteDimensional (root_of_z_is_integral hl h)

theorem adjoin_simple_gen_top (θ : AlgebraicClosure ℚ) : K⟮AdjoinSimple.gen K θ⟯ = ⊤ := by
  have is_unit_preserved_under_ring_map : (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val = K⟮θ⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : AlgebraicClosure ℚ) ∈ (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val := by
    rw [is_unit_preserved_under_ring_map]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [show y = x from Subtype.ext hyx] at hy

variable [NumberField K]

theorem adjoin_is_number_field (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : NumberField K⟮θ⟯ :=
  have := adjoin_finite_dimensional_adjoin_simple_root hl h
  NumberField.of_module_finite K _

variable [IsScalarTower ℚ K (AlgebraicClosure ℚ)]

def intermediate_field_restrict_scalars_equiv (E : IntermediateField K (AlgebraicClosure ℚ)) :
    E ≃+* E.restrictScalars ℚ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem adjoin_finite_over_rat (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional ℚ ((K⟮θ⟯).restrictScalars ℚ) :=
  have := adjoin_is_number_field hl h
  (NumberField.of_ringEquiv _ _ (intermediate_field_restrict_scalars_equiv K⟮θ⟯)).to_finiteDimensional

def number_field_from_adjoin_construction (hl : 0 < l) (z : K) (h : θ ^ l = algebraMap K _ z) : finite_dim_number_field :=
  ⟨(K⟮θ⟯).restrictScalars ℚ, adjoin_finite_over_rat hl h⟩

def adjoin_alg_equiv_restrict (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : K⟮θ⟯ ≃ₐ[ℚ] (number_field_from_adjoin_construction hl z h).1 :=
  AlgEquiv.ofRingEquiv (f := intermediate_field_restrict_scalars_equiv K⟮θ⟯) fun x => by
    rw [eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ _)]
    exact map_ratCast _ x

theorem discr_adjoin_eq_restrict (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) [NumberField K⟮θ⟯] :
    discr (number_field_from_adjoin_construction hl z h).1 = discr K⟮θ⟯ :=
  (discr_eq_discr_of_algEquiv _ (adjoin_alg_equiv_restrict hl h)).symm

theorem discr_prime_divisibility (root : valuation_radical_condition.galois_discriminant_divisibility.derivative_minpoly_valuation) (hl : 0 < l) {m : ℕ}
    (hz : z ≠ 0) (hout : valuation_radical_condition.galois_discriminant_divisibility.is_l_th_power_locally m l z)
    (hD : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) (h : θ ^ l = algebraMap K _ z) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr (number_field_from_adjoin_construction hl z h).1 → p ∣ l * m := by
  intro p hp hpd
  have := adjoin_is_number_field hl h
  rw [discr_adjoin_eq_restrict hl h] at hpd
  rcases root K K⟮θ⟯ m l p z (AdjoinSimple.gen K θ) hz (Subtype.ext h)
      (adjoin_simple_gen_top θ) hout hp hpd
    with h1 | h1
  · exact h1
  · exact Dvd.dvd.mul_left (hD p hp h1) l

open Classical in
theorem count_equal_adjoin_bound (roots : valuation_radical_condition.galois_discriminant_divisibility.root_ratio_bound) {ι : Type} [Fintype ι]
    (hl : 0 < l) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
    {θ : ι → AlgebraicClosure ℚ}
    (hθ : ∀ i, θ i ^ l = algebraMap K _ (z i)) (i₀ : ι) :
    (Finset.univ.filter fun i => number_field_from_adjoin_construction hl (z i) (hθ i) = number_field_from_adjoin_construction hl (z i₀) (hθ i₀)).card ≤
        l ^ l := by
  set s := Finset.univ.filter fun i => number_field_from_adjoin_construction hl (z i) (hθ i) = number_field_from_adjoin_construction hl (z i₀) (hθ i₀)
  have := adjoin_finite_dimensional_adjoin_simple_root hl (hθ i₀)
  have hmem : ∀ i ∈ s, θ i ∈ K⟮θ i₀⟯ := fun i hi => by
    have h1 : K⟮θ i⟯ = K⟮θ i₀⟯ :=
      restrictScalars_injective ℚ (congrArg Subtype.val (Finset.mem_filter.1 hi).2)
    exact h1 ▸ mem_adjoin_simple_self K (θ i)
  have kernel_nonzero : ∀ i, θ i ≠ 0 := fun i h0 => hz i ((algebraMap K (AlgebraicClosure ℚ)).injective
    (by rw [← hθ i, h0, zero_pow hl.ne', map_zero]))
  let θ' : s → K⟮θ i₀⟯ := fun i => ⟨θ i, hmem i i.2⟩
  have hcard := roots K K⟮θ i₀⟯ s l θ' hl
    (fun i => ⟨fun h0 => kernel_nonzero i (congrArg Subtype.val h0), z i, Subtype.ext (hθ i).symm⟩)
    (fun i j ⟨y, hy⟩ => Subtype.ext (hdist i j ⟨y, (algebraMap K (AlgebraicClosure ℚ)).injective (by
      have h2 : algebraMap K (AlgebraicClosure ℚ) y = θ i / θ j := congrArg Subtype.val hy
      rw [map_mul, map_pow, h2, ← hθ i, ← hθ j, div_pow]
      field_simp [pow_ne_zero l (kernel_nonzero j)])⟩))
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ l ^ finrank K K⟮θ i₀⟯ := hcard
    _ ≤ l ^ l := Nat.pow_le_pow_right hl (adjoin_degree_bound_adjoin_simple_root hl (hθ i₀))

theorem kummer_extension_degree_formula (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (number_field_from_adjoin_construction hl z h).1 = finrank ℚ K * finrank K K⟮θ⟯ := by
  have := adjoin_finite_dimensional_adjoin_simple_root hl h
  rw [← (adjoin_alg_equiv_restrict hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]

theorem real_power_root_inequality {l : ℝ} (hl : 1 ≤ l) (g : ℕ) : l ^ (1 / (g + 1 : ℝ)) ≤ l := by
  calc l ^ (1 / (g + 1 : ℝ)) ≤ l ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hl
            (div_le_one_of_le₀ (by linarith [g.cast_nonneg (α := ℝ)])
          (by positivity))
    _ = l := Real.rpow_one l

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2.adjoin_root_degree_bounds

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds NumberField Module malle_conjecture_number_field_counting
  adjoin_root_degree_bounds

theorem bounded_cardinality_counting_ramified_primes : bounded_cardinality_from_ramified_prime_counting := by
  intro C root roots valuation_in_adjoin_is_base_field d l g hl K ι _ _ _ m z hd hm hD hz hdist
  classical
  have := NumberField.isAlgebraic K
  let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure ℚ) := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (AlgebraicClosure ℚ) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure ℚ) (z i)) hl
  have finrank_pos_2 : 0 < d := hd ▸ Module.finrank_pos
  set ε : ℝ := 1 / (g + 1 : ℝ)
  let Φ : ι → finite_dim_number_field := fun i => adjoin_root_degree_bounds.number_field_from_adjoin_construction hl (z i) (hθ i)
  let T := Finset.univ.image Φ
  have last_component_2 : ∀ b ∈ T, (Finset.univ.filter fun i => Φ i = b).card ≤ l ^ l := fun b hb => by
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hb
    exact adjoin_root_degree_bounds.count_equal_adjoin_bound roots hl (fun i => (hz i).1) hdist hθ i₀
  have hcard : Fintype.card ι ≤ T.card * l ^ l := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image Φ Finset.univ]
    exact Finset.sum_le_card_nsmul _ _ _ last_component_2
  have total_coeff_degree : ∀ F ∈ T, ∃ j ≤ l, finrank ℚ F.1 = d * j := fun F hF => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hF
    exact ⟨_, adjoin_root_degree_bounds.adjoin_degree_bound_adjoin_simple_root hl (hθ i),
        by rw [adjoin_root_degree_bounds.kummer_extension_degree_formula hl (hθ i), hd]⟩
  have hsub : ∀ j, ((T.filter fun F : finite_dim_number_field => finrank ℚ F.1 / d = j).card : ℝ) ≤
      C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    intro j
    obtain ⟨hfin, hle⟩ := valuation_in_adjoin_is_base_field (d * j) g (l * m) (Nat.mul_pos hl hm)
    refine le_trans ?_ hle
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun F hF => ?_) hfin)
    obtain ⟨h_obtain_2, h_scaled_product_cont⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    refine ⟨?_, ?_⟩
    · obtain ⟨k, -, hk⟩ := total_coeff_degree F h_obtain_2
      rw [hk, Nat.mul_div_cancel_left _ finrank_pos_2] at h_scaled_product_cont
      rw [hk, h_scaled_product_cont]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h_obtain_2
      exact adjoin_root_degree_bounds.discr_prime_divisibility root hl (hz i).1 (hz i).2 hD (hθ i)
  have hmaps : (T : Set finite_dim_number_field).MapsTo (fun F : finite_dim_number_field => finrank ℚ F.1 / d)
      (Finset.range (l + 1)) := by
    intro F hF
    obtain ⟨k, hk, h_diophantine_result⟩ := total_coeff_degree F (Finset.mem_coe.1 hF)
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [h_diophantine_result, Nat.mul_div_cancel_left _ finrank_pos_2]
    omega
  have hT : (T.card : ℝ) ≤ ∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => hsub j
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h_log_nonpos_2 : (l : ℝ) ^ ε ≤ l := adjoin_root_degree_bounds.real_power_root_inequality l_ne_one g
  have h1 : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := by exact_mod_cast hcard
  calc (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := h1
    _ ≤ (∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε) * (l : ℝ) ^ l := by gcongr
    _ = (l : ℝ) ^ l * (l : ℝ) ^ ε * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) *
        (m : ℝ) ^ ε := by
      rw [← Finset.sum_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    _ ≤ (l : ℝ) ^ l * l * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) * (m : ℝ) ^ ε := by gcongr
    _ = (derived_counting_constant C d l g : ℝ) * (m : ℝ) ^ ε := by
      simp [derived_counting_constant]

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2

end

end
