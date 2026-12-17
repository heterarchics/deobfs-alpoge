module
public import Proofs.gaussian_theta_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial MeasureTheory

private theorem exists_coprime_fraction_in_localization {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R)
    [p.IsPrime] [UniqueFactorizationMonoid (Localization.AtPrime p)] (s' t' : R) (ht' : t' ≠ 0) :
    ∃ s t : R, t ≠ 0 ∧ s * t' = t * s' ∧
      IsRelPrime (algebraMap R (Localization.AtPrime p) s)
        (algebraMap R (Localization.AtPrime p) t) := by
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime p)) :=
    IsLocalization.injective (S := Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hy : algebraMap R (Localization.AtPrime p) t' ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap R (Localization.AtPrime p))]
    exact hinj.ne ht'
  obtain ⟨t₀, s₀, d, hrel, hdt, hds⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hy
      (algebraMap R (Localization.AtPrime p) s')
  obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj p.primeCompl s₀
  obtain ⟨⟨c, v⟩, boolean_component_weight⟩ := IsLocalization.surj p.primeCompl t₀
  dsimp only at hu boolean_component_weight
  have hw : IsUnit (algebraMap R (Localization.AtPrime p) u *
      algebraMap R (Localization.AtPrime p) v) :=
    (IsLocalization.map_units (Localization.AtPrime p) u).mul
      (IsLocalization.map_units (Localization.AtPrime p) v)
  have hs : algebraMap R (Localization.AtPrime p) (a * v) =
      s₀ * (algebraMap R (Localization.AtPrime p) u * algebraMap R (Localization.AtPrime p) v) := by
    rw [map_mul, ← hu]
    ring
  have ht : algebraMap R (Localization.AtPrime p) (c * u) =
      t₀ * (algebraMap R (Localization.AtPrime p) u * algebraMap R (Localization.AtPrime p) v) := by
    rw [map_mul, ← boolean_component_weight]
    ring
  refine ⟨a * v, c * u, ?_, ?_, ?_⟩
  · intro h0
    apply hy
    rw [← hdt]
    have h1 : t₀ * (algebraMap R (Localization.AtPrime p) u *
        algebraMap R (Localization.AtPrime p) v) = 0 := by
      rw [← ht, h0, map_zero]
    rw [hw.mul_left_eq_zero] at h1
    rw [h1, mul_zero]
  · apply hinj
    simp only [map_mul]
    rw [← hu, ← boolean_component_weight, ← hdt, ← hds]
    ring
  · rw [hs, ht]
    exact (isRelPrime_mul_unit_right hw).mpr hrel.symm

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F]

private theorem nonzero_b_implies_nonzero_X {hM : 0 < M}
    {ρ : MvPolynomial (shift_pair g M) L →ₐ[L] F} {b : shift_pair g M}
    (hb : ratio_of_polynomial_generators hM ρ b ≠ 0) : ρ (X (zero_index_pair_gaussian_theta_transformations hM)) ≠ 0 := by
  intro h0
  apply hb
  apply Subtype.ext
  show ρ (X b) / ρ (X (zero_index_pair_gaussian_theta_transformations hM)) = 0
  rw [h0, div_zero]

private theorem nonzero_b_implies_X_maps_to_one {hM : 0 < M}
    {ρ : MvPolynomial (shift_pair g M) L →ₐ[L] F} {b : shift_pair g M}
    (hb : ratio_of_polynomial_generators hM ρ b ≠ 0) : ratio_of_polynomial_generators hM ρ (zero_index_pair_gaussian_theta_transformations hM) = 1 := by
  apply Subtype.ext
  show ρ (X (zero_index_pair_gaussian_theta_transformations hM)) / ρ (X (zero_index_pair_gaussian_theta_transformations hM)) = 1
  exact div_self (nonzero_b_implies_nonzero_X hb)

private theorem image_eq_adjoin_ratios (hM : 0 < M)
    (ρ : MvPolynomial (shift_pair g M) L →ₐ[L] F) :
    intermediate_field_from_ratio hM ρ = IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (zero_index_pair_gaussian_theta_transformations hM))) :=
  rfl

private theorem element_is_fraction_with_bounded_denominator {hM : 0 < M}
    {ρ : MvPolynomial (shift_pair g M) L →ₐ[L] F} {b : shift_pair g M}
    (hb : ratio_of_polynomial_generators hM ρ b ≠ 0) (r : intermediate_field_from_ratio hM ρ) :
    ∃ s t : adjoin_algebraic_and_ratios hM ρ b, t ≠ 0 ∧ r * t = s := by
  have h_siegel_exists := nonzero_b_implies_X_maps_to_one hb
  obtain ⟨x, hx⟩ := r
  have hK := image_eq_adjoin_ratios hM ρ
  have hx' : x ∈ IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (zero_index_pair_gaussian_theta_transformations hM))) := hK ▸ hx
  suffices h : ∀ (y : F) (hy : y ∈ IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (zero_index_pair_gaussian_theta_transformations hM)))), ∃ s t : adjoin_algebraic_and_ratios hM ρ b,
      t ≠ 0 ∧ (⟨y, hK.ge hy⟩ : intermediate_field_from_ratio hM ρ) * t = s from h x hx'
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨⟨ratio_of_polynomial_generators hM ρ c / ratio_of_polynomial_generators hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩,
      ⟨ratio_of_polynomial_generators hM ρ (zero_index_pair_gaussian_theta_transformations hM) / ratio_of_polynomial_generators hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨zero_index_pair_gaussian_theta_transformations hM, rfl⟩)⟩, ?_, ?_⟩
    · intro h
      have h' : ratio_of_polynomial_generators hM ρ (zero_index_pair_gaussian_theta_transformations hM) / ratio_of_polynomial_generators hM ρ b = 0 :=
        congrArg Subtype.val h
      rw [h_siegel_exists, one_div, inv_eq_zero] at h'
      exact hb h'
    · show ratio_of_polynomial_generators hM ρ c *
          (ratio_of_polynomial_generators hM ρ (zero_index_pair_gaussian_theta_transformations hM) / ratio_of_polynomial_generators hM ρ b) =
        ratio_of_polynomial_generators hM ρ c / ratio_of_polynomial_generators hM ρ b
      rw [h_siegel_exists, mul_one_div]
  | algebraMap a =>
    refine ⟨algebraMap L _ a, 1, one_ne_zero, ?_⟩
    rw [OneMemClass.coe_one, mul_one]
    rfl
  | add x y hx hy ihx ihy =>
    obtain ⟨s₁, t₁, ht₁, e₁⟩ := ihx
    obtain ⟨s₂, t₂, ht₂, e₂⟩ := ihy
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
    have hsum : (⟨x + y, hK.ge (add_mem hx hy)⟩ : intermediate_field_from_ratio hM ρ) =
        ⟨x, hK.ge hx⟩ + ⟨y, hK.ge hy⟩ := rfl
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [hsum, ← e₁, ← e₂]
    ring
  | inv x hx ih =>
    obtain ⟨s, t, ht, e⟩ := ih
    have hinv : (⟨x⁻¹, hK.ge (inv_mem hx)⟩ : intermediate_field_from_ratio hM ρ) = (⟨x, hK.ge hx⟩)⁻¹ :=
      rfl
    by_cases hX : (⟨x, hK.ge hx⟩ : intermediate_field_from_ratio hM ρ) = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hinv, hX, inv_zero, zero_mul, ZeroMemClass.coe_zero]
    · refine ⟨t, s, ?_, ?_⟩
      · intro hs
        rw [hs, ZeroMemClass.coe_zero] at e
        rcases mul_eq_zero.mp e with h | h
        · exact hX h
        · exact ht (ZeroMemClass.coe_eq_zero.mp h)
      · rw [hinv, ← e, ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
  | mul x y hx hy ihx ihy =>
    obtain ⟨s₁, t₁, ht₁, e₁⟩ := ihx
    obtain ⟨s₂, t₂, ht₂, e₂⟩ := ihy
    refine ⟨s₁ * s₂, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
    have H_product_rule : (⟨x * y, hK.ge (mul_mem hx hy)⟩ : intermediate_field_from_ratio hM ρ) =
        ⟨x, hK.ge hx⟩ * ⟨y, hK.ge hy⟩ := rfl
    simp only [MulMemClass.coe_mul]
    rw [H_product_rule, ← e₁, ← e₂]
    ring

theorem main_implication_hypothesis_proof : main_implication_hypothesis_gaussian_theta_transformations := by
  intro h g
  obtain ⟨M₀, h_continuous_bound, h_bound_m⟩ := h g
  refine ⟨M₀, h_continuous_bound, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ hφ finrank_eq_3 theta_shift_ne_zero h_cone_admissibility r hr
  obtain ⟨hfac, hcop⟩ := h_bound_m M hM hdvd
  have hb : ratio_of_polynomial_generators hM ρ b ≠ 0 := by
    intro h0
    have h1 := h_cone_admissibility b
    rw [div_self theta_shift_ne_zero] at h1
    have h2 : (⟨ratio_of_polynomial_generators hM ρ b / ratio_of_polynomial_generators hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : adjoin_algebraic_and_ratios hM ρ b) = 0 :=
      Subtype.ext (show ratio_of_polynomial_generators hM ρ b / ratio_of_polynomial_generators hM ρ b = 0 by
        rw [h0, div_zero])
    rw [h2, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s', t', ht', e'⟩ := element_is_fraction_with_bounded_denominator hb r
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have := hfac τ hτ L i y hy F ρ hρ b φ hφ
  obtain ⟨s, t, ht, modular_form_norm_estimates, hrel⟩ := exists_coprime_fraction_in_localization (RingHom.ker φ) s' t' ht'
  have weighted_sum_bound_sieve_approximation_implications : (t : intermediate_field_from_ratio hM ρ) ≠ 0 := fun h0 => ht (ZeroMemClass.coe_eq_zero.mp h0)
  have ratio_in_adjoin : (t' : intermediate_field_from_ratio hM ρ) ≠ 0 :=
    fun h0 => ht' (ZeroMemClass.coe_eq_zero.mp h0)
  have monic_root_height_bound : r * t = s := by
    apply mul_right_cancel₀ ratio_in_adjoin
    have h3 := congrArg (fun a : adjoin_algebraic_and_ratios hM ρ b => (a : intermediate_field_from_ratio hM ρ)) modular_form_norm_estimates
    simp only [MulMemClass.coe_mul] at h3
    rw [h3, ← e']
    ring
  refine ⟨s, t, hcop τ hτ L i y hy F ρ hρ b φ hφ z₀ finrank_eq_3 theta_shift_ne_zero h_cone_admissibility s t ht hrel ?_, monic_root_height_bound⟩
  obtain ⟨H, U, hU, hz, hH, hae⟩ := hr
  refine ⟨H, U, hU, hz, hH, ?_⟩
  have hst : (s : intermediate_field_from_ratio hM ρ) / (t : intermediate_field_from_ratio hM ρ) = r := by
    rw [div_eq_iff weighted_sum_bound_sieve_approximation_implications, monic_root_height_bound]
  rw [hst]
  exact hae

end bounded_height_framework.gaussian_theta_transformations
