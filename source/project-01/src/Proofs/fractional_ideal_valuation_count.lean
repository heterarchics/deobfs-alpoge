module
public import Proofs.valuation_weight_link
public import Proofs.valuation_subring_uniqueness_3

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

section Count
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem count_span_singleton_eq_valuation {x : L} (hx : x ≠ 0) :
    count L w (spanSingleton (𝓞 L)⁰ x) = valuation_log_gaussian_theta_transformations w x := by
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ x
  have hd : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hn : n ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  have h : spanSingleton (𝓞 L)⁰ (IsLocalization.mk' L n d) =
      spanSingleton (𝓞 L)⁰ ((algebraMap (𝓞 L) L d)⁻¹) * ((Ideal.span {n} : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, IsFractionRing.mk'_eq_div, div_eq_mul_inv,
      mul_comm]
  rw [count_well_defined L w (spanSingleton_ne_zero_iff.2 hx) h]
  unfold valuation_log_gaussian_theta_transformations
  rw [HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
    WithZero.log_div WithZero.exp_ne_zero WithZero.exp_ne_zero, WithZero.log_exp, WithZero.log_exp]
  ring

theorem count_fractional_ideal_le_valuation {I : FractionalIdeal (𝓞 L)⁰ L} {x : L} (hx : x ∈ I) (hx0 : x ≠ 0) :
    count L w I ≤ valuation_log_gaussian_theta_transformations w x := by
  rw [← count_span_singleton_eq_valuation w hx0]
  exact count_mono L w (spanSingleton_ne_zero_iff.2 hx0) (spanSingleton_le_iff_mem.2 hx)

end Count

section Regular
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {O : Subalgebra (𝓞 L) K}

theorem integral_closed_under_addition {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : differential_form_generated_by L O ω₁) (h₂ : differential_form_generated_by L O ω₂) :
    differential_form_generated_by L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem integral_closure_smul_mul {x : K} {ω : ⋀[K]^g Ω[K⁄L]} (hx : x ∈ O) (h : differential_form_generated_by L O ω) :
    differential_form_generated_by L O (x • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => x * a j, f, fun j => ⟨mul_mem hx (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

end Regular

theorem differential_form_valuation_count_base_case : differential_form_valuation_count_bound := by
  intro L K _ _ _ _ g ω I hI0 s_param w
  classical
  by_contra hcon
  push_neg at hcon
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have h_w_nonneg : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have j_squared_eq_neg_one : I * W⁻¹ ≠ 0 := mul_ne_zero hI0 (inv_ne_zero h_w_nonneg)
  have count_decrement : count L w (I * W⁻¹) = count L w I - 1 := by
    rw [count_mul L w hI0 (inv_ne_zero h_w_nonneg), count_inv, count_self]
    ring
  have hIJ : I ≤ I * W⁻¹ := by
    have h1 : (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ W⁻¹ := by
      simpa using inv_anti_mono h_w_nonneg one_ne_zero coeIdeal_le_one
    calc I = I * 1 := (mul_one I).symm
      _ ≤ I * W⁻¹ := mul_right_mono h1
  have kernel_nonzero : I * W⁻¹ ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [count_decrement] at this
    omega
  obtain ⟨c', c'_witness, h_indicator_mul_eq⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIJ kernel_nonzero.symm)
  apply h_indicator_mul_eq
  have hmem : c' ∈ (I : Set L) := by
    rw [s_param]
    intro O eval_homogeneous_scaling_integral_nullstellensatz hint
    by_cases hO : ∀ y ∈ W⁻¹, algebraMap L K y ∈ O
    · refine FractionalIdeal.mul_induction_on c'_witness ?_ ?_
      · intro x hx y hy
        have hxI : x ∈ integral_form_conductor_set L (𝓞 L) ω := by
          rw [← s_param]
          exact hx
        rw [map_mul, mul_comm, mul_smul]
        exact integral_closure_smul_mul (hO y hy) (hxI O eval_homogeneous_scaling_integral_nullstellensatz hint)
      · intro a b ha hb
        rw [map_add, add_smul]
        exact integral_closed_under_addition ha hb
    · push_neg at hO
      obtain ⟨y, hy, h_key_input⟩ := hO
      have h_covering_5 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
        have key := formally_smooth_valuation_extension.valuation_subring_uniqueness_main L w ((valuation_subring_of_field_extension O eval_homogeneous_scaling_integral_nullstellensatz.1).comap (algebraMap L K))
          (fun r => hint r) (fun r hr x hx hrx => h_key_input ?_)
        · exact fun c => key c
        · have hyr := (mem_inv_iff h_w_nonneg).1 hy (r : L) ((mem_coeIdeal _).2 ⟨r, hr, rfl⟩)
          obtain ⟨s, hs⟩ := (mem_one_iff _).1 hyr
          have : y = (y * r) * x := by rw [mul_assoc, hrx, mul_one]
          rw [this, map_mul, ← hs]
          exact mul_mem (hint s) hx
      obtain ⟨c_in_o, scaling_span_integrality, hreg, hlt⟩ := hcon O eval_homogeneous_scaling_integral_nullstellensatz h_covering_5
      have h_ratio_bound_5 : c' ≠ 0 := fun h => h_indicator_mul_eq (h ▸ zero_mem _)
      have hle := count_fractional_ideal_le_valuation w c'_witness h_ratio_bound_5
      have hq : algebraMap L K (c' / c_in_o) ∈ O := (h_covering_5 _).2 ((valuation_le_one_iff_weight_nonneg w (div_ne_zero h_ratio_bound_5 scaling_span_integrality)).2
        (by rw [div_eq_mul_inv, normalized_valuation_mul _ h_ratio_bound_5 (inv_ne_zero scaling_span_integrality), weight_inv]; omega))
      have heq : algebraMap L K c' • ω = algebraMap L K (c' / c_in_o) • (algebraMap L K c_in_o • ω) := by
        rw [smul_smul, ← map_mul, div_mul_cancel₀ _ scaling_span_integrality]
      rw [heq]
      exact integral_closure_smul_mul hq hreg
  exact hmem

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
