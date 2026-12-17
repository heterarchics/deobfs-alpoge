module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open smooth_frame_approximation_height_bounds valuation_independence_main_theorems NumberField
open scoped nonZeroDivisors

namespace integral_exterior_forms

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem zero_form_is_integral (O : Set K) : differential_form_generated_by L O (0 : ⋀[K]^g Ω[K⁄L]) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem integral_closed_under_addition {O : Set K} {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : differential_form_generated_by L O ω₁)
    (h₂ : differential_form_generated_by L O ω₂) : differential_form_generated_by L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem integral_closure_smul_mul {O : Set K} (hO : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {t : K} (ht : t ∈ O)
    {ω : ⋀[K]^g Ω[K⁄L]} (h : differential_form_generated_by L O ω) : differential_form_generated_by L O (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨hO _ ht _ (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

variable [NumberField L]

def exterior_power_submodule (ω : ⋀[K]^g Ω[K⁄L]) : Submodule (𝓞 L) L where
  carrier := integral_form_conductor_set L (𝓞 L) ω
  zero_mem' := fun O _ _ => by
    rw [map_zero, zero_smul]
    exact zero_form_is_integral _
  add_mem' := fun {c₁ c₂} h₁ h₂ O hO hR => by
    rw [map_add, add_smul]
    exact integral_closed_under_addition (h₁ O hO hR) (h₂ O hO hR)
  smul_mem' := fun r {c} h O hO hR => by
    rw [Algebra.smul_def, map_mul, mul_smul]
    exact integral_closure_smul_mul (fun x hx y hy => O.mul_mem hx hy) (hR r) (h O hO hR)

end integral_exterior_forms

open integral_exterior_forms in
public theorem combined_properties_imply_height_bound : verification_structure_A → height_bound_via_coefficients := by
  intro k L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m n H H' hn hcov hloc hstab hH
  have scaled_bound_lower : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set N := (exterior_power_submodule (L := L) (K := K) (m.canonical_kahler_generator L K)).map (LinearMap.mulLeft (𝓞 L) (n : L))
  have distinct_elements_with_same_image_belong_to_N : ∀ y, y ∈ N ↔ ∃ c ∈ integral_form_conductor_set L (𝓞 L) (m.canonical_kahler_generator L K), (n : L) * c = y := fun y =>
    Submodule.mem_map
  obtain ⟨c₀, hc₀, c_nonneg_x⟩ := k.nonzero_coefficient_instance L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m hcov
  have valuation_bound_submodule : N ≠ ⊥ := fun h => by
    have : (n : L) * c₀ ∈ N := (distinct_elements_with_same_image_belong_to_N _).mpr ⟨c₀, hc₀, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact mul_ne_zero scaled_bound_lower c_nonneg_x this
  have hbounds : weak_weight_structure a (N : Set L) (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rintro _ hy s
    obtain ⟨c, hc, rfl⟩ := (distinct_elements_with_same_image_belong_to_N _).mp hy
    simpa [map_mul, map_natCast] using hloc c hc s
  obtain ⟨I, hI0, hIN, total_coeff_degree⟩ := k.ideal_height_to_bound_instance L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m N H valuation_bound_submodule hbounds hstab
  have hnorm : FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 L)⁰ (n : L)⁻¹ * I) =
      ((n : ℚ) ^ Module.finrank ℚ L)⁻¹ * FractionalIdeal.absNorm I := by
    rw [map_mul, FractionalIdeal.absNorm_span_singleton,
      show (n : L)⁻¹ = algebraMap ℚ L (n : ℚ)⁻¹ by simp, Algebra.norm_algebraMap, abs_of_nonneg (by positivity),
      inv_pow]
  have abs_norm_pos : 0 < FractionalIdeal.absNorm I :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0))
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨FractionalIdeal.spanSingleton _ (n : L)⁻¹ * I, ?_, ?_, ?_⟩
  · intro h
    have h' := hnorm
    rw [h, map_zero] at h'
    have : (0 : ℚ) < ((n : ℚ) ^ Module.finrank ℚ L)⁻¹ * FractionalIdeal.absNorm I := by positivity
    linarith
  · ext y
    rw [SetLike.mem_coe, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (distinct_elements_with_same_image_belong_to_N z).mp (hIN ▸ hz : z ∈ (N : Set L))
      rwa [inv_mul_cancel_left₀ scaled_bound_lower]
    · intro hy
      refine ⟨(n : L) * y, ?_, (inv_mul_cancel_left₀ scaled_bound_lower y).symm⟩
      rw [← SetLike.mem_coe, hIN]
      exact (distinct_elements_with_same_image_belong_to_N _).mpr ⟨y, hy, rfl⟩
  · have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
    rw [hnorm, Rat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast abs_norm_pos.ne'), Rat.cast_inv, Rat.cast_pow,
      Real.log_inv, Real.log_pow, Rat.cast_natCast, add_div, neg_div, mul_div_cancel_left₀ _ hd.ne'] at *
    linarith

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
