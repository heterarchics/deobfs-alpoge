module
public import Proofs.dual_height_implication
public import Proofs.integral_closure_forms

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual NumberField IsDedekindDomain Module smooth_frame_approximation_height_bounds
open scoped NNReal ENNReal nonZeroDivisors

namespace prop_ideal_height_to_bound

theorem valuation_le_from_valuation_of_ring_hom {L : Type} [Field L] [NumberField L] {a : L →+* dual_algebraic_closure_Q} {s : ultrametric_data}
    {w : HeightOneSpectrum (𝓞 L)} (hs : s.good_bound_structure_ackermann_iterate_bounds_3 a w) {x y : L} (h : s.v (a x) ≤ s.v (a y)) :
    w.valuation L x ≤ w.valuation L y := by
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by
      have : s.v (a x) = 0 := le_antisymm (by simpa using h) zero_le'
      simpa using this
    simp [hx]
  · have hy' : 0 < s.v (a y) := zero_lt_iff.2 (by simpa using hy)
    have hwy : 0 < w.valuation L y := zero_lt_iff.2 (by simpa using hy)
    have h1 : s.v (a (x / y)) ≤ 1 := by rw [map_div₀, map_div₀]; exact (div_le_one₀ hy').2 h
    have h2 := (hs (x / y)).1 h1
    rwa [map_div₀, div_le_one₀ hwy] at h2

theorem nonneg_real_le_from_bounds {x y : ℝ≥0} {N : ℝ≥0∞} (h1 : 1 ≤ (y : ℝ≥0∞) * N) (h2 : (x : ℝ≥0∞) * N ≤ 1) : x ≤ y := by
  have valuation_bound_submodule : N ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h1
    exact absurd h1 (by norm_num)
  by_cases aeval_cone_gen_resultant : N = ⊤
  · subst aeval_cone_gen_resultant
    have hx : (x : ℝ≥0∞) = 0 := by
      by_contra kernel_nonzero
      rw [ENNReal.mul_top kernel_nonzero] at h2
      exact absurd h2 (by simp)
    rw [ENNReal.coe_eq_zero] at hx
    rw [hx]
    exact zero_le'
  · lift N to ℝ≥0 using aeval_cone_gen_resultant with n
    have h := h2.trans h1
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 (by simpa using valuation_bound_submodule))

theorem fractional_ideal_membership_by_valuations_fractional_ideal_valuations {L' : Type} [Field L'] [NumberField L'] {T : FractionalIdeal (𝓞 L')⁰ L'}
    (hT : T ≠ 0) {x : L'}
    (h : ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ T, w.valuation L' x ≤ w.valuation L' z) : x ∈ T := by
  have key : ∀ u ∈ T⁻¹, x * u ∈ (1 : FractionalIdeal (𝓞 L')⁰ L') := by
    intro u hu
    have complex_sign_to_zmod2 : ∀ w : HeightOneSpectrum (𝓞 L'), w.valuation L' (x * u) ≤ 1 := by
      intro w
      obtain ⟨z, hz, hxz⟩ := h w
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff hT).mp hu z hz)
      calc w.valuation L' (x * u) = w.valuation L' x * w.valuation L' u := map_mul _ _ _
        _ ≤ w.valuation L' z * w.valuation L' u := by gcongr
        _ = w.valuation L' (u * z) := by rw [map_mul, mul_comm]
        _ ≤ 1 := hr ▸ w.valuation_le_one r
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L') L' _ complex_sign_to_zmod2
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r, hr⟩
  have hle : FractionalIdeal.spanSingleton (𝓞 L')⁰ x * T⁻¹ ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro i hi u hu
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hi
    obtain ⟨r', hr'⟩ := (FractionalIdeal.mem_one_iff _).mp (key u hu)
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r * r', by rw [smul_mul_assoc, ← hr', Algebra.smul_def, map_mul]⟩
  have h_prod_ne_zero : FractionalIdeal.spanSingleton (𝓞 L')⁰ x ≤ T :=
    calc FractionalIdeal.spanSingleton (𝓞 L')⁰ x = FractionalIdeal.spanSingleton (𝓞 L')⁰ x * T⁻¹ * T := by
          rw [mul_assoc, inv_mul_cancel₀ hT, mul_one]
      _ ≤ 1 * T := by gcongr
      _ = T := one_mul T
  exact FractionalIdeal.spanSingleton_le_iff_mem.mp h_prod_ne_zero

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

theorem extension_of_fractional_ideal_preserves_abs_norm {J : FractionalIdeal (𝓞 L)⁰ L} (left_kernel_of_one_minus_eps : J ≠ 0) :
    ∃ J' : FractionalIdeal (𝓞 L')⁰ L', J' ≠ 0 ∧
      (∀ T : FractionalIdeal (𝓞 L')⁰ L', (∀ d ∈ J, algebraMap L L' d ∈ T) → J' ≤ T) ∧
      ((FractionalIdeal.absNorm J' : ℚ) : ℝ) = ((FractionalIdeal.absNorm J : ℚ) : ℝ) ^ finrank L L' := by
  obtain ⟨a, aI, ha, a_sq_le_j⟩ := FractionalIdeal.exists_eq_spanSingleton_mul J
  have haI : aI ≠ ⊥ := by
    rintro rfl
    apply left_kernel_of_one_minus_eps
    rw [a_sq_le_j, FractionalIdeal.coeIdeal_bot, mul_zero]
  have h_a_le_l : algebraMap (𝓞 L) L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr ha
  have hst : ∀ t : 𝓞 L, algebraMap (𝓞 L') L' (algebraMap (𝓞 L) (𝓞 L') t) =
      algebraMap L L' (algebraMap (𝓞 L) L t) := fun t => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine ⟨FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹) *
    ↑(aI.map (algebraMap (𝓞 L) (𝓞 L'))), ?_, ?_, ?_⟩
  · refine mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ((map_ne_zero _).mpr (inv_ne_zero h_a_le_l)))
      (FractionalIdeal.coeIdeal_ne_zero.mpr
        ((Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap.injective L L')).not.mpr haI))
  · intro T hT
    rw [FractionalIdeal.mul_le]
    intro i hi j hj
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hi
    obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hj
    rw [smul_mul_assoc]
    refine (T : Submodule (𝓞 L') L').smul_mem r ?_
    refine Submodule.span_induction
      (p := fun y _ => algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' y ∈ T) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨t, ht, rfl⟩
      rw [hst, ← map_mul]
      refine hT _ ?_
      rw [a_sq_le_j]
      exact FractionalIdeal.mem_singleton_mul.mpr ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
    · rw [map_zero, mul_zero]
      exact (T : Submodule (𝓞 L') L').zero_mem
    · intro x y _ _ hx hy
      rw [map_add, mul_add]
      exact (T : Submodule (𝓞 L') L').add_mem hx hy
    · intro c x _ hx
      have e : algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' (c • x) =
          c • (algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' x) := by
        rw [smul_eq_mul, map_mul, Algebra.smul_def]
        ring
      rw [e]
      exact (T : Submodule (𝓞 L') L').smul_mem c hx
  · rw [a_sq_le_j, map_mul, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.absNorm_span_singleton,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_algebraMap,
      smooth_frame_approximation_height_bounds.integrality_norm_valuation_bounds.finrank_ring_of_integers_extension]
    simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_natCast, Nat.cast_pow]
    rw [smooth_frame_approximation_height_bounds.integrality_norm_valuation_bounds.norm_abs_value_power_degree, mul_pow]
    norm_cast

end prop_ideal_height_to_bound

open prop_ideal_height_to_bound in
public theorem single_implication_main_result : single_implication_a_to_e := by
  intro hF L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m 𝔞 H depth_dist_bound homogeneous_poly_eval_bound_galois_valuation_analytic_structure hst
  classical
  obtain ⟨L₁, _, _, a₀, hm⟩ := hst
  obtain ⟨a₁, ha₁⟩ := (hF.dual_number_field_splitting_statement L a).2.2.2 L₁ a₀
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, hψ₁⟩ := (hF.error_term_basic_properties L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat).2 L₁ a₀ a₁ ha₁
  obtain ⟨ψ₁, h_psi1_prop, h_psi_bound_3, -⟩ := hψ₁ K₁ hK₁
  obtain ⟨I', h_intermediate_field, ideal_remainder, obtain_result_10⟩ := hm L₁ K₁ (RingHom.id L₁) (by rw [RingHom.id_comp]; exact hK₁)
  have existence_special_eigenvector : ∀ e, ψ₁ (algebraMap K K₁ e) = ψ e := fun e => congrArg (· e) h_psi_bound_3
  have hbasis : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L₁ (algebraMap K K₁ ∘ fun j => (m.coord j : K)) := by
    rw [(hF.dual_ring_homomorphism_compatibility_statement L₁ K₁ F a₁ ψ₁ h_psi1_prop g 0 _).1]
    have h := (hF.dual_ring_homomorphism_compatibility_statement L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g 0 (fun j => (m.coord j : K))).1.mp ((hF.dual_module_height_product_formula_statement L K g).1 m).1
    convert h using 1
    funext j
    simp [existence_special_eigenvector]
  have hN := hF.dual_ideal_coefficient_bound_dual_height_bound_instances L₁ K₁ F a₁ ψ₁ h_psi1_prop g (algebraMap K K₁ m.coeff)
    (algebraMap K K₁ ∘ fun j => (m.coord j : K)) I' hbasis h_intermediate_field (by rw [ideal_remainder]; rfl)
  have hmem : ∀ c ∈ 𝔞, a₀ c ∈ I' := by
    intro c hc
    refine fractional_ideal_membership_by_valuations_fractional_ideal_valuations h_intermediate_field fun w => ?_
    obtain ⟨s, hs⟩ := (hF.dual_number_field_splitting_statement L₁ a₁).1 w
    obtain ⟨c', hc', h1⟩ := hN s
    simp only [Function.comp_def, existence_special_eigenvector] at h1
    refine ⟨c', hc', valuation_le_from_valuation_of_ring_hom hs ?_⟩
    rw [← RingHom.comp_apply a₁ a₀, ha₁]
    exact nonneg_real_le_from_bounds h1 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure c hc s)
  obtain ⟨e, he, explicit_5x5_matrix⟩ := I'.isFractional
  have kernel_nonzero : e ≠ 0 := nonZeroDivisors.ne_zero he
  obtain ⟨e', coroot_commutes_with_other_e⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {e}))
  have quadratic_form_real_part_nonnegativity : Ideal.absNorm (Ideal.span {e}) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.2 (by simpa using kernel_nonzero)
  have fraction_surj : IsFractional (𝓞 L)⁰ (𝔞 : Submodule (𝓞 L) L) := by
    refine ⟨(Ideal.absNorm (Ideal.span {e}) : 𝓞 L), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast quadratic_form_real_part_nonnegativity),
      fun c hc => ?_⟩
    obtain ⟨r, hr⟩ := explicit_5x5_matrix _ (hmem c hc)
    have hint : IsIntegral ℤ (a₀ ((Ideal.absNorm (Ideal.span {e}) : L) * c)) := by
      rw [map_mul, map_natCast]
      have : (Ideal.absNorm (Ideal.span {e}) : L₁) * a₀ c = algebraMap (𝓞 L₁) L₁ (e' * r) := by
        rw [map_mul, hr, Algebra.smul_def, ← mul_assoc, ← map_mul, coroot_commutes_with_other_e, map_natCast]
      rw [this]
      exact (IsIntegralClosure.isIntegral_iff (A := 𝓞 L₁)).2 ⟨e' * r, rfl⟩
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).1
      ((isIntegral_algHom_iff a₀.toIntAlgHom a₀.injective).1 hint)
    exact ⟨y, by rw [hy, Algebra.smul_def, map_natCast]⟩
  set I : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔞, fraction_surj⟩ with eq_i_def
  have hI0 : I ≠ 0 := by
    intro h
    apply depth_dist_bound
    simpa [eq_i_def] using congrArg FractionalIdeal.coeToSubmodule h
  refine ⟨I, hI0, rfl, ?_⟩
  letI : Algebra L L₁ := a₀.toAlgebra
  obtain ⟨J', h_j_ne_zero, h_abs_norm, h_abs_norm_2⟩ := extension_of_fractional_ideal_preserves_abs_norm (L' := L₁) hI0
  have hle := smooth_frame_approximation_height_bounds.integrality_norm_valuation_bounds.absNorm_anti_mono h_j_ne_zero (h_abs_norm I' fun d hd => hmem d hd)
  have abs_norm_pos : (0 : ℝ) < ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
  have h_abs_norm_pos_3 : (0 : ℝ) < ((FractionalIdeal.absNorm I' : ℚ) : ℝ) := by
    have h0 : FractionalIdeal.absNorm I' ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr h_intermediate_field
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I') (Ne.symm h0)
  have nonvanishing_log_representation : Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) ≤
      finrank L L₁ * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by
    rw [← Real.log_pow, ← h_abs_norm_2]
    exact Real.log_le_log h_abs_norm_pos_3 (by exact_mod_cast hle)
  have hD : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have h_cast_ne_zero : (0 : ℝ) < finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hfin : (finrank ℚ L₁ : ℝ) = finrank ℚ L * finrank L L₁ := by
    rw [← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  have key : Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) / finrank ℚ L₁ ≤
      Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) / finrank ℚ L := by
    rw [hfin, div_le_div_iff₀ (mul_pos hD h_cast_ne_zero) hD]
    calc Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) * finrank ℚ L
        ≤ finrank L L₁ * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) * finrank ℚ L :=
          mul_le_mul_of_nonneg_right nonvanishing_log_representation hD.le
      _ = Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) * (finrank ℚ L * finrank L L₁) := by ring
  beta_reduce at obtain_result_10
  linarith

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
