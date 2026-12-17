import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.derivation_extension_norms
import Proofs.log_height_invariance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G.torsion_bound_main_results

open elliptic_torsion_conjecture elliptic_torsion_conjecture.G NumberField IsDedekindDomain IntermediateField

theorem cross_product_height_bound_proof : G.cross_product_height_bound := by
  intro F _ _ y q
  have hy : prepend_one_vector y ≠ 0 := fun h => by have := congrFun h 0; simp [prepend_one_vector] at this
  have hq : prepend_one_vector q ≠ 0 := fun h => by have := congrFun h 0; simp [prepend_one_vector] at this
  let f : Fin 11 → Fin 6 × Fin 6 :=
    ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(0,2),(0,3),(0,4),(0,5)]
  have ratio_le_sum_cross : Core.concat_five_vectors y q = (fun a : Fin 6 × Fin 6 => prepend_one_vector y a.1 * prepend_one_vector q a.2) ∘ f := by
    funext i; fin_cases i <;> simp [Core.concat_five_vectors, prepend_one_vector, f]
  rw [ratio_le_sum_cross, ← Height.logHeight_fun_mul_eq hy hq]
  exact Height.logHeight_comp_le f _

theorem non_integral_element_vanishes {F : Type} [Field F] [CharZero F] {x : F} (hx : ¬ IsIntegral ℚ x) : weighted_sum_sieve_parameters_and_approximation x = 0 := by
  simp [weighted_sum_sieve_parameters_and_approximation, absLogHeight₁, absMulHeight₁, hx]

theorem valuation_is_one_on_units_proof : G.absolute_value_one_minus_x_bound := by
  intro F _ _ x
  by_cases hx : IsIntegral ℚ x
  · haveI : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    haveI : NumberField ℚ⟮x⟯ := {}
    have hg : algebraMap ℚ⟮x⟯ F (AdjoinSimple.gen ℚ x) = x := AdjoinSimple.algebraMap_gen ℚ x
    have a1 := absolute_value_ring_hom_invariant_proof ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)
    have a2 := absolute_value_ring_hom_invariant_proof ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (1 - AdjoinSimple.gen ℚ x)
    have a3 := absolute_value_ring_hom_invariant_proof ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)⁻¹
    rw [map_sub, map_one, hg] at a2
    rw [map_inv₀, hg] at a3
    rw [hg] at a1
    have box_power := log_height_degree_scaling_proof ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)
    have box_scalar_multiple := log_height_degree_scaling_proof ℚ⟮x⟯ (1 - AdjoinSimple.gen ℚ x)
    have card_le_two_pow_threshold := log_height_degree_scaling_proof ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)⁻¹
    have c := Height.logHeight₁_sub_le (1 : ℚ⟮x⟯) (AdjoinSimple.gen ℚ x)
    rw [Height.logHeight₁_one, totalWeight_eq_finrank, box_power, box_scalar_multiple] at c
    rw [Height.logHeight₁_inv, box_power] at card_le_two_pow_threshold
    have hd : (0 : ℝ) < (Module.finrank ℚ ℚ⟮x⟯ : ℝ) := by exact_mod_cast Module.finrank_pos
    constructor
    · rw [a1, a2]
      have : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * weighted_sum_sieve_parameters_and_approximation (1 - AdjoinSimple.gen ℚ x) ≤
          (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * (weighted_sum_sieve_parameters_and_approximation (AdjoinSimple.gen ℚ x) + Real.log 2) := by linarith
      exact le_of_mul_le_mul_left this hd
    · rw [a1, a3]
      exact (mul_left_cancel₀ hd.ne' card_le_two_pow_threshold).symm
  · have h1 : ¬ IsIntegral ℚ (1 - x) := fun h => hx (by
      have := (isIntegral_one (R := ℚ) (B := F)).sub h
      simpa using this)
    have h2 : ¬ IsIntegral ℚ x⁻¹ := fun h => hx (by simpa using h.inv)
    rw [non_integral_element_vanishes hx, non_integral_element_vanishes h1, non_integral_element_vanishes h2]
    exact ⟨by have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); linarith, rfl⟩

theorem valuation_is_zero_on_zero_proof : G.height_one_spectrum_finite_place_bijection := by
  intro F _ _
  exact ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.1 h,
    fun w x => by rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]⟩

section Ab
variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem core_eq_one_iff_valuation_eq_one (x : F) : Core.adic_abv_on_spectrum w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.adic_abv_on_spectrum, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_eq_one_iff (w.valuation F x)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w).ne'

theorem core_le_one_iff_valuation_le_one_height_one_spectrum_valuation_properties (x : F) : Core.adic_abv_on_spectrum w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.adic_abv_on_spectrum, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem core_lt_one_le_abs_norm_inverse (x : F) (h : Core.adic_abv_on_spectrum w x < 1) : Core.adic_abv_on_spectrum w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    unfold Core.adic_abv_on_spectrum
    rw [map_zero]; positivity
  have ratio_le_sum_cross : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have he : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  rw [Core.adic_abv_on_spectrum, NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ ratio_le_sum_cross] at h ⊢
  push_cast at h ⊢
  have hn := (zpow_lt_one_iff_right₀ he).1 h
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ he.le (by omega)

theorem integer_core_le_one_and_ideal_membership (m : ℤ) : Core.adic_abv_on_spectrum w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.adic_abv_on_spectrum w (m : F) < 1) := by
  refine ⟨NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w m, ?_⟩
  have := w.adicAbv_coe_lt_one_iff (K := F) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) (m : 𝓞 F)
  rw [map_intCast] at this
  exact this.symm

theorem prime_ideal_integer_divisibility (p : ℕ) (hp : p.Prime) (h_submodule_pow_le : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) :
    (m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra hnd
    have hc : IsCoprime (p : ℤ) m := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp)).2 hnd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : ((a * p + b * m : ℤ) : 𝓞 F) ∈ w.asIdeal := by
      push_cast
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h_submodule_pow_le) (w.asIdeal.mul_mem_left _ hm)
    rw [hab] at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h1))
  · rintro ⟨k, rfl⟩
    push_cast
    exact w.asIdeal.mul_mem_right _ h_submodule_pow_le

theorem prime_le_abs_norm (p : ℕ) (hp : p.Prime) (h_submodule_pow_le : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  have h1 : ((Ideal.absNorm w.asIdeal : ℤ) : 𝓞 F) ∈ w.asIdeal := by
    have := Ideal.absNorm_mem w.asIdeal
    simpa using this
  have h2 := (prime_ideal_integer_divisibility w p hp h_submodule_pow_le _).1 h1
  have h3 : p ∣ Ideal.absNorm w.asIdeal := by exact_mod_cast h2
  have h4 : 0 < Ideal.absNorm w.asIdeal := lt_trans one_pos (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  exact_mod_cast Nat.le_of_dvd h4 h3

theorem exists_valuation_subring_matching_core : ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.adic_abv_on_spectrum w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.adic_abv_on_spectrum w x = 1) := by
  refine ⟨(w.valuation F).valuationSubring, fun x => ?_⟩
  have he := Valuation.isEquiv_valuation_valuationSubring (w.valuation F)
  exact ⟨by rw [core_le_one_iff_valuation_le_one_height_one_spectrum_valuation_properties]; exact (he.le_one_iff_le_one).symm, by rw [core_eq_one_iff_valuation_eq_one]; exact (he.eq_one_iff_eq_one).symm⟩

end Ab

theorem height_one_spectrum_valuation_properties_proof : G.height_one_spectrum_valuation_properties := by
  intro F _ _ w
  exact ⟨core_eq_one_iff_valuation_eq_one w, core_le_one_iff_valuation_le_one_height_one_spectrum_valuation_properties w, core_lt_one_le_abs_norm_inverse w, integer_core_le_one_and_ideal_membership w, fun p hp h_submodule_pow_le => ⟨prime_le_abs_norm w p hp h_submodule_pow_le, prime_ideal_integer_divisibility w p hp h_submodule_pow_le⟩, exists_valuation_subring_matching_core w⟩



end elliptic_torsion_conjecture.G.torsion_bound_main_results

namespace elliptic_torsion_conjecture.G

theorem cross_product_height_bound_holds : cross_product_height_bound := torsion_bound_main_results.cross_product_height_bound_proof

theorem absolute_value_one_minus_x_bound_holds : absolute_value_one_minus_x_bound := torsion_bound_main_results.valuation_is_one_on_units_proof

theorem height_one_spectrum_finite_place_bijection_holds : height_one_spectrum_finite_place_bijection := torsion_bound_main_results.valuation_is_zero_on_zero_proof

theorem height_one_spectrum_valuation_properties_holds : height_one_spectrum_valuation_properties := torsion_bound_main_results.height_one_spectrum_valuation_properties_proof

end elliptic_torsion_conjecture.G
