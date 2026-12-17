module
public import Proofs.torsion_bound_weierstrass
public import Proofs.inertia_galois_action
public import Proofs.prime_ramification
public import Proofs.galois_prime_ideal_lies_over
public import Proofs.ramification_height_formula
public import Proofs.height_spectrum_torsion

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField

theorem ramified_prime_galois_splitting : ramified_prime_galois_split := by
  intro F L _ _ _ _ _ l w h_norm_bound_5 hl hdisc hw
  obtain ⟨P, h_root_subfield_2, h_diff_det_hyp⟩ := ramified_prime_exists hl hdisc
  obtain ⟨a, h_in_annihilator⟩ := galois_extension_prime_ideal_correspondence hl w hw h_norm_bound_5 P h_root_subfield_2
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer' F
  have add_order_eq_n : valuation_log_at P (π : F) = 1 := by
    simp [valuation_log_at, hπ]
  have key := height_one_ramification_index_formula a w P h_in_annihilator (π : F)
  rw [add_order_eq_n, mul_one] at key
  have e_x_times_x_minus_one := height_one_spectrum_positive_j_invariant_torsion_3 w
  have product_rule_arg : ¬ (ramification_index_of_height_one (F := ℚ) w : ℤ) ∣ valuation_log_at w (a π) := by
    rintro ⟨m, hm⟩
    have hpos : (0 : ℤ) < ramification_index_of_height_one (F := ℚ) w := by exact_mod_cast e_x_times_x_minus_one
    have h1 : (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m = 1 := by
      rw [hm] at key
      have : (ramification_index_of_height_one (F := ℚ) w : ℤ) * 1 =
          (ramification_index_of_height_one (F := ℚ) w : ℤ) * ((P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m) := by
        linear_combination key
      exact (mul_left_cancel₀ hpos.ne' this).symm
    have h2 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
    omega
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 ℚ) w.ne_bot⟩
  have hwv : valuation_height_bounds_4.lies_over_height_one w v := rfl
  obtain ⟨σ, hσ, kernel_nonzero⟩ := valuation_height_bounds_4.nonfixed_element_under_inertia hwv (a π) product_rule_arg
  exact ⟨σ, a, hσ, fun h => kernel_nonzero (RingHom.congr_fun h π)⟩

end valuation_height_bounds_4.entropy_structure
