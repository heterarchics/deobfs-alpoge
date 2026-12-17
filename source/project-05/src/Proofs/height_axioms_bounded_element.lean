module
public import Proofs.diophantine_approx_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

private lemma sum_multiplicities_eq_fincranks (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem main_implication_bounded_element_existence : main_implication_diophantine_approximation_main_4 := by
  intro hL hP d
  refine ⟨2 * d ^ 2 + 2 * d, fun F _ _ hd D T hD h_d_in_adjoin => ?_⟩
  obtain ⟨h_log_d_le_e, hx⟩ := hL F
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have h_nonzero_conductor : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by rw [sum_multiplicities_eq_fincranks, hd]
  have hD0 : 0 ≤ log_house D := (hx D D).2.2.2.1
  have hT : 0 ≤ T := hD0.trans h_d_in_adjoin
  have h_n_le_d : negation_vector (Algebra.norm ℤ D) ≤ d * log_house D := by
    have := (hx D D).2.2.2.2.2.2.1
    rwa [hd] at this
  have h_pow := (hx D D).2.2.2.2.2.2.2.1 hD
  have h_moller : (d : ℝ) * log_house D ≤ d * T := mul_le_mul_of_nonneg_left h_d_in_adjoin (by linarith)
  obtain ⟨ζ, -, hζ, h_zeta_3⟩ := hP F ⊤ (by simp) (fun w => T - Real.log (w (D : F))) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor, ← h_pow]
    linarith)
  rw [hd] at h_zeta_3
  set E : ℝ := 2 * d * discr_log_bound_height_bound_monomial_system F with hE
  have h_zeta_ne_zero_2 : (ζ : F) ≠ 0 := by exact_mod_cast hζ
  have hDF : (D : F) ≠ 0 := by exact_mod_cast hD
  have hw : ∀ w : InfinitePlace F, T - E ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ T + E := by
    intro w
    have h := abs_le.mp (h_zeta_3 w)
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * D by push_cast; rfl, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr h_zeta_ne_zero_2).ne'
      (InfinitePlace.pos_iff.mpr hDF).ne']
    constructor <;> linarith [h.1, h.2]
  have h_zeta_d_ne_zero : ζ * D ≠ 0 := mul_ne_zero hζ hD
  have h_log_house_bound_5 : log_house (ζ * D) ≤ T + E := by
    refine ((hx (ζ * D) 0).2.2.2.2.2.2.2.2.1 (T + E) (by positivity)).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast h_zeta_d_ne_zero)
    exact (Real.log_le_iff_le_exp hpos).mp (hw w).2
  have norm_lower_bound : d * (T - E) ≤ negation_vector (Algebra.norm ℤ (ζ * D)) := by
    rw [(hx (ζ * D) 0).2.2.2.2.2.2.2.1 h_zeta_d_ne_zero, ← h_nonzero_conductor, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w).1 (Nat.cast_nonneg _)
  have h_log_house : log_house ζ ≤ log_house (ζ * D) + ((d : ℝ) - 1) * log_house D := by
    have := (hx ζ D).2.2.2.2.1 hD
    rwa [hd] at this
  have h_finrank_pos : ((d : ℝ) - 1) * log_house D ≤ ((d : ℝ) - 1) * T := mul_le_mul_of_nonneg_left h_d_in_adjoin (by linarith)
  have hsq : 0 ≤ (d : ℝ) ^ 2 * discr_log_bound_height_bound_monomial_system F := by positivity
  have hdl : 0 ≤ (d : ℝ) * discr_log_bound_height_bound_monomial_system F := by positivity
  refine ⟨ζ, hζ, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
