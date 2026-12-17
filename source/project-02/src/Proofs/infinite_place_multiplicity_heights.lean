module
public import Proofs.ideal_norm_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
open bounded_height_framework.V.number_field_p_adic_transfer NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

namespace place_multiplicity_sums

theorem sum_multiplicities_eq_fincranks (F : Type) [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem sum_multiplicities_times_constant (F : Type) [Field F] [NumberField F] (c : ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, sum_multiplicities_eq_fincranks]

theorem sum_heights_bounded_by_card {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ Fintype.card ζ * H := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ht (z i)) H (fun i _ => hz i)
  simpa [nsmul_eq_mul] using h

end place_multiplicity_sums

open place_multiplicity_sums in
theorem is_ideal_norm_height_bounds : place_multiplicity_sums := by
  intro f_is_additive theorem_b_approximate_element_in_ideal ideal integral_closure_submodule_valuation_subring_integral_closure_2 d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ + 2 * d + 2 * (d : ℝ) ^ 2, ?_⟩
  intro F _ _ hd z H hH hz
  obtain ⟨h_log_d_le_e, h_closed_bound⟩ := f_is_additive F
  obtain ⟨I, hI, hden, hnorm, hunit⟩ := ideal F ζ z
  have h_alg_indep_apply : 0 ≤ H := by linarith
  have finrank_pos_3 : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  have valuation_bound_submodule_2 : 0 ≤ Real.log (Ideal.absNorm I) := Real.log_natCast_nonneg _
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm I) / d with h_t_def_2
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * t v = Real.log (Ideal.absNorm I) := by
    rw [h_t_def_2, sum_multiplicities_times_constant, hd]; field_simp
  obtain ⟨n, hnI, quadratic_form_real_part_nonnegativity, hsize⟩ := theorem_b_approximate_element_in_ideal F I hI t hsum.ge
  rw [hd] at hsize
  refine ⟨n, quadratic_form_real_part_nonnegativity, hden n hnI, ?_, ?_⟩
  ·
    have h_jacobian_bound : Real.log (Ideal.absNorm I) ≤ (d : ℝ) ^ 2 * (Fintype.card ζ * H) := by
      have := sum_heights_bounded_by_card z H hz
      rw [hd] at hnorm
      calc _ ≤ _ := hnorm
        _ ≤ _ := by gcongr
    have htv : Real.log (Ideal.absNorm I) / d ≤ Real.log (Ideal.absNorm I) := by
      rw [div_le_iff₀ finrank_pos_3]
      have : (1 : ℝ) ≤ d := by
        rw [← hd]; exact_mod_cast Module.finrank_pos
      nlinarith
    set L := (d : ℝ) ^ 2 * Fintype.card ζ * H + 2 * d * H with hL
    have l_pos : 0 ≤ L := by positivity
    have hle : log_house n ≤ L := by
      rw [(h_closed_bound n n).2.2.2.2.2.2.2.2.1 L l_pos]
      intro v
      have frame_derivative_formula : 0 < v (n : F) := by
        rw [InfinitePlace.pos_iff]; exact_mod_cast quadratic_form_real_part_nonnegativity
      have h1 := (abs_le.mp (hsize v)).2
      have h2 : Real.log (v (n : F)) ≤ L := by
        simp only [h_t_def_2] at h1
        have : 2 * (d : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ 2 * d * H := by gcongr
        nlinarith
      calc v (n : F) = Real.exp (Real.log (v (n : F))) := (Real.exp_log frame_derivative_formula).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h2
    calc log_house n ≤ L := hle
      _ ≤ _ := by
        rw [hL]
        have : 0 ≤ 2 * (d : ℝ) ^ 2 * H := by positivity
        nlinarith
  ·
    have hfin := integral_closure_submodule_valuation_subring_integral_closure_2 F I n hnI quadratic_form_real_part_nonnegativity {w | ∀ i, w (z i) ≤ 1} (fun w hw => hunit w hw)
    have ring_equiv_mul_div_identity : negation_vector (Algebra.norm ℤ n) =
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F)) := (h_closed_bound n n).2.2.2.2.2.2.2.1 quadratic_form_real_part_nonnegativity
    have h_negation_bound_4 : negation_vector (Algebra.norm ℤ n) ≤ Real.log (Ideal.absNorm I) + 2 * (d : ℝ) ^ 2 * discr_log_bound_height_bound_monomial_system F := by
      rw [ring_equiv_mul_div_identity]
      calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F))
          ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (t v + 2 * d * discr_log_bound_height_bound_monomial_system F) := by
            gcongr with v
            exact (abs_le.mp (hsize v)).2 |> fun h => by linarith
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, hsum, sum_multiplicities_times_constant, hd]
            ring
    have h_frobenius : -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤
        2 * (d : ℝ) ^ 2 * discr_log_bound_height_bound_monomial_system F := by
      have := hfin
      simp only [Set.mem_ofPred_eq] at this
      linarith
    have hcard : 0 ≤ ((d : ℝ) ^ 2 * Fintype.card ζ + 2 * d) * discr_log_bound_height_bound_monomial_system F := by
      have : (0 : ℝ) ≤ discr_log_bound_height_bound_monomial_system F := by linarith
      positivity
    nlinarith

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
