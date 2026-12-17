import Proofs.diophantine_height_resolution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

namespace number_field_log_height_bounds

variable {F : Type} [Field F] [NumberField F]

theorem homogeneous_degenerate_form_scaling {R : Type} [CommRing R] {G : MvPolynomial (Fin 2) R} {n : ℕ}
    (hG : G.IsHomogeneous n) (c x y : R) : eval_two_var_poly G (c * x) (c * y) = c ^ n * eval_two_var_poly G x y := by
  unfold eval_two_var_poly
  have boolean_component_weight : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    funext i
    fin_cases i <;> rfl
  rw [boolean_component_weight, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : (∑ i ∈ m.support, m i) = n := by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem nonneg_discr_log_bound_nonneg : 0 ≤ discr_log_bound_height_bound_monomial_system F := by
  unfold discr_log_bound_height_bound_monomial_system
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

theorem height_elem_nonneg (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem val_le_log_bound {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) :
    log_house x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    simpa using h (InfinitePlace.mk φ)
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold log_house
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) := Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem span_swap_scalar_multiple {R : Type} [CommRing R] (x y j : R) : Ideal.span {x + j * y, y} = Ideal.span {x, y} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))),
      Ideal.subset_span (by simp)⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, Ideal.subset_span (by simp)⟩
    have h := Ideal.sub_mem (Ideal.span {x + j * y, y})
      (Ideal.subset_span (show x + j * y ∈ ({x + j * y, y} : Set R) by simp))
      (Ideal.mul_mem_left _ j (Ideal.subset_span (show y ∈ ({x + j * y, y} : Set R) by simp)))
    simpa using h

end number_field_log_height_bounds

open number_field_log_height_bounds in
theorem main_hypotheses_bundle_one_instance : number_field_log_height_bounds := by
  intro h_mem_4 h_last_component_9 term_ndbwmt hAlg hCoeff _ F _ _ q G B a b hG hhom hB h_extra_16 hb complex_sign_to_zmod2
  obtain ⟨a₁, μ, hμ, hab, hmax, hnorm⟩ := h_mem_4 F a b hb
  have mu_nonzero : (μ : F) ≠ 0 := by exact_mod_cast hμ
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have existence_special_eigenvector : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff mu_nonzero hbF]
    have h : ((a₁ * b : 𝓞 F) : F) = ((μ * a : 𝓞 F) : F) := by rw [hab]
    push_cast at h
    linear_combination h
  have ideal_restriction_norm_bound := h_last_component_9 F a₁ μ hμ (by rw [existence_special_eigenvector]; exact hmax)
  rw [existence_special_eigenvector] at ideal_restriction_norm_bound
  obtain ⟨j, hj, hj0, h_nilpotent⟩ := term_ndbwmt F q G hG hhom a₁ μ _ ideal_restriction_norm_bound
  have wronskian_valuation_bounds_2 : eval_two_var_poly G a₁ μ ≠ 0 := by
    intro h0
    have e : μ ^ q * eval_two_var_poly G a b = b ^ q * eval_two_var_poly G a₁ μ := by
      rw [← homogeneous_degenerate_form_scaling hhom μ a b, ← homogeneous_degenerate_form_scaling hhom b a₁ μ,
        mul_comm b a₁, hab, mul_comm b μ]
    rw [h0, mul_zero] at e
    exact mul_ne_zero (pow_ne_zero _ hμ) complex_sign_to_zmod2 e
  have hL : 0 ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F := add_nonneg (height_elem_nonneg _) nonneg_discr_log_bound_nonneg
  have hM : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (μ : F)) ≤ Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F) := by
    intro w
    have hpos : 0 < max (w (a₁ : F)) (w (μ : F)) :=
      lt_max_of_lt_right (InfinitePlace.pos_iff.2 mu_nonzero)
    exact (Real.log_le_iff_le_exp hpos).1 (hmax w)
  have h_j_lt_bound : (j : ℝ) ≤ finrank ℚ F + q := by exact_mod_cast hj
  refine ⟨a₁ + j * μ, μ, j, by rw [add_sub_cancel_right]; exact hab, hμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hAlg (𝓞 F) (j : 𝓞 F) G).2.1 a₁ μ]
    exact wronskian_valuation_bounds_2
  · rw [(hAlg (𝓞 F) (j : 𝓞 F) G).2.2.1]
    exact hj0
  · intro i
    have h1 := hCoeff F q G B j hhom hB h_extra_16 i
    have h2 : Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log (2 * (finrank ℚ F + q + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  · intro w
    push_cast
    exact h_nilpotent w
  · have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by positivity
    refine val_le_log_bound (by have := Real.log_nonneg     (by linarith : (1 : ℝ) ≤ finrank ℚ F + q + 1); linarith)
      fun w => ?_
    rw [Real.exp_add, Real.exp_log hn]
    have h1 : w ((a₁ + j * μ : 𝓞 F) : F) ≤ w (a₁ : F) + j * w (μ : F) := by
      push_cast
      calc w ((a₁ : F) + j * μ) ≤ w (a₁ : F) + w ((j : F) * μ) := w.1.add_le _ _
        _ = w (a₁ : F) + j * w (μ : F) := by rw [map_mul, InfinitePlace.map_natCast]
    have ha := (le_max_left _ _).trans (hM w)
    have hm := (le_max_right _ _).trans (hM w)
    have hj' : (j : ℝ) * w (μ : F) ≤ j * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg j)
    have he := Real.exp_pos (diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F)
    nlinarith
  · exact val_le_log_bound hL fun w => (le_max_right _ _).trans (hM w)
  · rw [span_swap_scalar_multiple]
    exact hnorm

end bounded_height_framework.height_bound_framework
