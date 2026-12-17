import Proofs.main_approximation_frame
import Proofs.valuation_log_equiv

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

namespace vandermonde_determinant_and_nonarchimedean_bounds

theorem norm_sum_le_sup (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → dual_algebraic_closure_Q)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (f i) ≤ t) : v (∑ i ∈ s, f i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (frame_derivative_formula _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem vandermonde_scalar_mul_vandermonde_determinant_and_nonarchimedean_bounds {s : ℕ} (b u : Fin s → dual_algebraic_closure_Q) (c : dual_algebraic_closure_Q) (π : Fin s × Fin s) :
    conditional_on_K_parameters b (fun i => c * u i) π = c * conditional_on_K_parameters b u π := by
  unfold conditional_on_K_parameters; ring

theorem frame_vandermonde_scalar_mul {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (X : Frame dual_algebraic_closure_Q K) {s : ℕ} (b u : Fin s → dual_algebraic_closure_Q) (c : dual_algebraic_closure_Q)
    (η : K) : prod_mk_2 X b (fun i => c * u i) η = c * prod_mk_2 X b u η := by
  unfold prod_mk_2; rw [Finset.mul_sum]; congr 1; funext i; ring

theorem of_option {s : ℕ} (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (b : Fin s → dual_algebraic_closure_Q) (hb : Function.Injective b) (w : Fin s → dual_algebraic_closure_Q)
    (p : dual_algebraic_closure_Q) (hr : ∀ i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
      v (p * (conditional_on_K_parameters b w (i, j) - conditional_on_K_parameters b w (i, l))) < 1) :
    ∀ i j l, v (b i - b j) = v (b i - b l) →
      v (conditional_on_K_parameters b (fun t => p * w t) (i, j) - conditional_on_K_parameters b (fun t => p * w t) (i, l)) < 1 := by
  intro i j l h
  rw [vandermonde_scalar_mul_vandermonde_determinant_and_nonarchimedean_bounds, vandermonde_scalar_mul_vandermonde_determinant_and_nonarchimedean_bounds, ← mul_sub]
  by_cases hj : j = i
  · have hl : l = i := by
      by_contra hl
      have h0 : v (b i - b l) = 0 := by rw [← h, hj, sub_self, map_zero]
      exact hl (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm
    rw [hj, hl, sub_self, mul_zero, map_zero]; exact one_pos
  · by_cases hl : l = i
    · have h0 : v (b i - b j) = 0 := by rw [h, hl, sub_self, map_zero]
      exact absurd (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm hj
    · exact hr i j l hj hl h

end vandermonde_determinant_and_nonarchimedean_bounds

theorem height_bound_conditional_main_approximation_theorem_3 : vandermonde_determinant_and_nonarchimedean_bounds := by
  intro V hPL algebra_map_injective_3 orbit_separation hCF F K _ _ _ _ _ _ n C P X s r N g ν n₀ n₁ b u h_main_hypothesis_9 G q v β l hP hM hn₀ hn₁ hA frame_derivative_formula hq hlq h_extra_79 hG
  have h_beta_bound : ∀ x, v x = (β x : ℝ) := fun x => congrFun frame_derivative_formula x
  have hna : IsNonarchimedean v := hA.1
  have bound_monotone_exponent : up q ≠ 0 := (_root_.map_ne_zero _).2 hq
  have h_beta_exists : β (up q) < 1 := by
    have := (hA.uniformizer_valuation_lt_one q).2 hlq
    rw [h_beta_bound] at this; exact_mod_cast this
  have hp0 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (P.prime l).ne_zero
  have pi_ne_zero_2 : P.π l ≠ 0 := fun h => by
    have := P.to_nat_primrec l; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hB : 0 < v (up (P.π l / P.p l)) := v.pos ((_root_.map_ne_zero _).2 (div_ne_zero pi_ne_zero_2 hp0))
  have hvp : 0 < v (up ((P.p l : ℕ) : F)) := v.pos ((_root_.map_ne_zero _).2 hp0)
  have bounding_constant_existence_2 := hM.fin v hna (P.p l) (P.prime l) (hA.val_lt_one_of_val_lt_one (P.lt l))
  have h_intro_param_4 := (hPL v s r b u).2.2 hna (P.p l) (P.prime l).ne_zero bounding_constant_existence_2
  have hsub : ∀ φ ∈ special_element_set_scheme_height_bounds_2 v X n₀ n₁ G (up q) ν,
      φ ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b 2 φ (b i) ρ}.Finite := by
    intro φ hφ
    exact orbit_separation K X s b hP.branch β g ν n₀ n₁ G (up q) hn₀ hn₁ h_beta_exists hG φ (by rw [← frame_derivative_formula]; exact hφ)
  refine ⟨bound_monotone_exponent, fun w hw => ?_, fun η' eta_bound a => ?_⟩
  · rw [frame_derivative_formula]; exact hG.of_target w hw
  · rw [Real.exp_log hB]
    have h_lift_solution := (hsub _ eta_bound).1
    obtain ⟨m, c, q', hq', rfl⟩ := hCF F K n C X g ν n₀ n₁ G q v l hP.rat hA h_extra_79 η' eta_bound
    obtain ⟨ξ, hξ⟩ := (V.base_case_property dual_algebraic_closure_Q K X s b hP.branch).1 (u a)
    rw [← hξ _ h_lift_solution, map_sum]
    refine vandermonde_determinant_and_nonarchimedean_bounds.norm_sum_le_sup v hna _ _ hB.le (fun i _ => ?_)
    obtain ⟨valuation_compat, hgs⟩ := hsub _ (hq' i).1.1
    rw [map_smul, smul_eq_mul, map_mul, hξ _ valuation_compat]
    obtain ⟨d, hd⟩ := algebra_map_injective_3 F K n C X s N b (u a) hP (fun γ i j h => hM.r_equivariance_under_sl2z γ i j h a) (q' i) valuation_compat (hq' i).1.2
    have hlt := V.entropy_ok dual_algebraic_closure_Q K X s b hP.branch β (q' i) valuation_compat (fun t => ((P.p l : ℕ) : dual_algebraic_closure_Q) * u a t) hgs
      (fun π => by
        rw [vandermonde_determinant_and_nonarchimedean_bounds.vandermonde_scalar_mul_vandermonde_determinant_and_nonarchimedean_bounds]
        have := h_intro_param_4.2 a π
        rw [h_beta_bound] at this; exact_mod_cast this)
      (fun i' j l' h => by
        have := vandermonde_determinant_and_nonarchimedean_bounds.of_option v b hP.points.inj (u a) _ (bounding_constant_existence_2.ratio a) i' j l'
          (by rw [h_beta_bound, h_beta_bound]; exact_mod_cast h)
        rw [h_beta_bound] at this; exact_mod_cast this)
    rw [vandermonde_determinant_and_nonarchimedean_bounds.frame_vandermonde_scalar_mul, ← hd] at hlt
    have hv' : v (((P.p l : ℕ) : dual_algebraic_closure_Q) * up d) < 1 := by rw [h_beta_bound]; exact_mod_cast hlt
    have e1 : ((P.p l : ℕ) : dual_algebraic_closure_Q) * up d = up (((P.p l : ℕ) : F) * d) := by
      unfold up; rw [map_mul, map_natCast]
    have moller_column_decomposition : v (up d) ≤ v (up (P.π l / P.p l)) := by
      have e2 : v (up (P.π l / P.p l)) = v (up (P.π l)) / v (up ((P.p l : ℕ) : F)) := by
        unfold up; rw [map_div₀, map_div₀]
      rw [e2, le_div_iff₀ hvp, mul_comm]
      calc v (up ((P.p l : ℕ) : F)) * v (up d) = v (up (((P.p l : ℕ) : F) * d)) := by
            unfold up; rw [map_mul, map_mul]
        _ ≤ v (up (P.π l)) := (hA.instance_size_le_iff _ _).2 (P.top l _ ((hA.uniformizer_valuation_lt_one _).1 (by rw [← e1]; exact hv')))
    rw [← hd]
    calc v (c i) * v (up d) ≤ 1 * v (up (P.π l / P.p l)) := mul_le_mul (hq' i).2 moller_column_decomposition (v.nonneg _) zero_le_one
      _ = _ := one_mul _

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
