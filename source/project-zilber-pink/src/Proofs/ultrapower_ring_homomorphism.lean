import Proofs.place_sum_log_height
import Proofs.cyclotomic_height_bounds_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open NumberField Filter Topology Height MvPolynomial

def parametric_solver_property (S : number_field_growth_data) : (∀ m, S.k m) →+* S.G where
  toFun := S.gl_int_to_matrix_R
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
theorem germ_ring_hom_apply {S : number_field_growth_data} {x y : ∀ m, S.k m} : parametric_solver_property S x = parametric_solver_property S y ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = y m :=
  Germ.coe_eq.trans ⟨fun h => h.mono fun _ e => Subtype.ext e, fun h => h.mono fun _ e => congrArg Subtype.val e⟩
theorem germ_ring_hom_eq_zero_iff {S : number_field_growth_data} {x : ∀ m, S.k m} : parametric_solver_property S x = 0 ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = 0 := germ_ring_hom_apply (y := 0)
theorem nonzero_implies_eventually_nonzero {S : number_field_growth_data} {x : ∀ m, S.k m} (h : parametric_solver_property S x ≠ 0) : ∀ᶠ m in (S.𝒰 : Filter ℕ), x m ≠ 0 :=
  Ultrafilter.eventually_not.2 fun e => h (germ_ring_hom_eq_zero_iff.2 e)
theorem ultrapower_hom_commutes_with_aeval {S : number_field_growth_data} {ι : Type} (x : ι → ∀ m, S.k m) (f : MvPolynomial ι ℤ) :
    parametric_solver_property S (fun m => aeval (x · m) f) = aeval (fun l => parametric_solver_property S (x l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (parametric_solver_property S) a
  | add p q hp hq =>
    simp only [map_add]
    rw [← hp, ← hq]; rfl
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    rw [← hp]; rfl

theorem height_axioms_imply_schanuel_inequality (h0 : quotient_ker_one_minus_sigma_mod_range) (neg_j_times_tau : adjoin_singleton_over_rat) : schanuel_type_inequality_height_bounds_and_theta_series_approximation := by
  intro S k₀ ν β _ _ κ _ ρ a n ξ δ pairing_eq_f_zero x e option_condition w eigenvalue_bracket_orthogonality hO height_of_evaluation hδ hW w_is_grade_zero hl ε ε0
  classical
  have : CharZero S.G := charZero_of_injective_ringHom
    ((Germ.coeRingHom (S.𝒰 : Filter ℕ)).comp (Pi.constRingHom ℕ ℂ)).injective
  obtain ⟨r, I, c, matrix_map_K_to_C, hi, ha⟩ := main_application_U k₀ _ height_of_evaluation
  choose y one_le_y_x y2 using fun i => eigenvalue_bracket_orthogonality (matrix_map_K_to_C i)
  let X : (Fin ρ ⊕ Fin r) ⊕ ν → ∀ m, S.k m := Sum.elim (Sum.elim (ξ ∘ I) y) ξ
  have teichmuller_lift_zero_teichmuller_lift_aggregation : (fun l => parametric_solver_property S (X l)) ∘ Sum.inl = Sum.elim ((fun j => S.gl_int_to_matrix_R (ξ j)) ∘ I) c :=
    funext (Sum.rec (fun _ => rfl) fun i => (one_le_y_x i).symm)
  rw [← teichmuller_lift_zero_teichmuller_lift_aggregation] at hi ha
  obtain ⟨P, hP⟩ := eqns (fun l => parametric_solver_property S (X l)) hi ha
  obtain ⟨C₀, C0, hC⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ l, S.ht (X l) m ≤ C₀ := by
    have b : ∀ j, ∃ C, ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht (ξ j) m ≤ C := fun j => by
      obtain ⟨z, C, e, h⟩ := hO j
      exact ⟨C, by filter_upwards [germ_ring_hom_apply.1 e, h] with m e h; simpa only [number_field_growth_data.ht, e] using h⟩
    have : ∀ l, ∃ C, ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht (X l) m ≤ C :=
      Sum.rec (Sum.rec (fun l => b (I l)) fun i => ⟨1, (y2 i).eventually (eventually_le_nhds one_pos)⟩) b
    choose C hC using this
    exact ⟨|∑ l, C l| + 1, by positivity, (eventually_all.2 hC).mono fun m h =>
      (Finset.sum_le_sum fun l _ => h l).trans ((le_abs_self _).trans (by linarith))⟩
  obtain ⟨η, eta_pos, hη⟩ : ∃ η : ℝ, 0 < η ∧ (a + 1) * (η * C₀) = ε / 2 := ⟨ε / 2 / (a + 1) / C₀, by positivity, by field_simp⟩
  obtain ⟨𝓗, C, fin, z0, neg_j_times_tau⟩ := neg_j_times_tau _ _ P η eta_pos
  have lim := (((S.tower_one_lower_bound.const_mul C).add (w_is_grade_zero.add ((tendsto_finsetSum Finset.univ fun i _ => y2 i).const_mul 2))).const_mul
    (a : ℝ)).add (small S (a * (ρ + r) + n))
  simp only [mul_zero, add_zero, Finset.sum_const_zero] at lim
  have ch : ∀ i j, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ l, pairing_eq_f_zero i (I l) m * aeval (X · m) (pderiv (.inl (.inl l)) (P j)) +
      pairing_eq_f_zero i j m * aeval (X · m) (pderiv (.inr j) (P j)) = 0 := fun i j => by
    have h := error_bound_for_injective_evaluation (δ i) (fun l => parametric_solver_property S (X l)) (P j)
    have k : ∀ l, δ i (parametric_solver_property S (X (.inl (.inr l)))) = 0 := fun l =>
      (congrArg (δ i) (one_le_y_x l).symm).trans ((δ i).map_algebraMap ⟨_, matrix_map_K_to_C l⟩)
    have matrix_right_inverse : ∀ l, δ i (parametric_solver_property S (X (.inl (.inl l)))) = parametric_solver_property S (pairing_eq_f_zero i (I l)) := fun l => hδ i (I l)
    have matrix_left_inverse : δ i (parametric_solver_property S (X (.inr j))) = parametric_solver_property S (pairing_eq_f_zero i j) := hδ i j
    rw [(hP j).1, map_zero, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_eq_single j
      (fun l _ hl => by rw [(hP j).2.2 l hl, map_zero, mul_zero]) (by simp)] at h
    simp only [k, matrix_right_inverse, matrix_left_inverse, zero_mul, Finset.sum_const_zero, add_zero, ← ultrapower_hom_commutes_with_aeval, ← map_mul, ← map_sum, ← map_add] at h
    exact (germ_ring_hom_eq_zero_iff.1 h.symm).mono fun m hm => by simpa using hm
  have param_b_n_k_exp : ∀ H ∈ 𝓗, ∀ᶠ m in (S.𝒰 : Filter ℕ), aeval (fun l => X (.inl l) m) H ≠ 0 := fun H hH =>
    nonzero_implies_eventually_nonzero (x := fun m => aeval (fun l => X (.inl l) m) H) (by
      rw [ultrapower_hom_commutes_with_aeval (fun l => X (.inl l)) H]
      exact (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.algebraic_independence_implies_property hi).spectrum_ncard (by rintro rfl; exact z0 hH))
  filter_upwards [hl, hC, lim.eventually (eventually_le_nhds (half_pos ε0)), eventually_all.2 fun i => eventually_all.2 (ch i),
    (eventually_all_finite fin).2 param_b_n_k_exp, eventually_all.2 fun j => germ_ring_hom_eq_zero_iff.1 ((ultrapower_hom_commutes_with_aeval X (P j)).trans (hP j).1),
    eventually_all.2 fun j => nonzero_implies_eventually_nonzero ((ultrapower_hom_commutes_with_aeval X _).trans_ne (hP j).2.1)] with m ⟨x0, hl⟩ hC lim ch param_b_n_k_exp p0 p1
  have := S.product_sum_eval m
  let V : Fin ρ ⊕ Fin r → (Fin ρ ⊕ Fin r) ⊕ ν → S.k m := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun j =>
    -aeval (X · m) (pderiv (.inl s) (P j)) / aeval (X · m) (pderiv (.inr j) (P j))
  obtain ⟨A, B, A1, germ_valuation_axioms, g⟩ := eq_on_X_from_aeq (X · m) V (fun _ _ => rfl) (fun i j => pairing_eq_f_zero i j m) (Matrix.of fun i l => pairing_eq_f_zero i (I l) m)
    (fun i j => by
      simp only [V, Sum.elim_inr, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
      exact eq_div_of_mul_eq (p1 j) (eq_neg_of_add_eq_zero_right (ch i j))) (x m) e a n (hW m) x0 hl
  have q := (neg_j_times_tau (S.k m) (X · m) V ⟨p0, by
    rw [show (Matrix.of fun i j => aeval (X · m) (pderiv (.inr j) (P i))) =
      Matrix.diagonal fun j => aeval (X · m) (pderiv (.inr j) (P j)) from Matrix.ext fun i j => by
        by_cases h : i = j
        · rw [h, Matrix.diagonal_apply_eq, Matrix.of_apply]
        · rw [Matrix.diagonal_apply_ne _ h, Matrix.of_apply, (hP i).2.2 j (Ne.symm h), map_zero], Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => p1 j, fun _ _ => rfl, fun s j => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun l _ hl => by rw [(hP j).2.2 l hl, map_zero, mul_zero])
        (by simp)]
      simp only [V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [div_mul_cancel₀ _ (p1 j), add_neg_cancel]⟩).resolve_left (fun ⟨H, a, b⟩ => param_b_n_k_exp H a b) A B A1 germ_valuation_axioms
  have d0 : (0 : ℝ) < Module.finrank ℚ (S.k m) := one_pos.trans_le (cyclotomic_field_degree_at_least_one S m)
  have h1 := S.pos m
  have term_soudpy : ∀ b, minimal_height_height_bounds_and_theta_series_approximation (fun i => (x m b i : ℂ)) = logHeight (x m b) / Module.finrank ℚ (S.k m) := fun b =>
    ((h0.1 _ _).1 _ ⟨S.k m, this, x m b, 1, one_ne_zero, x0 b, fun i => (one_mul _).symm,
      (div_mul_cancel₀ _ d0.ne').symm⟩).1
  simp only [term_soudpy, ← mul_div_assoc, ← Finset.sum_div]
  simp only [number_field_growth_data.ht, ← Finset.sum_div] at hC lim
  change _ ≤ a * (_ + _ + 2 * ∑ c, logHeight₁ (y c m)) + _ at g
  change _ ≤ _ + _ * (C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation (S.k m) + _)) at q
  rw [div_le_iff₀ h1, div_le_iff₀ d0] at hC
  rw [div_le_iff₀ d0]
  generalize (Module.finrank ℚ (S.k m) : ℝ) = d at *
  have choice_q_H_pi_bound : a * (d * (C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation (S.k m) + d)) + w m * d + 2 * ∑ c, logHeight₁ (y c m)) + (a * (ρ + r) + n) * d ≤
      ε / 2 * (S.h m * d) := le_of_eq_of_le (by field_simp; ring) (mul_le_mul_of_nonneg_right lim (mul_pos h1 d0).le)
  have m_divisible_by_three := mul_le_mul_of_nonneg_left (q.trans (add_le_add_left (mul_le_mul_of_nonneg_left hC eta_pos.le) _))
    (Nat.cast_nonneg (α := ℝ) a)
  have choice_cp_log_q_bound : 0 ≤ η * C₀ * (S.h m * d) := by positivity
  have le_H_plus_one_times_pi := congrArg (· * (S.h m * d)) hη
  beta_reduce at le_H_plus_one_times_pi
  linarith

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
