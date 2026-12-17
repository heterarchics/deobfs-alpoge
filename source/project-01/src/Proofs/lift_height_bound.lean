module
public import Proofs.lift_height_bound_props
public import Proofs.monic_root_height_bound
public import Proofs.log_height_sum_bound_3
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace bounded_height_framework_2.V.bounded_height_number_field_conditions.uniform_filtration_lift_structure

open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework_2.V.primcodable_structure

namespace log_height_coefficient

theorem lift_bound_ineq {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : (g + 1) * G g + 1 ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, combined_real_ineq, -⟩ := growth_hierarchy_axioms_holds G hG.1
  have h1 : g + 1 ≤ G^[1] g := by simpa using hlt g
  have h2 : G g ≤ G^[1] g := by simp
  have h3 : (g + 1) * G g ≤ G^[2] g := (combined_real_ineq 1 g _ _ h1 h2).2.1
  have h4 : 1 ≤ G^[2] g := by
    show 1 ≤ G (G g)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt _)
  exact (combined_real_ineq 2 g _ _ h3 h4).1.trans ((hmono 3 99 g g (by norm_num) le_rfl).trans (hG.2 g))

theorem log_height_coeff_bound_lift_bound_coefficient_height_2 {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have aeval_scaling_homogeneous_norm_and_integral_dependence : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [aeval_scaling_homogeneous_norm_and_integral_dependence, ← logHeight_comp_equiv Fin.revPerm]
  have house_one_le_one_house_function_and_theta_polynomials : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm) 0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (bounded_height_framework_2.V.bounded_height_number_field_conditions.height_sum_bound_instance F _ house_one_le_one_house_function_and_theta_polynomials).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) => logHeight₁ (p.coeff e / p.leadingCoeff))

end log_height_coefficient

open log_height_coefficient in
theorem instance_lift_preserves_height_bound_2 : log_height_coefficient := by
  intro G G' hlift hquot g F τ _ _ _ w x R hR ⟨k, hk⟩ hx
  obtain ⟨p, poly_map_exists⟩ : ∃ p : Polynomial F, p = R.map (MvPolynomial.aeval w).toRingHom := ⟨_, rfl⟩
  have hcoeff : ∀ j, p.coeff j = MvPolynomial.aeval w (R.coeff j) := fun j => by
    rw [poly_map_exists, Polynomial.coeff_map]
    rfl
  have hp : p ≠ 0 := fun h => hk (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hpx : p.eval x = 0 := by
    rw [poly_map_exists, Polynomial.eval_map]
    exact hx
  have total_coeff_degree : p.natDegree ≤ g := by
    rw [poly_map_exists]
    exact Polynomial.natDegree_map_le.trans hR.1
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hS : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) hd.le
  have h_deg : ∀ j, logHeight₁ (p.coeff j / p.leadingCoeff) ≤
      finrank ℚ F * (G g * (1 + ∑ l, ht (w l))) := by
    intro j
    have hlead : p.coeff p.natDegree = p.leadingCoeff := rfl
    have hQ : bounded_rational_expression g w (p.coeff j / p.leadingCoeff) := by
      refine ⟨R.coeff j, R.coeff p.natDegree, hR.2 j, hR.2 _, ?_, ?_⟩
      · rw [← hcoeff, hlead]
        exact hl
      · rw [← hcoeff, ← hcoeff, hlead]
        field_simp
    have h := hquot g F τ w _ hQ
    have h' : logHeight₁ (p.coeff j / p.leadingCoeff) / (finrank ℚ F : ℝ) ≤ G g * (1 + ∑ l, ht (w l)) := h
    rw [div_le_iff₀ hd] at h'
    exact h'.trans (le_of_eq (by ring))
  have hsum : ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) ≤
      (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by
    have hnn : (0 : ℝ) ≤ finrank ℚ F * (G g * (1 + ∑ l, ht (w l))) := by positivity
    calc ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff)
        ≤ ∑ _e : Fin (p.natDegree + 1), (finrank ℚ F : ℝ) * (G g * (1 + ∑ l, ht (w l))) :=
          Finset.sum_le_sum fun e _ => h_deg e
      _ = (p.natDegree + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by simp
      _ ≤ (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by
          gcongr
  have bounded_integral_power_and_root := bounded_height_framework_2.V.bounded_height_number_field_conditions.root_height_bound_for_number_fields F p x hp hpx
  have h_lift_bound_3 := log_height_coeff_bound_lift_bound_coefficient_height_2 p hp
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hc : ((g : ℝ) + 1) * G g + 1 ≤ G' g := by exact_mod_cast lift_bound_ineq hlift g
  show logHeight₁ x / (finrank ℚ F : ℝ) ≤ _
  rw [div_le_iff₀ hd]
  have imaginary_part_lower : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * (1 + ∑ l, ht (w l)) :=
    mul_le_mul_of_nonneg_left (by linarith) hd.le
  calc logHeight₁ x
      ≤ (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) + finrank ℚ F * (1 + ∑ l, ht (w l)) := by
        linarith
    _ = (((g : ℝ) + 1) * G g + 1) * (1 + ∑ l, ht (w l)) * finrank ℚ F := by ring
    _ ≤ G' g * (1 + ∑ l, ht (w l)) * finrank ℚ F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by linarith)) hd.le

end bounded_height_framework_2.V.bounded_height_number_field_conditions.uniform_filtration_lift_structure
