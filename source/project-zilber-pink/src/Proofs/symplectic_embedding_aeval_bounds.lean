import Proofs.height_defect_jacobian

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial bounded_height_framework.One bounded_height_framework.height_bound_implications.algebraic_height_bounds_3

namespace aeval_scalar_compat

theorem aeval_int_map_eq_aeval_rat_map {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A) (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_smul_compat {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aeval_int_map_eq_aeval_rat_map, h, map_smul]

theorem aeval_pow_smul_compat {k : Type} [Field k] [CharZero k] {d n m : ℕ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = ((n : ℚ) ^ m) • f) (y : Fin d → k) :
    aeval y q = (n : k) ^ m * aeval y f := by
  rw [aeval_smul_compat h, Algebra.smul_def, map_pow, map_natCast]

theorem pderiv_int_map_smul_compat {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem aeval_power_series_coeff_zero {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  funext l
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem factorial_bound_two_times_factorial_le_degree_bound (d : ℕ) : 2 * (d + 1).factorial ≤ degree_factorial_bound d := by
  unfold degree_factorial_bound
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end aeval_scalar_compat

open aeval_scalar_compat in
theorem main_implication_chain_seven : aeval_scalar_compat := by
  intro hS hG d
  set 𝒮 := reversed_hasse_list (X : Fin d → MvPolynomial (Fin d) ℚ) with h_reversed_hasse
  have log_height_upper_bound_height_bounds_and_monotonicity : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, choice_admissibility 2 (degree_factorial_bound d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, choice_admissibility 2 (degree_factorial_bound d) F ∧
      F.map (Int.castRingHom ℚ) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • 𝒮.get i :=
    fun i => by simpa using (log_height_upper_bound_height_bounds_and_monotonicity.2 _ (List.get_mem _ _)).2
  choose ξ h_choose_13 hξ using hF
  refine ⟨𝒮.length, ξ, log_height_upper_bound_height_bounds_and_monotonicity.1.trans (factorial_bound_two_times_factorial_le_degree_bound d), fun i => h_choose_13 i, ?_⟩
  intro k F _ _ _ _ _ x₀ s v hd h0 h1 boolean_component_weight h_weight_component
  set a := charpoly_coeff_vector k d x₀
  set c : k := (d.factorial : k) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG k F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 boolean_component_weight ?_ ?_
  · intro cc
    obtain ⟨γ, h_diag_bound_2, hγ⟩ := h_weight_component cc
    refine ⟨γ, h_diag_bound_2, ?_⟩
    intro g hg hg0
    have h_gamma_composition : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries k) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [h_reversed_hasse, ← hS.1, ← h_gamma_composition]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have existence_special_eigenvector : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (h_diag_bound_2 l).1.symm
    have house_zero_eq_zero_house_function_and_theta_polynomials : aeval a (ξ i) = 0 := by
      rw [aeval_pow_smul_compat (hξ i), existence_special_eigenvector, ← aeval_power_series_coeff_zero, hg0, mul_zero]
    have h := hγ i house_zero_eq_zero_house_function_and_theta_polynomials
    rw [show aeval γ (ξ i) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • aeval γ (𝒮.get i) by
      convert aeval_smul_compat (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)))
  · intro f hf rational_in_zmultiples_implies_zero
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * aeval a (𝒮.get i) := aeval_pow_smul_compat (hξ i) a
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc rational_in_zmultiples_implies_zero⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * aeval a (pderiv l (𝒮.get i)) := fun l =>
      aeval_pow_smul_compat (pderiv_int_map_smul_compat (hξ i) l) a
    simp only [Matrix.of_apply, hx, hd', partial_derivative_log_ratio, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end bounded_height_framework.field_jacobian_criterion_main
