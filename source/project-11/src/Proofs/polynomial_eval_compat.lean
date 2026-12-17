import Proofs.hensel_lift_transcendence

section

open scoped BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open MvPolynomial

namespace aeval_scalar_compat

theorem aeval_int_map_eq_aeval_aeval_int_map_compat {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A)
    (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_scalar_map {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ}
    {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aeval_int_map_eq_aeval_aeval_int_map_compat, h, map_smul]

theorem pderiv_int_map_smul_compat {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem coeff_zero_aeval_commutes {d : ℕ} (γ : Fin d → PowerSeries ℚ) (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p l hp => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hp ⊢

theorem factorial_bound_two_times_factorial_le_degree_bound (d : ℕ) : 2 * (d + 1).factorial ≤ degree_factorial_bound d := by
  unfold degree_factorial_bound
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end aeval_scalar_compat

open aeval_scalar_compat in
theorem main_result_2 : aeval_scalar_compat := by
  intro hS hG d
  set 𝒮 := reversed_hasse_list (X : Fin d → MvPolynomial (Fin d) ℚ) with h_reversed_hasse
  have log_height_upper_bound_height_bounds_and_monotonicity : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, number_field_height_closure.size_constraints 2 (degree_factorial_bound d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, number_field_height_closure.size_constraints 2 (degree_factorial_bound d) F ∧
      F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • 𝒮.get i :=
    fun i => (log_height_upper_bound_height_bounds_and_monotonicity.2 _ (List.get_mem _ _)).2
  choose ξ h_choose_9 hξ using hF
  refine ⟨𝒮.length, ξ, log_height_upper_bound_height_bounds_and_monotonicity.1.trans (factorial_bound_two_times_factorial_le_degree_bound d), h_choose_9, ?_⟩
  intro F _ _ x₀ s v hd h0 h1 boolean_component_weight h_weight_component
  set a := number_field_height_closure.charpoly_coefficient_map d x₀
  set c : ℚ := (d.factorial : ℚ) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 boolean_component_weight ?_ ?_
  · intro cc
    obtain ⟨γ, h_diag_bound, hγ⟩ := h_weight_component cc
    refine ⟨γ, h_diag_bound, ?_⟩
    intro g hg hg0
    have h_gamma_composition : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries ℚ) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [h_reversed_hasse, ← hS.1, ← h_gamma_composition]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have existence_special_eigenvector : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (h_diag_bound l).1.symm
    have house_zero_eq_zero_house_function_and_theta_polynomials : aeval a (ξ i) = 0 := by
      rw [aeval_scalar_map (hξ i), existence_special_eigenvector, ← coeff_zero_aeval_commutes, hg0, smul_zero]
    have h := hγ i house_zero_eq_zero_house_function_and_theta_polynomials
    rw [show aeval γ (ξ i) = c • aeval γ (𝒮.get i) by
      convert aeval_scalar_map (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left hc
  · intro f hf rational_in_zmultiples_implies_zero
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * eval a (𝒮.get i) := by
      rw [aeval_scalar_map (hξ i), smul_eq_mul]; rfl
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc rational_in_zmultiples_implies_zero⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * eval a (pderiv l (𝒮.get i)) := fun l => by
      rw [aeval_scalar_map (pderiv_int_map_smul_compat (hξ i) l), smul_eq_mul]; rfl
    simp only [Matrix.of_apply, hx, hd', mv_polynomial_log_derivative, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
