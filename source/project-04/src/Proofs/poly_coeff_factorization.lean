module
public import Proofs.torsion_bound_weierstrass
public import Proofs.truncated_poly_valuation

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open Polynomial Filter

private lemma coeff_divisibility_factorization {Q : ℂ[X][X]} {x : ℂ} {e : ℕ}
    (log_height_division_bound : ∀ i, (X - C x) ^ ((Q.natDegree - i) * e) ∣ Q.coeff i) (i : ℕ) :
    Q.coeff i = (X - C x) ^ ((Q.natDegree - i) * e) *
      (Q.coeff i /ₘ (X - C x) ^ ((Q.natDegree - i) * e)) := by
  have hm : ((X - C x) ^ ((Q.natDegree - i) * e)).Monic := (monic_X_sub_C x).pow _
  have h := modByMonic_add_div (Q.coeff i) ((X - C x) ^ ((Q.natDegree - i) * e))
  rw [(modByMonic_eq_zero_iff_dvd hm).2 (log_height_division_bound i), zero_add] at h
  exact h.symm

theorem root_of_transformed_polynomial {Q : ℂ[X][X]} (hQ : Q.Monic) {x z₀ : ℂ} {e : ℕ}
    {J : ℂ → ℂ} (left_kernel_of_one_minus_eps : ContinuousAt J z₀) (hJx : J z₀ = x)
    (j_nonzero : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, J z ≠ x)
    {ι : Type*} [Fintype ι] {F H : ι → ℂ → ℂ} (hH : ∀ k, ContinuousAt (H k) z₀)
    (hF : ∀ᶠ z in nhds z₀, ∀ k, F k z = (J z - x) ^ e * H k z)
    (H_product_rule : ∀ᶠ z in nhds z₀, Q.map (evalRingHom (J z)) = ∏ k, (X - C (F k z)))
    (log_height_division_bound : ∀ i, (X - C x) ^ ((Q.natDegree - i) * e) ∣ Q.coeff i) (k₀ : ι) :
    (truncated_polynomial_transform Q x e).IsRoot (H k₀ z₀) := by
  let g : ℂ → ℂ := fun z => ∑ i ∈ Finset.range (Q.natDegree + 1),
    (Q.coeff i /ₘ (X - C x) ^ ((Q.natDegree - i) * e)).eval (J z) * H k₀ z ^ i
  have hg : Tendsto g (nhds z₀) (nhds (g z₀)) :=
    tendsto_finsetSum _ fun i _ =>
      ((Polynomial.continuous _).continuousAt.comp left_kernel_of_one_minus_eps).mul ((hH k₀).pow i)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, g z = 0 := by
    filter_upwards [j_nonzero, eventually_nhdsWithin_of_eventually_nhds hF,
      eventually_nhdsWithin_of_eventually_nhds H_product_rule] with z hz h_normalized_ratio hpz
    have ht : J z - x ≠ 0 := sub_ne_zero.2 hz
    have bounded_integral_power_and_root : (Q.map (evalRingHom (J z))).eval (F k₀ z) = 0 := by
      rw [hpz, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp)
    rw [eval_map, eval₂_eq_sum_range, h_normalized_ratio k₀] at bounded_integral_power_and_root
    have key : ∀ i ∈ Finset.range (Q.natDegree + 1),
        (evalRingHom (J z)) (Q.coeff i) * ((J z - x) ^ e * H k₀ z) ^ i =
          (J z - x) ^ (Q.natDegree * e) *
            ((Q.coeff i /ₘ (X - C x) ^ ((Q.natDegree - i) * e)).eval (J z) * H k₀ z ^ i) := by
      intro i hi
      have fiber_product_construction : i ≤ Q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      conv_lhs => rw [coeff_divisibility_factorization log_height_division_bound i]
      simp only [coe_evalRingHom, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      have hde : Q.natDegree * e = (Q.natDegree - i) * e + e * i := by
        rw [mul_comm e i, ← add_mul, Nat.sub_add_cancel fiber_product_construction]
      rw [hde, pow_add, mul_pow, ← pow_mul]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum] at bounded_integral_power_and_root
    exact (mul_eq_zero.1 bounded_integral_power_and_root).resolve_left (pow_ne_zero _ ht)
  have h0 : g z₀ = 0 :=
    tendsto_nhds_unique (hg.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (house_zero_eq_zero_house_function_and_theta_polynomials.mono fun z hz => hz.symm))
  rw [IsRoot.def, truncated_polynomial_transform, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  simpa only [g, hJx] using h0

end valuation_height_bounds_4.entropy_structure
