import Proofs.laurent_series_derivative_5
import Proofs.bounded_holomorphic_subalgebra

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.laurent_series_map_coefficients
open integral_covering_and_lifting

variable {R : Type} [CommRing R]

private lemma laurent_derivative_coeff_laurent_series_map_coefficients (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma product_of_power_series_nonneg_coeffs {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : ∀ m < 0, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : nat_log_eval.1 < 0
  · rw [hx _ h, zero_mul]
  · rw [hy nat_log_eval.2 (by omega), mul_zero]

private lemma witt_vector_mul_coeff_zero {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
  · intro nat_log_eval hij kernel_nonzero
    rw [Finset.mem_antidiagonal] at hij
    by_cases h : nat_log_eval.1 < 0
    · rw [hx _ h, zero_mul]
    · by_cases h' : nat_log_eval.2 < 0
      · rw [hy _ h', mul_zero]
      · exact absurd (Prod.ext (by omega) (by omega)) kernel_nonzero
  · intro h
    by_cases hx0 : x.coeff 0 = 0
    · rw [hx0, zero_mul]
    by_cases hy0 : y.coeff 0 = 0
    · rw [hy0, mul_zero]
    exact absurd (Finset.mem_antidiagonal.mpr (by simp [hx0, hy0])) h

private def map_data {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := by
    ext n
    rw [HahnSeries.map_coeff]
    by_cases hn : n = 0 <;> simp [hn, HahnSeries.coeff_one]
  map_mul' x y := by
    have e : ∀ z : R⸨X⸩, z.map φ = z.map (φ : R →ₙ+* R') := fun z => by ext; rfl
    rw [e (x * y), e x, e y]
    exact HahnSeries.map_mul _
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma laurent_map_coeff_apply {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (map_data φ y).coeff n = φ (y.coeff n) := rfl

private lemma laurent_map_eq_induced_hom {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    y.map φ = map_data φ y := rfl

private lemma derivative_commutes_with_map_laurent_series_map_coefficients {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    LaurentSeries.derivative R' (map_data φ y) = map_data φ (LaurentSeries.derivative R y) := by
  ext n
  rw [laurent_derivative_coeff_laurent_series_map_coefficients, laurent_map_coeff_apply, laurent_map_coeff_apply, laurent_derivative_coeff_laurent_series_map_coefficients, map_mul, map_intCast]

private lemma aeval_commutes_with_map_laurent_series_map_coefficients {R' : Type} [CommRing R'] (φ : R →+* R') {σ : Type}
    (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    aeval (fun i => map_data φ (v i)) (map φ P) = map_data φ (aeval v P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r n
  rw [RingHom.comp_apply, RingHom.comp_apply, laurent_map_coeff_apply, integral_covering_and_lifting.hahn_algebra_map_single_zero,
    integral_covering_and_lifting.hahn_algebra_map_single_zero, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem relation_preserved_under_map_laurent_series_map_coefficients {G : quotient_etale_pderiv_vanishing R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : hensel_lift_data G x X ρ)
    (R' : Type) [CommRing R'] (φ : R →+* R') :
    hensel_lift_data (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ) := by
  obtain ⟨h0, hc, hρ, hu, h_shift_degree_eq⟩ := h
  have e : ∀ y : R⸨X⸩, y.map φ = map_data φ y := laurent_map_eq_induced_hom φ
  refine ⟨?_, fun i => ⟨by simp [(hc i).1], fun n hn => by simp [(hc i).2 n hn]⟩,
    fun n hn => by simp [hρ n hn], by simpa using hu.map φ, ?_⟩
  · simp only [e]
    rw [aeval_commutes_with_map_laurent_series_map_coefficients, h0, map_zero]
  · have hg : ∀ j, braid_vector (map φ G) (fun i => map_data φ (X i)) j = map_data φ (braid_vector G X j) := by
      intro j
      simp only [braid_vector, pderiv_map]
      exact aeval_commutes_with_map_laurent_series_map_coefficients φ X _
    have hd : ∀ i, LaurentSeries.derivative R' (map_data φ (X i)) =
        map_data φ (LaurentSeries.derivative R (X i)) := fun i => derivative_commutes_with_map_laurent_series_map_coefficients φ (X i)
    simp only [e]
    funext j
    have hj := congrArg (map_data φ) (congrFun h_shift_degree_eq j)
    fin_cases j <;> simpa [cross_apply, hg, hd, map_sub, map_mul] using hj

private lemma algHom_commutes_with_aeval_alg_hom_evaluation_kernel {σ : Type} (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    Φ (aeval v P) = aeval (fun i => Φ (v i)) P := by
  rw [aeval_def, aeval_def, ← AlgHom.coe_toRingHom, eval₂_comp_left]
  congr 1
  ext r
  simp

theorem vandermonde_map_and_relation_under_alg_equiv {G : quotient_etale_pderiv_vanishing R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : hensel_lift_data G x X ρ) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism μ Φ) :
    (special_subalgebra X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = special_subalgebra (Φ ∘ X) ∧
      ∃ ρ', hensel_lift_data G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0 := by
  obtain ⟨h0, hc, hρ, hu, h_shift_degree_eq⟩ := h
  have phi_zero : ∀ y : R⸨X⸩, (∀ m < 0, y.coeff m = 0) →
      (∀ m < 0, (Φ y).coeff m = 0) ∧ (Φ y).coeff 0 = y.coeff 0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hΦ 0 y hy
    exact ⟨h1, by rw [h2]; simp⟩
  refine ⟨bounded_holomorphic_subalgebra.subalgebra_map_under_iso X Φ fun i => (phi_zero _ (hc i).2).2, ?_⟩
  set t := Φ (single 1 1) with ht
  have height_eq_one_when_in_ring := hΦ 1 (single 1 1) (fun m hm => by rw [HahnSeries.coeff_single_of_ne (by omega)])
  have hdt : ∀ m < 0, (LaurentSeries.derivative R t).coeff m = 0 := fun m hm => by
    rw [laurent_derivative_coeff_laurent_series_map_coefficients, height_eq_one_when_in_ring.1 (m + 1) (by omega), mul_zero]
  have h_deriv_coeff_zero : (LaurentSeries.derivative R t).coeff 0 = μ := by
    rw [laurent_derivative_coeff_laurent_series_map_coefficients, zero_add, height_eq_one_when_in_ring.2]
    simp
  obtain ⟨rho_cont_diff, h_pow_bound_4⟩ := phi_zero ρ hρ
  have complex_sign_to_zmod2 : (Φ ρ * LaurentSeries.derivative R t).coeff 0 = μ * ρ.coeff 0 := by
    rw [witt_vector_mul_coeff_zero rho_cont_diff hdt, h_pow_bound_4, h_deriv_coeff_zero, mul_comm]
  have hg : ∀ j, braid_vector G (Φ ∘ X) j = Φ (braid_vector G X j) := fun j => by
    simp only [braid_vector]
    exact (algHom_commutes_with_aeval_alg_hom_evaluation_kernel (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X _).symm
  have hd : ∀ i, LaurentSeries.derivative R (Φ (X i)) =
      Φ (LaurentSeries.derivative R (X i)) * LaurentSeries.derivative R t := fun i =>
    bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hensel_laurent_derivatives.laurent_series_derivative_properties.derivative_equiv_mul_derivative_single hΦ (X i)
  refine ⟨Φ ρ * LaurentSeries.derivative R t, ⟨?_, fun i => ⟨?_, ?_⟩,
    product_of_power_series_nonneg_coeffs rho_cont_diff hdt, ?_, ?_⟩, complex_sign_to_zmod2⟩
  · have := algHom_commutes_with_aeval_alg_hom_evaluation_kernel (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X G
    rw [h0, map_zero] at this
    exact this.symm
  · exact (phi_zero _ (hc i).2).2.trans (hc i).1
  · exact (phi_zero _ (hc i).2).1
  · rw [complex_sign_to_zmod2]
    exact μ.isUnit.mul hu
  · funext j
    have hj := congrArg Φ (congrFun h_shift_degree_eq j)
    fin_cases j <;>
    · simp only [cross_apply, Pi.smul_apply, smul_eq_mul, hg, hd, Function.comp_apply] at hj ⊢
      simp only [map_sub, map_mul, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] at hj ⊢
      linear_combination LaurentSeries.derivative R t * hj

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.laurent_series_map_coefficients
