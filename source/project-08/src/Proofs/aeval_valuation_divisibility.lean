module
public import Proofs.bounded_coefficient_polynomial

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain PowerSeries

private theorem ring_hom_comm_aeval {σ A A' : Type} [CommRing A] [CommRing A'] [Algebra ℤ A]
    [Algebra ℤ A'] (f : A →+* A') (g : σ → A) (F : MvPolynomial σ ℤ) :
    f (MvPolynomial.aeval g F) = MvPolynomial.aeval (f ∘ g) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_congruent_mod_ideal {σ A : Type} [CommRing A] [Algebra ℤ A] (I : Ideal A) (g g' : σ → A)
    (h : ∀ i, g i - g' i ∈ I) (F : MvPolynomial σ ℤ) :
    MvPolynomial.aeval g F - MvPolynomial.aeval g' F ∈ I := by
  rw [← Ideal.Quotient.eq, ring_hom_comm_aeval, ring_hom_comm_aeval]
  have hg : (Ideal.Quotient.mk I) ∘ g = (Ideal.Quotient.mk I) ∘ g' :=
    funext fun i => Ideal.Quotient.eq.mpr (h i)
  rw [hg]

private theorem rational_polynomial_with_integer_coefficients_lift {σ : Type} {B : MvPolynomial σ ℚ}
    (hB : ∀ m, ∃ z : ℤ, B.coeff m = z) :
    ∃ F : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) F = B := by
  classical
  choose z hz using hB
  refine ⟨∑ m ∈ B.support, MvPolynomial.monomial m (z m), ?_⟩
  ext m
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ B.support
  · rw [Finset.sum_eq_single m (fun b _ hb => by simp [MvPolynomial.coeff_monomial, hb])
      (fun h => absurd hm h)]
    simp [hz]
  · rw [Finset.sum_eq_zero (fun b hb => by
      simp only [MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h => absurd (h ▸ hb) hm)]
    simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem x_pow_dvd_of_map_dvd {A : Type} [CommRing A] (O : Subring A) (M : ℕ) (G : O⟦X⟧)
    (h : (PowerSeries.X : A⟦X⟧) ^ M ∣ PowerSeries.map O.subtype G) :
    (PowerSeries.X : O⟦X⟧) ^ M ∣ G := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  have := h m hm
  rw [PowerSeries.coeff_map] at this
  exact Subtype.val_injective (by simpa using this)

theorem valuation_bound_aeval_valuation_height_bounds_5_2 : valuation_bound_aeval_valuation_height_bounds_5_3 := by
  intro L _ _ w B H M j₀ φ x y hB hdvd hφ hx hy
  obtain ⟨F, rfl⟩ := rational_polynomial_with_integer_coefficients_lift (fun m => (hB m).imp fun z hz => hz.1)
  have hcast : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : Fin 2 → A),
      MvPolynomial.aeval g (MvPolynomial.map (Int.castRingHom ℚ) F) =
        MvPolynomial.aeval g F := by
    intro A _ _ g
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  rw [hcast] at hdvd ⊢
  set v := w.valuation L
  set O := v.integer
  set t := x - j₀
  have t_in_o : t ∈ O := le_of_lt hx
  let h_flat_case_cond : O := ⟨t, t_in_o⟩
  let h_char_coeff_range : O⟦X⟧ := PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, hφ n⟩
  have phi_in_o : PowerSeries.map O.subtype h_char_coeff_range = φ := by
    ext n
    simp [h_char_coeff_range]
  set P := PowerSeries.trunc M h_char_coeff_range with hP
  have h_bound_33 : (PowerSeries.trunc M φ).eval t = O.subtype (P.eval h_flat_case_cond) := by
    rw [← phi_in_o, PowerSeries.trunc_map, Polynomial.eval_map, ← hP]
    exact Polynomial.eval₂_at_apply O.subtype h_flat_case_cond
  obtain ⟨c, hc1, hc⟩ : ∃ c : L, v c ≤ 1 ∧ y - j₀ - (PowerSeries.trunc M φ).eval t = t ^ M * c := by
    by_cases height_of_finite_family_nonneg : t ^ M = 0
    · have h0 := hy M
      rw [← map_pow, height_of_finite_family_nonneg, map_zero, le_zero_iff, _root_.map_eq_zero] at h0
      exact ⟨0, by simp, by simp [h0]⟩
    · refine ⟨(y - j₀ - (PowerSeries.trunc M φ).eval t) / t ^ M, ?_, by field_simp⟩
      have hpos : 0 < v t ^ M := by
        rw [← map_pow]
        exact (Valuation.pos_iff v).mpr height_of_finite_family_nonneg
      rw [map_div₀, map_pow, div_le_one₀ hpos]
      exact hy M
  let c_in_o : O := ⟨c, hc1⟩
  let ring_hom : O := (j₀ : O)
  let mem_valuation_subring : O := ring_hom + h_flat_case_cond
  let measurable_option_wrap : O := ring_hom + P.eval h_flat_case_cond + h_flat_case_cond ^ M * c_in_o
  have h_x_ne_zero : (mem_valuation_subring : L) = x := by simp [mem_valuation_subring, ring_hom, h_flat_case_cond, t]
  have h_key_input : (measurable_option_wrap : L) = y := by
    have e1 : (measurable_option_wrap : L) = (j₀ : L) + O.subtype (P.eval h_flat_case_cond) + t ^ M * c := by
      simp [measurable_option_wrap, ring_hom, c_in_o, h_flat_case_cond]
    rw [e1, ← h_bound_33]
    linear_combination -hc
  have complex_sign_to_zmod2 : MvPolynomial.aeval ![x, y] F = O.subtype (MvPolynomial.aeval ![mem_valuation_subring, measurable_option_wrap] F) := by
    rw [ring_hom_comm_aeval]
    congr 1
    ext i
    fin_cases i
    · simp [h_x_ne_zero]
    · simp [h_key_input]
  set I : Ideal O := Ideal.span {h_flat_case_cond ^ M}
  have h1 : MvPolynomial.aeval ![mem_valuation_subring, measurable_option_wrap] F - MvPolynomial.aeval ![mem_valuation_subring, ring_hom + P.eval h_flat_case_cond] F ∈ I := by
    apply aeval_congruent_mod_ideal
    intro i
    fin_cases i
    · change mem_valuation_subring - mem_valuation_subring ∈ I
      rw [sub_self]
      exact I.zero_mem
    · change measurable_option_wrap - (ring_hom + P.eval h_flat_case_cond) ∈ I
      rw [add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h2 : MvPolynomial.aeval ![mem_valuation_subring, ring_hom + P.eval h_flat_case_cond] F ∈ I := by
    let g : Fin 2 → Polynomial O := ![Polynomial.C ring_hom + Polynomial.X, Polynomial.C ring_hom + P]
    let f_pair : Fin 2 → O⟦X⟧ := ![PowerSeries.C ring_hom + PowerSeries.X, PowerSeries.C ring_hom + h_char_coeff_range]
    have hG : (PowerSeries.X : O⟦X⟧) ^ M ∣ MvPolynomial.aeval f_pair F := by
      apply x_pow_dvd_of_map_dvd
      have is_unit_preserved_under_ring_map : (PowerSeries.map O.subtype) ∘ f_pair =
          ![PowerSeries.C (j₀ : L) + PowerSeries.X, PowerSeries.C (j₀ : L) + φ] := by
        ext i : 1
        fin_cases i
        · simp [f_pair, ring_hom]
        · simp [f_pair, ring_hom, phi_in_o]
      rw [ring_hom_comm_aeval (PowerSeries.map O.subtype), is_unit_preserved_under_ring_map]
      convert hdvd using 3 <;>
      exact Algebra.algebra_ext _ _ fun r => (eq_intCast _ r).trans (eq_intCast _ r).symm
    have log_height_comp : (PowerSeries.X : O⟦X⟧) ^ M ∣ (P : O⟦X⟧) - h_char_coeff_range := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hm, sub_self]
    have hsub := aeval_congruent_mod_ideal (Ideal.span {(PowerSeries.X : O⟦X⟧) ^ M})
      (Polynomial.coeToPowerSeries.ringHom ∘ g) f_pair (by
        intro i
        rw [Ideal.mem_span_singleton]
        fin_cases i
        · simp [g, f_pair]
        · simpa [g, f_pair] using log_height_comp) F
    rw [← ring_hom_comm_aeval, Ideal.mem_span_singleton] at hsub
    have hR : (PowerSeries.X : O⟦X⟧) ^ M ∣ ((MvPolynomial.aeval g F : Polynomial O) : O⟦X⟧) := by
      have := dvd_add hsub hG
      rwa [sub_add_cancel, Polynomial.coeToPowerSeries.ringHom_apply] at this
    obtain ⟨R', hR'⟩ : (Polynomial.X : Polynomial O) ^ M ∣ MvPolynomial.aeval g F := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [PowerSeries.X_pow_dvd_iff] at hR
      simpa [Polynomial.coeff_coe] using hR d hd
    have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.eval h_flat_case_cond (MvPolynomial.aeval g F) =
        MvPolynomial.aeval ![mem_valuation_subring, ring_hom + P.eval h_flat_case_cond] F := by
      rw [← Polynomial.coe_evalRingHom, ring_hom_comm_aeval (Polynomial.evalRingHom h_flat_case_cond)]
      congr 1
      ext i : 1
      fin_cases i
      · simp [g, mem_valuation_subring, add_comm]
      · simp [g]
    rw [← homogeneous_form_eval_diophantine_approximation_main_2, hR', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have h3 : MvPolynomial.aeval ![mem_valuation_subring, measurable_option_wrap] F ∈ I := by
    simpa using I.add_mem h1 h2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h3
  rw [complex_sign_to_zmod2, ← hd, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_left' (show v (d : L) ≤ 1 from d.2)

end valuation_height_bounds_4
