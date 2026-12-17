module
public import Proofs.jacobian_linear_independence

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

namespace coprime_from_nonvanishing

theorem homogeneous_component_mul_top_degree {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  have key : ∀ i ∈ Finset.range (p.totalDegree + 1), ∀ j ∈ Finset.range (q.totalDegree + 1),
      homogeneousComponent (p.totalDegree + q.totalDegree)
          (homogeneousComponent i p * homogeneousComponent j q) =
        if i = p.totalDegree ∧ j = q.totalDegree then
          homogeneousComponent i p * homogeneousComponent j q else 0 := by
    intro i hi j hj
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous i p).mul (homogeneousComponent_isHomogeneous j q)))]
    simp only [Finset.mem_range] at hi hj
    exact if_congr (by omega) rfl rfl
  have e : p * q = ∑ i ∈ Finset.range (p.totalDegree + 1), ∑ j ∈ Finset.range (q.totalDegree + 1),
      homogeneousComponent i p * homogeneousComponent j q := by
    rw [← Finset.sum_mul_sum, sum_homogeneousComponent, sum_homogeneousComponent]
  rw [e, map_sum,
    Finset.sum_congr rfl fun i hi => (map_sum _ _ _).trans (Finset.sum_congr rfl fun j hj => key i hi j hj)]
  simp [ite_and]

theorem nonunit_factor_degree_and_divisibility {F : Type*} [Field F] {W d : MvPolynomial (Fin 2) F} {D : ℕ}
    (hW : W.IsHomogeneous D) (h_w_nonneg : W ≠ 0) (hd : d ∣ W) (hu : ¬ IsUnit d) :
    0 < d.totalDegree ∧ homogeneousComponent d.totalDegree d ∣ W := by
  obtain ⟨q, rfl⟩ := hd
  have moller_character_formula : d ≠ 0 := left_ne_zero_of_mul h_w_nonneg
  have zero_character_bounded_denominator : q ≠ 0 := right_ne_zero_of_mul h_w_nonneg
  refine ⟨Nat.pos_of_ne_zero fun h => hu ?_, ?_⟩
  · rw [totalDegree_eq_zero_iff_eq_C.1 h] at moller_character_formula ⊢
    exact (Ne.isUnit fun h0 => moller_character_formula (by rw [h0, map_zero])).map C
  · have total_coeff_degree : D = d.totalDegree + q.totalDegree := by
      rw [← hW.totalDegree h_w_nonneg, totalDegree_mul_of_isDomain moller_character_formula zero_character_bounded_denominator]
    refine ⟨homogeneousComponent q.totalDegree q, ?_⟩
    rw [← homogeneous_component_mul_top_degree, ← total_coeff_degree, homogeneousComponent_eq_self hW]

theorem homogeneous_poly_has_nontrivial_zero_over_alg_closed {K : Type*} [Field K] [IsAlgClosed K] {h : MvPolynomial (Fin 2) K}
    {n : ℕ} (hh : h.IsHomogeneous n) (hn : 0 < n) : ∃ x : Fin 2 → K, x ≠ 0 ∧ eval x h = 0 := by
  set g : Polynomial K := aeval ![Polynomial.X, 1] h with hg
  have hgh : g.homogenize n = h := Polynomial.homogenize_eq_of_isHomogeneous hh hg.symm
  by_cases h0 : g.natDegree = 0
  · refine ⟨![1, 0], fun e => by simpa using congr_fun e 0, ?_⟩
    rw [← hgh, Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.homogenize_C]
    simp [hn.ne']
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g fun e => h0 (Polynomial.natDegree_eq_of_degree_eq_some e)
    refine ⟨![z, 1], fun e => by simpa using congr_fun e 1, ?_⟩
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ p : MvPolynomial (Fin 2) K,
        Polynomial.eval z (aeval ![Polynomial.X, 1] p) = eval ![z, 1] p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => fin_cases i <;> simp [hp]
    rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← hg]
    exact hz

end coprime_from_nonvanishing

open coprime_from_nonvanishing in
theorem coprime_from_nonvanishing_2 : coprime_from_nonvanishing := by
  intro F _ U V D D' hU hV house_zero_eq_zero_house_function_and_theta_polynomials d hdU h_derivative
  by_contra hu
  have kernel_nonzero : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    have := house_zero_eq_zero_house_function_and_theta_polynomials ![1, 0] (by simp [hc.1]) (by simp [hc.2])
    simpa using congr_fun this 0
  have hpos : 0 < d.totalDegree ∧ ∀ {W : MvPolynomial (Fin 2) F} {E : ℕ}, W.IsHomogeneous E → d ∣ W →
      homogeneousComponent d.totalDegree d ∣ W := by
    refine ⟨?_, fun {W E} hW total_degree_le_n => ?_⟩
    · rcases kernel_nonzero with h | h
      · exact (nonunit_factor_degree_and_divisibility hU h hdU hu).1
      · exact (nonunit_factor_degree_and_divisibility hV h h_derivative hu).1
    · by_cases h_w_nonneg : W = 0
      · rw [h_w_nonneg]; exact dvd_zero _
      · exact (nonunit_factor_degree_and_divisibility hW h_w_nonneg total_degree_le_n hu).2
  set t := homogeneousComponent d.totalDegree d
  obtain ⟨x, hx0, hx⟩ := homogeneous_poly_has_nontrivial_zero_over_alg_closed
    ((homogeneousComponent_isHomogeneous d.totalDegree d).map (algebraMap F (AlgebraicClosure F))) hpos.1
  have hxt : aeval x t = 0 := by rwa [eval_map, ← aeval_def] at hx
  have h_theta_vanishing_2 : ∀ {W : MvPolynomial (Fin 2) F}, t ∣ W → aeval x W = 0 := by
    rintro W ⟨q, rfl⟩
    rw [map_mul, hxt, zero_mul]
  exact hx0 (house_zero_eq_zero_house_function_and_theta_polynomials x (h_theta_vanishing_2 (hpos.2 hU hdU)) (h_theta_vanishing_2 (hpos.2 hV h_derivative)))

end bounded_height_framework.height_conjectures_and_cross_ratio
