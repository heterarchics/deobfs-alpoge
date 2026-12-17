import Mathlib

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.dimension_and_common_zero

variable {L : Type} [Field L]

private lemma homogeneous_form_scaling {F : MvPolynomial (Fin 3) L} {n : ℕ}
    (hF : F.IsHomogeneous n) (t : L) (x : Fin 3 → L) : eval (t • x) F = t ^ n * eval x F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = n := by
    have := hF (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private lemma krull_dim_three_var_poly : ringKrullDim (MvPolynomial (Fin 3) L) = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

private lemma ideal_height_bound_three_vars {I : Ideal (MvPolynomial (Fin 3) L)} (hI : I ≠ ⊤) : I.height ≤ 3 := by
  have := Ideal.height_le_ringKrullDim_of_ne_top hI
  rw [krull_dim_three_var_poly] at this
  exact WithBot.coe_le_coe.mp this

private lemma minimal_prime_height_at_least_two {A B : MvPolynomial (Fin 3) L} (h_poly_coeff_nonneg : A ≠ 0) (hAB : IsRelPrime A B)
    {P : Ideal (MvPolynomial (Fin 3) L)} (hP : P ∈ (Ideal.span {A, B}).minimalPrimes) :
    2 ≤ P.height := by
  have hPp : P.IsPrime := hP.1.1
  have h_sigma_3 : A ∈ P := hP.1.2 (Ideal.subset_span (by simp))
  have h_matrix_action : B ∈ P := hP.1.2 (Ideal.subset_span (by simp))
  have hann_ne_bot : P ≠ ⊥ := fun h => h_poly_coeff_nonneg (by rw [h] at h_sigma_3; simpa using h_sigma_3)
  have h0 : P.height ≠ 0 := fun h => hann_ne_bot (Ideal.height_eq_zero_iff_eq_bot.mp h)
  have h1 : P.height ≠ 1 := by
    intro h1
    obtain ⟨π, h_log_norm_eq, hπ⟩ := hPp.exists_mem_prime_of_ne_bot hann_ne_bot
    have h_poly_decomp := Ideal.eq_span_singleton_of_height_eq_one h1 h_log_norm_eq hπ
    rw [h_poly_decomp, Ideal.mem_span_singleton] at h_sigma_3 h_matrix_action
    exact hπ.not_isUnit (hAB h_sigma_3 h_matrix_action)
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hk] at hlt h0 h1
  norm_cast at hlt h0 h1
  omega

theorem common_zero_is_trivial [IsAlgClosed L] {m : ℕ}
    {A B l : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m)
    (hl : l.IsHomogeneous 1) (h_poly_coeff_nonneg : A ≠ 0) (hAB : IsRelPrime A B)
    (hP : ∀ P ∈ (Ideal.span {A, B}).minimalPrimes, l ∉ P) (x : Fin 3 → L)
    (hx : eval x l = 0) (hxA : eval x A = 0) (hxB : eval x B = 0) : x = 0 := by
  classical
  by_contra hx0
  set J : Ideal (MvPolynomial (Fin 3) L) := Ideal.span {l, A, B} with def_j_eq
  have left_kernel_of_one_minus_eps : 3 ≤ J.height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q hQ => ?_
    have hQp : Q.IsPrime := hQ.1.1
    have h_span_leq_q : Ideal.span {A, B} ≤ Q := by
      refine Ideal.span_le.mpr fun y hy => hQ.1.2 (Ideal.subset_span ?_)
      rcases hy with rfl | rfl <;> simp
    obtain ⟨P, h_min_prime, hPQ⟩ := Ideal.exists_minimalPrimes_le h_span_leq_q
    have := h_min_prime.1.1
    have h_l_bound : l ∈ Q := hQ.1.2 (Ideal.subset_span (by simp))
    have hlt : P < Q := lt_of_le_of_ne hPQ fun h => hP P h_min_prime (h ▸ h_l_bound)
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h2 := minimal_prime_height_at_least_two h_poly_coeff_nonneg hAB h_min_prime
    calc (3 : ℕ∞) = 2 + 1 := by norm_num
      _ ≤ P.height + 1 := by gcongr
      _ ≤ Q.height := h3
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let Q : L → Ideal (MvPolynomial (Fin 3) L) := fun s => vanishingIdeal L {s • x}
  have hbound_2 : ∀ s, J ≤ Q s := by
    intro s
    refine Ideal.span_le.mpr fun y hy => ?_
    rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff]
    change eval (s • x) y = 0
    rcases hy with rfl | rfl | rfl
    · rw [homogeneous_form_scaling hl, hx, mul_zero]
    · rw [homogeneous_form_scaling hA, hxA, mul_zero]
    · rw [homogeneous_form_scaling hB, hxB, mul_zero]
  have exists_orthogonal_nilpotent_element : ∀ s, Q s ∈ J.minimalPrimes := fun s =>
    Ideal.mem_minimalPrimes_of_height_le (hbound_2 s)
      (le_trans (ideal_height_bound_three_vars Ideal.IsPrime.ne_top') left_kernel_of_one_minus_eps)
  have hinj : Function.Injective Q := by
    intro s s' hss'
    have hmem : X i - C (s * x i) ∈ Q s := by
      rw [mem_vanishingIdeal_singleton_iff]
      change eval (s • x) _ = 0
      simp
    have tau_maps_into_o : X i - C (s * x i) ∈ Q s' := hss' ▸ hmem
    rw [mem_vanishingIdeal_singleton_iff] at tau_maps_into_o
    change eval (s' • x) _ = 0 at tau_maps_into_o
    simp only [map_sub, eval_X, eval_C, Pi.smul_apply, smul_eq_mul] at tau_maps_into_o
    have : (s' - s) * x i = 0 := by linear_combination tau_maps_into_o
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hi)).symm
  exact Set.infinite_range_of_injective hinj
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset (Set.range_subset_iff.mpr exists_orthogonal_nilpotent_element))

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.dimension_and_common_zero
