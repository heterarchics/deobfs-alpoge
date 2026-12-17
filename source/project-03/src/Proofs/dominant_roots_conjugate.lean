import Proofs.conjugate_approximation

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem root_in_special_set {i : Fin s}
    (hi : β i = (max_abs_char_root β : ℂ)) : i ∈ dominant_roots_indices β := by
  have hρ : 0 ≤ max_abs_char_root β := NNReal.coe_nonneg _
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

theorem nonreal_root_conjugate (hinj : Function.Injective β)
    (hq : multiplicative_independence_height_and_lattice_definitions β) {i₀ i : Fin s} (hi₀ : β i₀ = (max_abs_char_root β : ℂ))
    (hi : i ∈ dominant_roots_indices β) (kernel_nonzero : i ≠ i₀) : starRingEnd ℂ (β i) ≠ β i := by
  intro h
  have hρ : (max_abs_char_root β : ℂ) ≠ 0 := hi₀ ▸ hq.1 i₀
  have hnorm : ‖β i‖ = max_abs_char_root β := (Finset.mem_filter.1 hi).2
  have h_delta_bound_4 : 0 ≤ max_abs_char_root β := hnorm ▸ norm_nonneg _
  have hasFDeriv_im_of_hasDerivAt : (β i).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  have hx : β i = ((β i).re : ℂ) := Complex.ext (by simp) (by simp [hasFDeriv_im_of_hasDerivAt])
  rw [hx, Complex.norm_real, Real.norm_eq_abs] at hnorm
  rcases (abs_eq h_delta_bound_4).1 hnorm with h1 | h1
  · exact kernel_nonzero (hinj (by rw [hx, hi₀, h1]))
  · refine hq.2 i i₀ kernel_nonzero 2 two_pos ?_
    rw [hx, hi₀, h1, Complex.ofReal_neg, neg_div, div_self hρ]
    norm_num

theorem degree_bound_and_parity (hinj : Function.Injective β)
    (hq : multiplicative_independence_height_and_lattice_definitions β)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (max_abs_char_root β : ℂ))
    (h_bound_6 : (Q i₀).natDegree = max_polynomial_degree β Q) (hj : j ∈ dominant_roots_indices β)
    (sieve_bound : β j ≠ (max_abs_char_root β : ℂ)) (h_nat_degree_eq_7 : (Q j).natDegree = max_polynomial_degree β Q) :
    3 * max_polynomial_degree β Q + 3 ≤ total_degree_plus_one β Q ∧
      Even (total_degree_plus_one β Q - (max_polynomial_degree β Q + 1)) := by
  classical
  choose g hg using nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  set T := (dominant_roots_indices β).erase i₀
  have total_coeff_degree : ∀ i, (Q (g i)).natDegree = (Q i).natDegree := fun i => by
    rw [(hg i).2]
    exact natDegree_map_eq_of_injective (starRingEnd ℂ).injective _
  have hgg : ∀ i, g (g i) = i := fun i => hinj (by rw [(hg _).1, (hg i).1]; simp)
  have hmem : ∀ i ∈ T, g i ∈ T := by
    intro i hi
    obtain ⟨kernel_nonzero, fiber_product_construction⟩ := Finset.mem_erase.1 hi
    refine Finset.mem_erase.2 ⟨fun h => kernel_nonzero (hinj ?_), ?_⟩
    · have h1 : starRingEnd ℂ (β i) = β i₀ := by rw [← (hg i).1, h]
      have h2 := congrArg (starRingEnd ℂ) h1
      rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
      rw [h2, hi₀]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [(hg i).1, Complex.norm_conj]
      exact (Finset.mem_filter.1 fiber_product_construction).2
  have hfix : ∀ i ∈ T, g i ≠ i := by
    intro i hi h
    obtain ⟨kernel_nonzero, fiber_product_construction⟩ := Finset.mem_erase.1 hi
    exact nonreal_root_conjugate hinj hq hi₀ fiber_product_construction kernel_nonzero (by rw [← (hg i).1, h])
  have h_root_in_set : i₀ ∈ dominant_roots_indices β := root_in_special_set hi₀
  have hsplit : total_degree_plus_one β Q = ((Q i₀).natDegree + 1) + ∑ i ∈ T, ((Q i).natDegree + 1) :=
    (Finset.add_sum_erase _ _ h_root_in_set).symm
  have h_j_not_mem_t : j ∈ T := Finset.mem_erase.2 ⟨fun h => sieve_bound (h ▸ hi₀), hj⟩
  have h_lift_preserves_pair : 2 * (max_polynomial_degree β Q + 1) ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := by
    have hsub : ({j, g j} : Finset (Fin s)) ⊆ T := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h_j_not_mem_t
      · rw [Finset.mem_singleton.1 hi]; exact hmem j h_j_not_mem_t
    calc 2 * (max_polynomial_degree β Q + 1)
        = ∑ i ∈ ({j, g j} : Finset (Fin s)), ((Q i).natDegree + 1) := by
          rw [Finset.sum_pair (hfix j h_j_not_mem_t).symm, total_coeff_degree, h_nat_degree_eq_7]; ring
      _ ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := Finset.sum_le_sum_of_subset hsub
  have heven : Even (∑ i ∈ T, ((Q i).natDegree + 1)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
    refine Finset.sum_involution (fun i _ => g i) (fun i _ => ?_) (fun i hi _ => hfix i hi)
      (fun i hi => hmem i hi) (fun i _ => hgg i)
    rw [total_coeff_degree]
    exact CharTwo.add_self_eq_zero _
  rw [hsplit, h_bound_6]
  refine ⟨by omega, ?_⟩
  rwa [Nat.add_sub_cancel_left]

theorem second_implication_chain_instance_exponential_and_computability_lemmas : second_implication_chain_degree_exclusion := by
  intro hcan bounded_integral_power_and_root h_lift_preserves_pair k H a u hrec r hr s β Q group_convolution_form hs hst h_log_nonneg_19
  obtain ⟨-, hq, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := hcan k H a u hrec r hr s β Q group_convolution_form
  obtain ⟨i₀, hi₀, h_bound_6⟩ := bounded_integral_power_and_root k H a u hrec r hr s β Q group_convolution_form hs h_log_nonneg_19
  obtain ⟨he, j, hj, sieve_bound, h_nat_degree_eq_7⟩ := h_lift_preserves_pair k H a u hrec r hr s β Q group_convolution_form hs hst h_log_nonneg_19
  obtain ⟨independent_on_Z, t, ht⟩ :=
    degree_bound_and_parity group_convolution_form.1 hq nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hi₀ h_bound_6 hj sieve_bound h_nat_degree_eq_7
  omega

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
