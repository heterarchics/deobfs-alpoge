module
public import Proofs.finite_probability_entropy

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.fiber_chart_growth

theorem entropy_upper_bound_gaussian_sum_quadratic_forms {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (Φ : α → ℝ) :
    entropy_decomposition_determinant.gl_index_type.H Y ≤ (∑ ω, Φ (Y ω)) / Fintype.card Ω + Real.log (∑ a ∈ s, Real.exp (-Φ a)) := by
  classical
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have h_pos_n : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set I := Finset.univ.image Y with hI
  set Z : ℝ := ∑ a ∈ s, Real.exp (-Φ a) with one_point_weighted_sum_probabilistic_independence_bounds
  have hIs : I ⊆ s := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    exact hs ω
  obtain ⟨omega_singleton⟩ := (inferInstance : Nonempty Ω)
  have norm_sum_pos : 0 < Z := Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y omega_singleton, hs omega_singleton⟩
  have hpr : ∀ a, entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a) = ((Finset.univ.filter fun ω => Y ω = a).card : ℝ) / N := by
    intro a
    unfold entropy_decomposition_determinant.gl_index_type.probability_x
    congr 3
  have p_pos_x : ∀ a ∈ I, 0 < entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    rw [hpr]
    apply div_pos _ h_pos_n
    exact_mod_cast Finset.card_pos.mpr ⟨ω, by simp⟩
  have h_sieve_weight_2 : (∑ ω, Φ (Y ω)) / N = ∑ a ∈ I, entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a) * Φ a := by
    rw [Finset.sum_comp, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpr, nsmul_eq_mul]
    field_simp
  have house_one_le_one_house_function_and_theta_polynomials : ∑ a ∈ I, entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a) = 1 := by
    have h := Finset.card_eq_sum_card_image Y (Finset.univ : Finset Ω)
    simp_rw [hpr, ← Finset.sum_div]
    rw [div_eq_one_iff_eq h_pos_n.ne', hN, Finset.card_univ.symm.trans h]
    push_cast
    rfl
  have existence_special_eigenvector : ∀ a ∈ I, Real.negMulLog (entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a)) ≤
      entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a) * Φ a + entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a)) := by
    intro a ha
    set p := entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a)
    have hp : 0 < p := p_pos_x a ha
    have hp' : p ≠ 0 := hp.ne'
    have hx : 0 < Real.exp (-Φ a) / (Z * p) := div_pos (Real.exp_pos _) (mul_pos norm_sum_pos hp)
    have nonvanishing_log_representation := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (Real.exp_pos _).ne' (mul_pos norm_sum_pos hp).ne', Real.log_exp,
      Real.log_mul norm_sum_pos.ne' hp.ne'] at nonvanishing_log_representation
    have h2 := mul_le_mul_of_nonneg_left nonvanishing_log_representation hp.le
    have h3 : p * (Real.exp (-Φ a) / (Z * p) - 1) = Real.exp (-Φ a) / Z - p := by
      field_simp
    rw [h3] at h2
    rw [Real.negMulLog]
    nlinarith [h2]
  have h_finset_sum : ∑ a ∈ I, Real.exp (-Φ a) ≤ Z :=
    Finset.sum_le_sum_of_subset_of_nonneg hIs (fun a _ _ => (Real.exp_pos _).le)
  have hH : entropy_decomposition_determinant.gl_index_type.H Y = ∑ a ∈ I, Real.negMulLog (entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a)) := by
    unfold entropy_decomposition_determinant.gl_index_type.H
    rfl
  rw [hH, h_sieve_weight_2]
  calc ∑ a ∈ I, Real.negMulLog (entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a))
      ≤ ∑ a ∈ I, (entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a) * Φ a + entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a))) := Finset.sum_le_sum existence_special_eigenvector
    _ = ∑ a ∈ I, entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a) * Φ a + Real.log Z
        + ((∑ a ∈ I, Real.exp (-Φ a)) / Z - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        house_one_le_one_house_function_and_theta_polynomials, ← Finset.sum_div, one_mul]
    _ ≤ ∑ a ∈ I, entropy_decomposition_determinant.gl_index_type.probability_x (fun ω => Y ω = a) * Φ a + Real.log Z := by
      have : (∑ a ∈ I, Real.exp (-Φ a)) / Z ≤ 1 := (div_le_one norm_sum_pos).mpr h_finset_sum
      linarith

end spectral_character_approximation.Filter.fiber_chart_growth
