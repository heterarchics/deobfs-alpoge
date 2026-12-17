module
public import Proofs.integral_closure_adjoin_3

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler.integral_closure_valuation_3
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem minimal_integral_family.degree_bound_integral_over_adjoin
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (exists_orthogonal_nilpotent_element : minimal_integral_family k t ω)
    (c : ι → k[X]) {D : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (c l) * ω l) * t⁻¹ ^ D))
    (l : ι) (hl : c l ≠ 0) : (c l).natDegree + minimal_integral_power k t (ω l) ≤ D := by
  classical
  have height_of_finite_family_nonneg := transcendental_implies_nonzero_heights_valuations_kahler ht
  have hω := exists_orthogonal_nilpotent_element.1
  obtain ⟨d, hd⟩ : ∃ d : ι → ℕ, d = fun l => minimal_integral_power k t (ω l) := ⟨_, rfl⟩
  have hdl : ∀ l, minimal_integral_power k t (ω l) = d l := fun l => by rw [hd]
  rw [hdl]
  by_contra hcon
  push Not at hcon
  let T := univ.filter fun l => c l ≠ 0
  obtain ⟨M, matrix_def_proof⟩ : ∃ M, M = T.sup fun l => (c l).natDegree + d l := ⟨_, rfl⟩
  have h_u_exists : l ∈ T := mem_filter.2 ⟨mem_univ l, hl⟩
  have hM : ∀ l ∈ T, (c l).natDegree + d l ≤ M := fun l hl => by
    rw [matrix_def_proof]
    exact le_sup (f := fun l => (c l).natDegree + d l) hl
  have h_mult_jacobian : D < M := lt_of_lt_of_le hcon (hM l h_u_exists)
  obtain ⟨l1, h_l1_mem, h_mem_eq_sup_2⟩ := exists_mem_eq_sup T ⟨l, h_u_exists⟩ fun l => (c l).natDegree + d l
  let S := T.filter fun l => (c l).natDegree + d l = M
  have h_l1_mem_s : l1 ∈ S := mem_filter.2 ⟨h_l1_mem, (matrix_def_proof.trans h_mem_eq_sup_2).symm⟩
  obtain ⟨relative_measure_of_cell_submodule, h_min_image_4, h_max_image_4⟩ := S.exists_max_image d ⟨l1, h_l1_mem_s⟩
  have hS : ∀ l ∈ S, c l ≠ 0 ∧ (c l).natDegree + d l = M := fun l hl => by
    simp only [S, T, mem_filter] at hl
    exact ⟨hl.1.2, hl.2⟩
  let lc : ι → k := fun l => (c l).leadingCoeff
  let g : K := ∑ l, if l ∈ S then algebraMap k K (lc l) * t ^ (M - d l) * ω l else 0
  let r : ι → k[X] := fun l => c l - if l ∈ S then C (lc l) * X ^ (M - d l) else 0
  have hr : ∀ l, IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t (r l) * ω l * t⁻¹ ^ (M - 1)) := by
    intro l
    by_cases hr0 : r l = 0
    · rw [hr0, map_zero, zero_mul, zero_mul]
      exact isIntegral_zero
    refine integral_after_inverting_t height_of_finite_family_nonneg (hω.integral l) ?_
    rw [hdl]
    by_cases h_large_prime : l ∈ S
    · obtain ⟨hc0, hcM⟩ := hS l h_large_prime
      have hasFDeriv_re_of_hasDerivAt : r l = (c l).eraseLead := by
        simp only [r, h_large_prime, ↓reduceIte]
        rw [show M - d l = (c l).natDegree by omega]
        exact sub_eq_of_eq_add (eraseLead_add_C_mul_X_pow (c l)).symm
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero (c l) with hlt | h0
      · rw [hasFDeriv_re_of_hasDerivAt]
        omega
      · exact absurd (hasFDeriv_re_of_hasDerivAt.trans h0) hr0
    · have hrc : r l = c l := by simp [r, h_large_prime]
      by_cases nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : c l = 0
      · exact absurd (hrc.trans nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat) hr0
      have h_l_in_t_2 : l ∈ T := mem_filter.2 ⟨mem_univ l, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩
      have kernel_nonzero : (c l).natDegree + d l ≠ M := fun he => h_large_prime (mem_filter.2 ⟨h_l_in_t_2, he⟩)
      have := hM l h_l_in_t_2
      rw [hrc]
      omega
  have hsplit : ∑ l, aeval t (c l) * ω l = g + ∑ l, aeval t (r l) * ω l := by
    simp only [g, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases h_large_prime : l ∈ S
    · simp only [r, h_large_prime, ↓reduceIte, map_sub, map_mul, aeval_C, map_pow, aeval_X]
      ring
    · simp [r, h_large_prime]
  have hg : IsIntegral (Algebra.adjoin k {t⁻¹}) (g * t⁻¹ ^ (M - 1)) := by
    have h1 := integral_power_monotone_integral_closure_valuation_2 h (show D ≤ M - 1 by omega)
    have h2 : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1)) := by
      rw [sum_mul]
      exact IsIntegral.sum _ fun l _ => hr l
    have independent_on_Z : g * t⁻¹ ^ (M - 1) = (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ (M - 1) -
        (∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1) := by
      rw [hsplit]
      ring
    rw [independent_on_Z]
    exact h1.sub h2
  have lead_coeff_ne_zero : lc relative_measure_of_cell_submodule ≠ 0 := leadingCoeff_ne_zero.2 (hS relative_measure_of_cell_submodule h_min_image_4).1
  let q : ι → k[X] := fun l => if l ∈ S then C (lc l / lc relative_measure_of_cell_submodule) * X ^ (d relative_measure_of_cell_submodule - d l) else 0
  let e : K := algebraMap k K 1 * ω relative_measure_of_cell_submodule + ∑ l ∈ univ.erase relative_measure_of_cell_submodule, aeval t (q l) * ω l
  have h_omega_ge_half : integral_basis_structure_integral_closure_valuation_2 k t (Function.update ω relative_measure_of_cell_submodule e) := hω.integral_family_update_one_index relative_measure_of_cell_submodule one_ne_zero q
  have h_rel_measure_bound : d relative_measure_of_cell_submodule ≤ M := by
    have := (hS relative_measure_of_cell_submodule h_min_image_4).2
    omega
  have hM1 : 1 ≤ M := by omega
  have leading_coeff_one : algebraMap k K (lc relative_measure_of_cell_submodule) ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 lead_coeff_ne_zero
  have he : e * (algebraMap k K (lc relative_measure_of_cell_submodule) * t ^ (M - d relative_measure_of_cell_submodule)) = g := by
    simp only [e, g, map_one, one_mul, add_mul, sum_mul]
    rw [← add_sum_erase _ _ (mem_univ relative_measure_of_cell_submodule)]
    simp only [h_min_image_4, ↓reduceIte]
    congr 1
    · ring
    · refine sum_congr rfl fun l _ => ?_
      by_cases h_large_prime : l ∈ S
      · have hle : d l ≤ d relative_measure_of_cell_submodule := h_max_image_4 l h_large_prime
        simp only [q, h_large_prime, ↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, map_div₀]
        rw [show M - d l = (d relative_measure_of_cell_submodule - d l) + (M - d relative_measure_of_cell_submodule) by omega, pow_add]
        field_simp
      · simp [q, h_large_prime]
  have v_le_bound_expr : e * t * t⁻¹ ^ d relative_measure_of_cell_submodule = algebraMap k K (lc relative_measure_of_cell_submodule)⁻¹ * (g * t⁻¹ ^ (M - 1)) := by
    rw [← he, map_inv₀]
    obtain ⟨a, ha⟩ : ∃ a, M - d relative_measure_of_cell_submodule = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, M - 1 = b := ⟨_, rfl⟩
    have hab : a + d relative_measure_of_cell_submodule = b + 1 := by omega
    have h1 : ∀ n : ℕ, t ^ n * t⁻¹ ^ n = 1 := fun n => by
      rw [← mul_pow, mul_inv_cancel₀ height_of_finite_family_nonneg, one_pow]
    have house_pow_le_pow_house : t * t⁻¹ ^ d relative_measure_of_cell_submodule = t ^ a * t⁻¹ ^ b := by
      calc t * t⁻¹ ^ d relative_measure_of_cell_submodule = t ^ (b + 1) * t⁻¹ ^ b * t⁻¹ ^ d relative_measure_of_cell_submodule := by
            rw [pow_succ, mul_comm (t ^ b) t, mul_assoc t, h1, mul_one]
        _ = t ^ a * t⁻¹ ^ b * (t ^ d relative_measure_of_cell_submodule * t⁻¹ ^ d relative_measure_of_cell_submodule) := by
            rw [← hab, pow_add]
            ring
        _ = t ^ a * t⁻¹ ^ b := by rw [h1, mul_one]
    rw [ha, hb, mul_assoc e t, house_pow_le_pow_house]
    field_simp
  have hint : IsIntegral (Algebra.adjoin k {t⁻¹}) (e * t * t⁻¹ ^ d relative_measure_of_cell_submodule) := by
    rw [v_le_bound_expr]
    exact (adjoin_element_is_integral (Subalgebra.algebraMap_mem _ _)).mul hg
  have h_result_15 : IsIntegral (Algebra.adjoin k {t}) e := by
    simpa using h_omega_ge_half.integral relative_measure_of_cell_submodule
  have he0 : e ≠ 0 := by
    simpa using (h_omega_ge_half.integral_basis_independent hcard).ne_zero relative_measure_of_cell_submodule
  rcases Nat.eq_zero_or_pos (d relative_measure_of_cell_submodule) with h0 | hpos
  · apply he0
    refine vanishing_integral_element hK ht h_result_15 ?_
    simpa [h0] using hint
  · have hle : minimal_integral_power k t e ≤ d relative_measure_of_cell_submodule - 1 := by
      apply minimal_power_bound
      obtain ⟨j, hj⟩ : ∃ j, d relative_measure_of_cell_submodule = j + 1 := ⟨d relative_measure_of_cell_submodule - 1, by omega⟩
      have h_e_s_in_j : e * t * t⁻¹ ^ d relative_measure_of_cell_submodule = e * t⁻¹ ^ (d relative_measure_of_cell_submodule - 1) := by
        rw [hj, pow_succ, Nat.add_sub_cancel]
        field_simp
      rw [← h_e_s_in_j]
      exact hint
    have hsum := exists_orthogonal_nilpotent_element.2 _ h_omega_ge_half
    simp only [hdl] at hsum
    have h_update_col : ∑ l, minimal_integral_power k t (Function.update ω relative_measure_of_cell_submodule e l) + d relative_measure_of_cell_submodule =
        ∑ l, d l + minimal_integral_power k t e := by
      rw [← add_sum_erase _ _ (mem_univ relative_measure_of_cell_submodule), ← add_sum_erase _ _ (mem_univ relative_measure_of_cell_submodule)]
      have h_prod_bound_2 : ∑ x ∈ univ.erase relative_measure_of_cell_submodule, minimal_integral_power k t (Function.update ω relative_measure_of_cell_submodule e x) =
          ∑ x ∈ univ.erase relative_measure_of_cell_submodule, d x :=
        sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx), hdl]
      rw [h_prod_bound_2, Function.update_self]
      omega
    omega

end valuation_height_bounds_3.heights_valuations_kahler.integral_closure_valuation_3
