import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

namespace matrix_quadratic_form_bounds

open Complex Matrix

variable {g : ℕ}

private lemma ex_of_integer_is_one (n : ℤ) : ex (n : ℂ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by ring⟩

private lemma ex_rational_congruence {M : ℕ} (hM : 0 < M) {k : ℤ}
    (h : ex (1 / (2 * M ^ 2)) = ex (k / (2 * M ^ 2))) : ∃ n : ℤ, k = 1 + 2 * M ^ 2 * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : (k : ℂ) = 1 + 2 * M ^ 2 * (-n : ℤ) := by
    field_simp at hn
    push_cast
    linear_combination -hn
  exact_mod_cast hk

private lemma in_field {M : ℕ} (hM : 0 < M) : epsilon_M M ∈ F.algebraic_closure_Q_galois_stabilizer_arithmetic := by
  show epsilon_M M ∈ algebraicClosure ℚ ℂ
  rw [mem_algebraicClosure_iff']
  have hn : 0 < 2 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : epsilon_M M ^ (2 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold epsilon_M ex
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; field_simp⟩
  rw [h1]
  exact isIntegral_one

private lemma algebraic_closure_of_rationals_is_countable_matrix_quadratic_form_bounds : Countable F.algebraic_closure_Q_galois_stabilizer_arithmetic := by
  have : (F.algebraic_closure_Q_galois_stabilizer_arithmetic : Set ℂ) = {x : ℂ | IsAlgebraic ℚ x} := by
    ext x
    exact mem_algebraicClosure_iff
  exact Set.Countable.to_subtype (this ▸ Algebraic.countable ℚ ℂ)

private lemma algebraic_implies_in_field {x : ℂ} (hx : IsAlgebraic F.algebraic_closure_Q_galois_stabilizer_arithmetic x) : x ∈ F.algebraic_closure_Q_galois_stabilizer_arithmetic := by
  have hx' : x ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 hx
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hx'
  obtain ⟨y, rfl⟩ := hx'
  exact y.2

end matrix_quadratic_form_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_implication_4 : matrix_quadratic_form_bounds.special_elements_countable_zero_rank → matrix_quadratic_form_bounds.cocycle_and_monotonicity → matrix_quadratic_form_bounds.product_ideal_membership_ideal_membership_bounds → matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 → matrix_quadratic_form_bounds.spec_condition_a := by
  intro h_countable_zero_rank cocycle_monotone h_ideal_membership h_intro_24 g M hM h_cyclotomic_2
  have key : ∀ σ : ℂ ≃+* ℂ, σ (matrix_quadratic_form_bounds.epsilon_M M) = matrix_quadratic_form_bounds.epsilon_M M → ∀ p ∈ matrix_quadratic_form_bounds.symm_implies g, ∃ p' u, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ p p' u ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c, σ (matrix_quadratic_form_bounds.rational_theta_series M p c) = κ * matrix_quadratic_form_bounds.rational_theta_series M p' c := by
    intro σ hσ p hp
    obtain ⟨p', u, main_conjunction_third_group_holds, k, hu, hk⟩ := h_cyclotomic_2 σ p hp
    refine ⟨p', u, main_conjunction_third_group_holds, ?_⟩
    obtain ⟨n, rfl⟩ := matrix_quadratic_form_bounds.ex_rational_congruence hM (hσ.symm.trans hk)
    obtain ⟨κ, hκ, ratio_le_sum_cross⟩ := main_conjunction_third_group_holds.val
    refine ⟨κ, hκ, fun c => ?_⟩
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    let y : matrix_quadratic_form_bounds.fin_g_coproduct g → ℤ := fun i => ((c i : ℕ) : ℤ)
    let m : matrix_quadratic_form_bounds.fin_g_coproduct g → ℤ := Sum.elim (fun j => 2 * (M : ℤ) * n * y (.inl j)) fun _ => 0
    have h1 := ratio_le_sum_cross M (2 * M ^ 2) (by positivity) dvd_rfl y
    have hy : (fun i => ((y i : ℤ) : ℚ) / M) = fun i => ((c i : ℕ) : ℚ) / M := by
      funext i; simp [y]
    have hw : (fun i => ((Matrix.mulVec (u (2 * M ^ 2)) y i : ℤ) : ℚ) / M) =
        fun i => ((c i : ℕ) : ℚ) / M + m i := by
      funext i
      rw [hu]
      rcases i with j | j
      · simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul, m, y, Function.comp_apply]
        push_cast
        field_simp
      · simp [m, y, Matrix.fromBlocks_mulVec]
    have h2 := (cocycle_monotone g).1 p' (fun i => ((c i : ℕ) : ℚ) / M) m
    have h3 : ((∑ j : Fin g, (((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inr j) : ℂ) -
        ((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inl j) : ℂ) +
        (m (.inl j) : ℂ) * (m (.inr j) : ℂ))) / 2) =
        ((-∑ j : Fin g, n * y (.inr j) * y (.inl j) : ℤ) : ℂ) := by
      have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      simp only [m, y, Sum.elim_inl, Sum.elim_inr]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
      ring
    rw [h3, matrix_quadratic_form_bounds.ex_of_integer_is_one, one_mul] at h2
    rw [hy, hw] at h1
    unfold matrix_quadratic_form_bounds.rational_theta_series
    rw [h1, h2]
  refine ⟨fun σ hσ p hp => ?_, fun p hp c₀ c => ?_⟩
  · obtain ⟨p', u, main_conjunction_third_group_holds, κ, hκ, ratio_le_sum_cross⟩ := key σ hσ p hp
    refine ⟨p', u, main_conjunction_third_group_holds, hp, main_conjunction_third_group_holds.tgt, κ⁻¹, inv_ne_zero hκ, ?_⟩
    funext c
    simp [ratio_le_sum_cross c, hκ]
  · have hE := matrix_quadratic_form_bounds.algebraic_closure_of_rationals_is_countable_matrix_quadratic_form_bounds
    refine matrix_quadratic_form_bounds.algebraic_implies_in_field ((h_intro_24 matrix_quadratic_form_bounds.F.algebraic_closure_Q_galois_stabilizer_arithmetic hE).2.1 _ ?_)
    refine ((h_countable_zero_rank g).1.image fun q => matrix_quadratic_form_bounds.boltzmann_factor M c₀ q c).mono ?_
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨p', u, main_conjunction_third_group_holds, κ, hκ, ratio_le_sum_cross⟩ := key σ (hσ _ (matrix_quadratic_form_bounds.in_field hM)) p hp.1
    refine ⟨p', h_ideal_membership g σ p p' u main_conjunction_third_group_holds hp, ?_⟩
    simp only [matrix_quadratic_form_bounds.boltzmann_factor, map_div₀, ratio_le_sum_cross]
    rw [mul_div_mul_left _ _ hκ]
