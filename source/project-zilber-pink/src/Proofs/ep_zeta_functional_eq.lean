import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.weak_fe_pair_existence
import Proofs.mellin_zeta_evaluation
import Proofs.zeta_fundamental_cone
import Proofs.mellin_transform_fe
import Proofs.fractional_ideal_unit_quotient
import Proofs.fundamental_domain_mellin

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma ep_zeta_weighted_bound (S : FractionalIdeal (𝓞 K)⁰ K) (W : K → ℂ) (B : ℝ)
    (hW : ∀ b, ‖W b‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : s.re = 3 / 2)
    (hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K} ↦ (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)))) :
    ‖zeta_integral_sum (S : Set K) (fun b ↦ W b * real_place_product A b) s‖ ≤
      B * ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have existence_special_eigenvector : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K},
      ‖W a * real_place_product A a * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)‖ ≤
        B * (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro a
    have hpos : 0 < (|Algebra.norm ℚ (a : K)| : ℝ) := by
      have h1 := mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2
      rw [mixedEmbedding.norm_eq_norm] at h1
      exact_mod_cast h1
    have bounded_dep_constant : ‖real_place_product A (a : K)‖ = 1 := by
      unfold real_place_product
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro v _
      unfold sign_as_complex
      split_ifs <;> simp
    rw [norm_mul, norm_mul, bounded_dep_constant, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [neg_re, hs]
    exact mul_le_mul_of_nonneg_right (hW a) (by positivity)
  have summable_bound := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) existence_special_eigenvector (hsum.mul_left B)
  unfold zeta_integral_sum
  calc _ ≤ _ := norm_tsum_le_tsum_norm summable_bound
    _ ≤ _ := summable_bound.tsum_le_tsum existence_special_eigenvector (hsum.mul_left B)
    _ = _ := tsum_mul_left

open scoped Classical in
theorem ep_zeta_functional_equation (K : Type*) [Field K] [NumberField K] : ∃ ρ ρ' : ℂ,
    ∀ (Λ M : FractionalIdeal (𝓞 K)⁰ K) (A : Finset {v : InfinitePlace K // v.IsReal})
      (w : K → ℂ) (B : ℝ), Λ ≠ 0 → M ≠ 0 → M ≤ Λ →
      (∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) → (∀ a, ‖w a‖ ≤ B) →
      (∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = w a) →
      ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
        (∀ s : ℂ, 1 < s.re →
          E s = s * (s - 1) * partial_gamma_factor A s * zeta_integral_sum (Λ : Set K) (fun a ↦ w a * real_place_product A a) s) ∧
        (∀ s : ℂ, 1 < s.re →
          Ê s = s * (s - 1) * partial_gamma_factor A s * zeta_integral_sum (dual_set_trace_integer (M : Set K))
            (fun b ↦ poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * real_place_product A b) s) ∧
        (∃ u : ℂ, u ^ 4 = 1 ∧ (A = ∅ → u = 1) ∧ ∀ s : ℂ,
          E s = u / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê (1 - s)) ∧
        E 0 = (if A = ∅ then ρ * w 0 else 0) ∧
        Ê 0 = (if A = ∅ then ρ' * poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w 0 else 0) ∧
        (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → ‖zeta_integral_sum (dual_set_trace_integer (M : Set K))
            (fun b ↦ poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * real_place_product A b) s‖ ≤ C) := by
  classical
  set ρ : ℂ := (((2 : ℝ) ^ (NumberField.Units.rank K + 1) *
    (MeasureTheory.volume (fundamental_domain_log_space K)).toReal : ℝ) : ℂ) with hρ
  refine ⟨ρ, ρ, ?_⟩
  intro Λ M A w B hΛ hM m_le_lambda hper hw hunit
  obtain ⟨M', h_m_prime_ne_zero, hM'⟩ := fractional_ideal_nonzero_scaling_exists M hM
  set ŵ := poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup
    (M : Submodule (𝓞 K) K).toAddSubgroup w with h_submodule
  have h_norm_bound_26 : ∀ b, ‖ŵ b‖ ≤ B := lattice_sum_bounded_by_B Λ M w B hw
  have unit_mul_w_invariant : ∀ (ε : (𝓞 K)ˣ), ∀ b ∈ M', ŵ ((ε : K) * b) * real_place_product A ((ε : 𝓞 K) : K) = ŵ b := by
    intro ε b hb
    have hb' : b ∈ dual_set_trace_integer (M : Set K) := by rw [← hM']; exact hb
    exact lattice_sum_unit_scaling_identity Λ M hM m_le_lambda A w hper hunit ε b hb'
  obtain ⟨P, hPf, h_deg_le, h_degree_bound_14, hPε, h_bound_113, h_last_component_3⟩ :=
    weak_fe_pair_existence Λ M hΛ hM m_le_lambda A w B hper hw hunit
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hn' : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have bilinear_form_action_on_basis : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t) := by
    rw [hPf, h_bound_113]; exact epstein_zeta_exponential_decay Λ hΛ w B hw A
  have eigenvalue_equation_for_P_e : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t) := by
    rw [h_deg_le, h_last_component_3, ← hM']; exact epstein_zeta_exponential_decay M' h_m_prime_ne_zero ŵ B h_norm_bound_26 A
  have hk : P.k = (Module.finrank ℚ K : ℕ) / 2 + (A.card : ℕ) := by
    rw [h_degree_bound_14]; simp [half_rank_plus_card]
  have h0 : A.card ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0 := by
    intro hA
    have hA' : A ≠ ∅ := fun h ↦ hA (by simp [h])
    rw [h_bound_113, h_last_component_3]; simp [trivial_case_value, hA']
  obtain ⟨E, Ê, hE, h_box_reduction, h_trans_2, obtain_remaining, hFE, h_e_eq_zero, component_3, C, hC⟩ :=
    completed_l_function_props.completed_L_function_properties P (Module.finrank ℚ K) hn A.card hk h0 bilinear_form_action_on_basis eigenvalue_equation_for_P_e
  set C1 : ℂ := ((Module.finrank ℚ K * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) with h_c1_def
  have spectrum_map_comp_3 : C1 ≠ 0 := by
    rw [h_c1_def]; exact_mod_cast (by positivity : (0 : ℝ) < Module.finrank ℚ K * 2 ^ NumberField.Units.rank K).ne'
  refine ⟨fun s ↦ C1 * E s, fun s ↦ C1 * Ê s, hE.const_mul _, h_box_reduction.const_mul _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨-, hm⟩ := mellin_transform_fractional_ideal Λ hΛ w B hw A (fun ε a _ ↦ hunit ε a) s hs
    simp only
    rw [h_trans_2 s hs, hPf, h_bound_113]
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = shifted_exponent_real_places K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · intro s hs
    obtain ⟨-, hm⟩ := mellin_transform_fractional_ideal M' h_m_prime_ne_zero ŵ B h_norm_bound_26 A unit_mul_w_invariant s hs
    simp only
    rw [obtain_remaining s hs, h_deg_le, h_last_component_3, ← hM']
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = shifted_exponent_real_places K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · refine ⟨(-I) ^ A.card, ?_, ?_, ?_⟩
    · have h_mul_le_4 : (-I : ℂ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp
      rw [← pow_mul, mul_comm, pow_mul, h_mul_le_4, one_pow]
    · intro hA; simp [hA]
    · intro s
      simp only
      rw [hFE s, hPε]
      ring
  · simp only
    rw [h_e_eq_zero, h_bound_113]
    by_cases hA : A = ∅
    · simp only [trivial_case_value, hA, ite_true, hρ, h_c1_def]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [h_submodule]
      ring
    · simp [trivial_case_value, hA]
  · simp only
    rw [component_3, h_last_component_3]
    by_cases hA : A = ∅
    · simp only [trivial_case_value, hA, ite_true, hρ, h_c1_def]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [h_submodule]
      ring
    · simp [trivial_case_value, hA]
  · refine ⟨(‖C1‖ + 1) * (|C| + 1), fun s ↦ ?_⟩
    have h1 := hC s
    have hx : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := by positivity
    have h_extend_scalars : C ≤ (‖C1‖ + 1) * (|C| + 1) := by
      nlinarith [le_abs_self C, norm_nonneg C1, abs_nonneg C]
    have exp_nilpotent_intertiner : Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) ≤
        Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_extend_scalars hx)
    have h_sym : ‖E s‖ ≤ |C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    calc ‖C1 * E s‖ = ‖C1‖ * ‖E s‖ := norm_mul _ _
      _ ≤ ‖C1‖ * (|C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h_sym (norm_nonneg _)
      _ ≤ (‖C1‖ + 1) * ((|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ))) := by
          gcongr <;> linarith [norm_nonneg C1, abs_nonneg C]
      _ = (‖C1‖ + 1) * (|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
  · have hsum := fundamental_cone_norm_summable M' h_m_prime_ne_zero (3 / 2) (by norm_num)
    refine ⟨B * ∑' a : {x : K // x ∈ (M' : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)), ?_⟩
    intro s hs
    rw [← hM']
    exact ep_zeta_weighted_bound M' ŵ B h_norm_bound_26 A s hs hsum

end mellin_transform_zeta

end invariant_function_structure
