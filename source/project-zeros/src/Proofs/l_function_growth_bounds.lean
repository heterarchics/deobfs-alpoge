import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.ep_zeta_functional_eq
import Proofs.hecke_l_decomposition
import Proofs.gamma_function_critical_bounds
import Proofs.analytic_continuation

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma exp_mul_monotone_bound {C M y : ℝ} (h_span_insert : C ≤ M) (hM : 0 ≤ M) (hy : 0 ≤ y) :
    C * Real.exp (C * y) ≤ M * Real.exp (M * y) :=
  (mul_le_mul_of_nonneg_right h_span_insert (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_span_insert hy)) hM)

private lemma norm_le_one_plus_power_three_half (s : ℂ) : ‖s‖ ≤ 1 + ‖s‖ ^ (3 / 2 : ℝ) := by
  rcases le_total ‖s‖ 1 with h | h
  · have : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    linarith
  · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    rw [Real.rpow_one] at this
    linarith

private lemma beta_power_times_error_growth_bound (a : ℂ) {β : ℝ} (hβ : 0 < β) (E : ℂ → ℂ) (C : ℝ)
    (hC : ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :
    ∃ C' : ℝ, ∀ s : ℂ, ‖a * (β : ℂ) ^ s * E s‖ ≤ C' * Real.exp (C' * ‖s‖ ^ (3 / 2 : ℝ)) := by
  set L := |Real.log β|
  set D := |C|
  refine ⟨‖a‖ * D * Real.exp L + L + D, fun s => ?_⟩
  set y := ‖s‖ ^ (3 / 2 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg (norm_nonneg _) _
  have hL : 0 ≤ L := abs_nonneg _
  have hD : 0 ≤ D := abs_nonneg _
  have h1 : ‖(β : ℂ) ^ s‖ ≤ Real.exp L * Real.exp (L * y) := by
    refine (norm_beta_pow_s_bound hβ s).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := norm_le_one_plus_power_three_half s
    nlinarith
  have h2 : ‖E s‖ ≤ D * Real.exp (D * y) :=
    (hC s).trans (exp_mul_monotone_bound (le_abs_self C) hD hy)
  have h3 : ‖a * (β : ℂ) ^ s * E s‖ ≤ (‖a‖ * D * Real.exp L) * Real.exp ((L + D) * y) := by
    rw [norm_mul, norm_mul]
    calc ‖a‖ * ‖(β : ℂ) ^ s‖ * ‖E s‖
        ≤ ‖a‖ * (Real.exp L * Real.exp (L * y)) * (D * Real.exp (D * y)) := by gcongr
      _ = (‖a‖ * D * Real.exp L) * Real.exp ((L + D) * y) := by
        rw [add_mul, Real.exp_add]; ring
  refine h3.trans ?_
  have hP : 0 ≤ ‖a‖ * D * Real.exp L := by positivity
  calc (‖a‖ * D * Real.exp L) * Real.exp ((L + D) * y)
      ≤ (‖a‖ * D * Real.exp L + L + D) * Real.exp ((L + D) * y) := by
        gcongr; linarith
    _ ≤ (‖a‖ * D * Real.exp L + L + D) * Real.exp ((‖a‖ * D * Real.exp L + L + D) * y) := by
        gcongr; linarith

private lemma finite_sum_growth_bound {ι : Type*} (t : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i, ∃ C : ℝ, ∀ s : ℂ, ‖f i s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :
    ∃ C : ℝ, ∀ s : ℂ, ‖∑ i ∈ t, f i s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun s => by simp⟩
  | insert j t hj ih =>
    obtain ⟨C1, h1⟩ := h j
    obtain ⟨galois_ring_of_integers, h2⟩ := ih
    refine ⟨2 * (|C1| + |galois_ring_of_integers|), fun s => ?_⟩
    have hy : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    rw [Finset.sum_insert hj]
    have e1 := (h1 s).trans (exp_mul_monotone_bound (C := C1) (M := |C1| + |galois_ring_of_integers|)
      (by linarith [le_abs_self C1, abs_nonneg galois_ring_of_integers]) (by positivity) hy)
    have e2 := (h2 s).trans (exp_mul_monotone_bound (C := galois_ring_of_integers) (M := |C1| + |galois_ring_of_integers|)
      (by linarith [le_abs_self galois_ring_of_integers, abs_nonneg C1]) (by positivity) hy)
    refine (norm_add_le _ _).trans ?_
    have hM : 0 ≤ |C1| + |galois_ring_of_integers| := by positivity
    calc _ ≤ (|C1| + |galois_ring_of_integers|) * Real.exp ((|C1| + |galois_ring_of_integers|) * ‖s‖ ^ (3 / 2 : ℝ)) +
          (|C1| + |galois_ring_of_integers|) * Real.exp ((|C1| + |galois_ring_of_integers|) * ‖s‖ ^ (3 / 2 : ℝ)) := add_le_add e1 e2
      _ = (2 * (|C1| + |galois_ring_of_integers|)) * Real.exp ((|C1| + |galois_ring_of_integers|) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
      _ ≤ (2 * (|C1| + |galois_ring_of_integers|)) * Real.exp ((2 * (|C1| + |galois_ring_of_integers|)) * ‖s‖ ^ (3 / 2 : ℝ)) := by
        gcongr; linarith

private lemma functional_equation_bound_on_critical_line (a k : ℂ) {β : ℝ} (hβ : 0 < β) (E Ê G Z : ℂ → ℂ) (D : ℝ) (n : ℕ)
    (hfe : ∀ s : ℂ, E s = k * Ê (1 - s))
    (h_box_reduction : ∀ s : ℂ, 1 < s.re → Ê s = s * (s - 1) * G s * Z s)
    (hD : ∀ s : ℂ, s.re = 3 / 2 → ‖Z s‖ ≤ D)
    (hG : ∀ s : ℂ, s.re = -1 / 2 → ‖G (1 - s)‖ ≤ (1 + ‖s‖) ^ n * ‖G s‖)
    (s : ℂ) (hs : s.re = -1 / 2) :
    ‖a * (β : ℂ) ^ s * E s‖ ≤
      (‖a‖ * β ^ (-1 / 2 : ℝ) * ‖k‖ * |D|) * (1 + ‖s‖) ^ (n + 2) * ‖G s‖ := by
  have h1 : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  rw [hfe s, h_box_reduction (1 - s) (by rw [h1]; norm_num)]
  have hb : ‖(β : ℂ) ^ s‖ = β ^ (-1 / 2 : ℝ) := by
    rw [norm_cpow_eq_rpow_re_of_pos hβ, hs]
  have e1 : ‖(1 : ℂ) - s‖ ≤ 1 + ‖s‖ := (norm_sub_le _ _).trans (by simp)
  have e2 : ‖(1 : ℂ) - s - 1‖ ≤ 1 + ‖s‖ := by
    rw [show (1 : ℂ) - s - 1 = -s by ring, norm_neg]; linarith
  have eval_rename_sum_inr_eq_aeval_map := hG s hs
  have bounded_rational_projection_from_linear_map : ‖Z (1 - s)‖ ≤ |D| := (hD _ h1).trans (le_abs_self D)
  simp only [norm_mul, hb]
  calc ‖a‖ * β ^ (-1 / 2 : ℝ) * (‖k‖ * (‖(1 : ℂ) - s‖ * ‖(1 : ℂ) - s - 1‖ * ‖G (1 - s)‖ * ‖Z (1 - s)‖))
      ≤ ‖a‖ * β ^ (-1 / 2 : ℝ) * (‖k‖ * ((1 + ‖s‖) * (1 + ‖s‖) * ((1 + ‖s‖) ^ n * ‖G s‖) * |D|)) := by
        gcongr
    _ = (‖a‖ * β ^ (-1 / 2 : ℝ) * ‖k‖ * |D|) * (1 + ‖s‖) ^ (n + 2) * ‖G s‖ := by ring

private lemma functional_equation_existential_bound (a : ℂ) {β : ℝ} (hβ : 0 < β) (E Ê G Z : ℂ → ℂ) (D : ℝ) (n : ℕ)
    (hfe : ∃ k : ℂ, ∀ s : ℂ, E s = k * Ê (1 - s))
    (h_box_reduction : ∀ s : ℂ, 1 < s.re → Ê s = s * (s - 1) * G s * Z s)
    (hD : ∀ s : ℂ, s.re = 3 / 2 → ‖Z s‖ ≤ D)
    (hG : ∀ s : ℂ, s.re = -1 / 2 → ‖G (1 - s)‖ ≤ (1 + ‖s‖) ^ n * ‖G s‖) :
    ∃ C : ℝ, ∀ s : ℂ, s.re = -1 / 2 →
      ‖a * (β : ℂ) ^ s * E s‖ ≤ C * (1 + ‖s‖) ^ (n + 2) * ‖G s‖ := by
  obtain ⟨k, hk⟩ := hfe
  exact ⟨_, functional_equation_bound_on_critical_line a k hβ E Ê G Z D n hk h_box_reduction hD hG⟩

private lemma beta_power_times_differentiable_differentiable (a : ℂ) {β : ℝ} (hβ : 0 < β) {E : ℂ → ℂ}
    (hE : Differentiable ℂ E) : Differentiable ℂ (fun s : ℂ => a * (β : ℂ) ^ s * E s) :=
  ((differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 hβ.ne'))).const_mul a).mul hE

theorem completed_L_function_properties (c : HeckeCharacter K) : ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.GammaFactors s * c.LSeries_2 s) ∧
    (¬ c.is_trivial → ξ 1 = 0 ∧ ξ 0 = 0) ∧
    (c.real_infinite_places.Nonempty → ξ 0 = 0) ∧
    (∃ C : ℝ, ∀ s : ℂ, ‖ξ s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
    (∃ C : ℝ, ∃ N : ℕ, ∀ s : ℂ, s.re = -1 / 2 → ‖ξ s‖ ≤ C * (1 + ‖s‖) ^ N * ‖c.GammaFactors s‖) := by
  classical
  obtain ⟨n, Λ, M, w, a, β, B, h_condition_3, hL, h0, h1⟩ := hecke_decomposition c
  obtain ⟨ρ, ρ', hP⟩ := ep_zeta_functional_equation K
  have hP' := fun i => hP (Λ i) (M i) c.real_infinite_places (w i) B (h_condition_3 i).1 (h_condition_3 i).2.1 (h_condition_3 i).2.2.1
    (h_condition_3 i).2.2.2.1 (h_condition_3 i).2.2.2.2.1 (h_condition_3 i).2.2.2.2.2.1
  choose E Ê hE h_box_reduction h_eq_to_matrix h_witness_64 h_prod_bound using hP'
  choose u eta_in_interval hu1 hfe using fun i => (h_prod_bound i).1
  have h_e_eq_zero := fun i => (h_prod_bound i).2.1
  have component_2 := fun i => (h_prod_bound i).2.2.1
  choose extend_graph_with_multiplicities hCE using fun i => (h_prod_bound i).2.2.2.1
  choose complex_valued_graded hCD using fun i => (h_prod_bound i).2.2.2.2
  have hβ : ∀ i, 0 < β i := fun i => (h_condition_3 i).2.2.2.2.2.2
  have hg : ∀ s, c.GammaFactors s = partial_gamma_factor c.real_infinite_places s := fun s => rfl
  refine ⟨fun s => ∑ i, a i * (β i : ℂ) ^ s * E i s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Differentiable.fun_sum (fun i _ => beta_power_times_differentiable_differentiable (a i) (hβ i) (hE i))
  · intro s hs
    simp only [hL s hs, hg, Finset.mul_sum, h_eq_to_matrix _ s hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro hc
    by_cases hA : c.real_infinite_places = ∅
    · refine ⟨?_, ?_⟩
      · have key : ∀ i, a i * (β i : ℂ) ^ (1 : ℂ) * E i 1 =
            (ρ' / ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (a i * (β i : ℂ) *
              poisson_sum_transform (Λ i : Submodule (𝓞 K) K).toAddSubgroup
                (M i : Submodule (𝓞 K) K).toAddSubgroup (w i) 0 /
              ((FractionalIdeal.absNorm (Λ i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ)) := by
          intro i
          rw [hfe i 1, sub_self, component_2 i, ite_eq_left hA, hu1 i hA, cpow_one]
          ring
        show ∑ i, a i * (β i : ℂ) ^ (1 : ℂ) * E i 1 = 0
        rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, h1 hA hc, mul_zero]
      · have key : ∀ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = ρ * (a i * w i 0) := by
          intro i
          rw [h_e_eq_zero i, ite_eq_left hA, cpow_zero]
          ring
        show ∑ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = 0
        rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, h0 hA hc, mul_zero]
    · refine ⟨?_, ?_⟩
      · show ∑ i, a i * (β i : ℂ) ^ (1 : ℂ) * E i 1 = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hfe i 1, sub_self, component_2 i, ite_eq_right hA]
        ring
      · show ∑ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [h_e_eq_zero i, ite_eq_right hA]
        ring
  · intro kernel_nonzero_2
    have hA : c.real_infinite_places ≠ ∅ := kernel_nonzero_2.ne_empty
    show ∑ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h_e_eq_zero i, ite_eq_right hA]
    ring
  · exact finite_sum_growth_bound _ _ fun i => beta_power_times_error_growth_bound (a i) (hβ i) (E i) (extend_graph_with_multiplicities i) (hCE i)
  · choose sub_approximation_closure h_span_ideal using fun i => functional_equation_existential_bound (a i) (hβ i) (E i) (Ê i) (partial_gamma_factor c.real_infinite_places) _ (complex_valued_graded i)
      (Module.finrank ℚ K) ⟨_, hfe i⟩ (h_witness_64 i) (hCD i) (fun s hs => completed_gamma_bound_on_critical_line _ hs)
    refine ⟨∑ i, sub_approximation_closure i, Module.finrank ℚ K + 2, fun s hs => ?_⟩
    rw [hg, Finset.sum_mul, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h_span_ideal i s hs)

end mellin_transform_zeta

end invariant_function_structure
