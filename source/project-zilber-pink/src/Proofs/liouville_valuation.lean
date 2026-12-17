module

public import Proofs.weighted_cut_function

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open summation_exp_bounds

namespace Liouville

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]

abbrev liouville_index_type (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) : Type :=
  Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊

noncomputable def liouville_rational_construction (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ℓ : ∀ i, (∀ p, A i p) → ℚ)
    (a : ℕ) (ρ : ι → ℝ) : (∀ p, Σ i, (Fin a → A i p) × liouville_index_type E len (ρ i)) → ℚ :=
  singletons_iInf (X := fun i p => (Fin a → A i p) × liouville_index_type E len (ρ i)) fun i =>
    proj_second_component (nat_poly_bound_growth_bound_predicates a (ℓ i)) (lift_is_valuation E len (ρ i))

variable {ℓ : ∀ i, (∀ p, A i p) → ℚ} {a : ℕ} {ρ : ι → ℝ}

theorem liouville_map_integral (h : ∀ i, Integral (ℓ i)) : Integral (liouville_rational_construction E len ℓ a ρ) :=
  Integral.singletons_iInf fun i => ((h i).nat_poly_bound_growth_bound_predicates a).proj_second_component weighted_cut_integral_averaging

theorem liouville_construction_nonzero [Nonempty Λ] (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    liouville_rational_construction E len ℓ a ρ ≠ 0 :=
  (integer_factorizable.le_of_component_le _ i).lift_zmod_equidistribution_approximation.equiv_nonzero_T (mul_ne_zero_2 (tensor_power_nonzero h a) (weight_function_nonzero_entropy_decomposition_determinant hE))

theorem liouville_construction_exp_bound [Nonempty Λ] (z) :
    |(liouville_rational_construction E len ℓ a ρ z : ℝ)| ≤ Real.exp ((∑ i, height_one_inv_le_two (ℓ i)) * a) := by
  by_cases hz : liouville_rational_construction E len ℓ a ρ z = 0
  · rw [hz, Rat.cast_zero, abs_zero]; positivity
  obtain ⟨i, x, rfl⟩ := nonzero_sigma_weighted_sum_is_constant hz
  rw [liouville_rational_construction, sigma_weighted_sum_at_constant, proj_second_component, Rat.cast_mul, abs_mul]
  calc _ ≤ height_one_inv_le_two (nat_poly_bound_growth_bound_predicates a (ℓ i)) * 1 :=
        mul_le_mul (abs_le_sum_abs _ _) (weight_function_abs_bound _) (abs_nonneg _) (iterated_sum_nonneg _)
    _ ≤ _ := (mul_one _).trans_le ((iterated_sum_exp_bound a _).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => iterated_sum_nonneg (ℓ j)) (mem_univ i))
        a.cast_nonneg)))

omit [DecidableEq ι] in
theorem liouville_cardinality_log_bound {l₀ Γ : ℝ} (hl₀ : 0 < l₀) (hlen : ∀ e ∈ E, l₀ ≤ len e) (hΓ : 0 ≤ Γ)
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ Γ) (p : Λ) :
    Real.log (Fintype.card (Σ i, (Fin a → A i p) × liouville_index_type E len (ρ i))) ≤
      Fintype.card ι + ((∑ i, (Fintype.card (A i p) : ℝ)) * a + (Real.log #E + Γ / l₀ + 1)) := by
  have hK : 0 ≤ Real.log #E + Γ / l₀ + 1 := by have := div_nonneg hΓ hl₀.le; positivity
  rcases (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (Σ i, (Fin a → A i p) × liouville_index_type E len (ρ i)))).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; positivity
  rw [Real.log_le_iff_le_exp h0, Real.exp_add, Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (Real.exp ((∑ i, (Fintype.card (A i p) : ℝ)) * a +
    (Real.log #E + Γ / l₀ + 1))) fun i _ => ?_).trans ?_
  · have hG : (Fintype.card (liouville_index_type E len (ρ i)) : ℝ) ≤
        Real.exp (Real.log #E + Γ / l₀ + 1) := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (liouville_index_type E len (ρ i)))).eq_or_lt
        with h1 | h1
      · rw [← h1]; positivity
      rw [← Real.log_le_iff_le_exp h1]
      refine (log_card_sigma_bound_entropy_decomposition_determinant (hρ i).1 hl₀ hlen).trans ?_
      gcongr
      exact (hρ i).2
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    rw [Real.exp_add]
    refine mul_le_mul ((pow_le_exp_mul (Nat.cast_nonneg _) a).trans (Real.exp_le_exp.2 ?_)) hG
      (Nat.cast_nonneg _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => (Fintype.card (A j p) : ℝ))
      (fun j _ => Nat.cast_nonneg _) (mem_univ i))
      a.cast_nonneg
  · rw [card_univ, nsmul_eq_mul]
    gcongr
    exact subadditive_exp_bound _

theorem liouville_valuation_bound (F : valuation_class_entropy_decomposition_determinant_3 Λ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hE : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e)
    (hρ : ∀ i, 0 ≤ ρ i ∧ a * F.val (approx_of_leq_R (ℓ i) id) + ρ i ≤ Γ) :
    F.val (approx_of_leq_R (liouville_rational_construction E len ℓ a ρ) id) ≤
      Γ + (L + F.g (id : Λ → Λ) * Real.log #E + F.g (id : Λ → Λ) * Real.log (Fintype.card ι)) := by
  have hg := mul_nonneg (F.g_is_nonneg (id : Λ → Λ)) (Real.log_natCast_nonneg #E)
  refine (F.unit_submodule_bound _ id (s := Γ + L + F.g id * Real.log #E) (by linarith)
    fun i => (F.matrix_mul_span_mem _ _ id).trans ?_).trans_eq (by ring)
  rw [F.pow]
  linarith [F.val_upper_bound_log (hρ i).1 hL hE, (hρ i).2]

theorem liouville_valuation_lower_bound (f : valuation_class_entropy_decomposition_determinant_3 Λ) (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    a * f.val (approx_of_leq_R (ℓ i) id) + f.val (approx_of_leq_R (lift_is_valuation E len (ρ i)) id) ≤
      f.val (approx_of_leq_R (liouville_rational_construction E len ℓ a ρ) id) := by
  rw [← f.pow, ← f.mul _ _ id (tensor_power_nonzero h a) (weight_function_nonzero_entropy_decomposition_determinant hE)]
  exact f.individual_le_combined_valuation (fun i => proj_second_component (nat_poly_bound_growth_bound_predicates a (ℓ i)) (lift_is_valuation E len (ρ i))) id i

theorem liouville_main_existence_liouville_approximation_embedding_3 [Nonempty Λ] (F : valuation_class_entropy_decomposition_determinant_3 Λ) (hE : E.Nonempty) (hlen : ∀ e ∈ E, 0 < len e)
    (hF : ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hℓ : ∀ i, Integral (ℓ i)) {i₀ : ι} (h₀ : ℓ i₀ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℕ) (Γ : ℝ), (∀ i, a * F.val (approx_of_leq_R (ℓ i) id) ≤ Γ) →
      ∃ (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, Real.log (Fintype.card (Y p)) ≤ c * (Γ + a + 1) ∧
        (∀ z, |(b z : ℝ)| ≤ Real.exp (c * (Γ + a + 1))) ∧
        F.val (approx_of_leq_R b id) ≤ Γ + c ∧
        ∀ f : valuation_class_entropy_decomposition_determinant_3 Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s * len e) ∧
          ∀ i, ℓ i ≠ 0 → a * f.val (approx_of_leq_R (ℓ i) id) + (Γ - a * F.val (approx_of_leq_R (ℓ i) id)) * s ≤
            f.val (approx_of_leq_R b id) := by
  obtain ⟨e₀, he₀, exists_orthogonal_nilpotent_element⟩ := E.exists_min_image len hE
  have hl₀ := hlen e₀ he₀
  have hL : 0 ≤ ∑ e ∈ E, len e := sum_nonneg fun e he => (hlen e he).le
  have hg := F.g_is_nonneg (id : Λ → Λ)
  have hc₀ : 0 ≤ ∑ e ∈ E, len e + F.g (id : Λ → Λ) * Real.log #E +
      F.g (id : Λ → Λ) * Real.log (Fintype.card ι) := by positivity
  have hc₁ : 0 ≤ ∑ i, height_one_inv_le_two (ℓ i) := sum_nonneg fun i _ => iterated_sum_nonneg (ℓ i)
  have hc₂ : 0 ≤ ∑ p, ∑ i, (Fintype.card (A i p) : ℝ) := by positivity
  have hc₃ : 0 ≤ Fintype.card Λ / len e₀ := div_nonneg (Nat.cast_nonneg _) hl₀.le
  have hc₄ : 0 ≤ Fintype.card Λ * (Fintype.card ι + Real.log #E + 1 : ℝ) := by positivity
  refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hc₀ hc₁) hc₂) hc₃) hc₄,
    fun a Γ h_step_infimum_3 => ?_⟩
  have hΓ : 0 ≤ Γ := (mul_nonneg a.cast_nonneg (F.s_nonneg _)).trans (h_step_infimum_3 i₀)
  have hρ : ∀ i, 0 ≤ Γ - a * F.val (approx_of_leq_R (ℓ i) id) ∧ Γ - a * F.val (approx_of_leq_R (ℓ i) id) ≤ Γ := fun i =>
    ⟨by linarith [h_step_infimum_3 i], by linarith [mul_nonneg a.cast_nonneg (F.s_nonneg (approx_of_leq_R (ℓ i) id))]⟩
  have ha := a.cast_nonneg (α := ℝ)
  refine ⟨_, fun _ => inferInstance, liouville_rational_construction E len ℓ a fun i => Γ - a * F.val (approx_of_leq_R (ℓ i) id),
    liouville_map_integral hℓ, liouville_construction_nonzero hE h₀, ?_, fun z => (liouville_construction_exp_bound z).trans ?_, ?_,
    fun f => ?_⟩
  · refine (sum_le_sum fun p _ => liouville_cardinality_log_bound hl₀ (fun e he => exists_orthogonal_nilpotent_element e he) hΓ hρ p).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    rw [mul_add, mul_add, ← mul_div_assoc, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    nlinarith
  · exact Real.exp_le_exp.2 (by nlinarith)
  · refine (liouville_valuation_bound F hL hΓ (fun e he =>
      ⟨hlen e he, single_le_sum (fun e he => (hlen e he).le) he, hF e he⟩)
      fun i => ⟨(hρ i).1, by linarith⟩).trans ?_
    linarith
  · obtain ⟨s, hs, hd, boolean_component_weight⟩ := f.unique_index hlen
    exact ⟨s, hs, hd, fun i hi => by
      linarith [boolean_component_weight _ (hρ i).1,
        liouville_valuation_lower_bound (len := len) (a := a) (ρ := fun i => Γ - a * F.val (approx_of_leq_R (ℓ i) id)) f hE hi]⟩

end Liouville

end entropy_decomposition_determinant
