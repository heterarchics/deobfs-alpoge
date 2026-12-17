import Proofs.log_ratio_integrability
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open scoped Classical

namespace log_ratio_integrability
variable {P : Type} [has_nat_size P] {V : P → Type}

theorem pullback_preserves_property_log_ratio_integrability (hm : ratio_suprema_closure) {P' : Type} [has_nat_size P'] {ρ : P' → P} {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h : is_log_ratio_of_suprema V f)
    (hρ : admissible_growth ρ) : is_log_ratio_of_suprema (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨n, g, t, hg, p, e⟩ := decomposition_log_ratio_integrability h
  exact from_log_decomposition (t.comp hρ) (hm.pull hg hρ) (fun π τ => p _ τ) fun π τ => e _ τ

theorem log_preserves_property (hm : ratio_suprema_closure) {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (hf : grid_index_type V f) :
    is_log_ratio_of_suprema V fun π τ => Real.log (f π τ) := by
  refine from_log_decomposition (n := fun _ => 0) (.const 0) (hm.mul (hm.max hf hm.one) (hm.inv (hm.max (hm.inv hf) hm.one)))
    (fun π τ => max_one_expr_pos _) fun π τ => ?_
  rw [log_max_one_eq_log_log_ratio_integrability _ (nonnegative_congruence_implies_nonneg hf π τ)]
  simp

theorem zero_satisfies_bounded (hm : ratio_suprema_closure) : is_log_ratio_of_suprema V fun _ _ => 0 :=
  from_log_decomposition (n := fun _ => 0) (.const 0) hm.one (fun _ _ => one_pos) fun π τ => by simp

theorem sum_of_integrable_functions (hm : ratio_suprema_closure) {f₁ f₂ : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h₁ : is_log_ratio_of_suprema V f₁) (h₂ : is_log_ratio_of_suprema V f₂) :
    is_log_ratio_of_suprema V fun π τ => f₁ π τ + f₂ π τ := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := decomposition_log_ratio_integrability h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := decomposition_log_ratio_integrability h₂
  refine from_log_decomposition (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.mul (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => mul_pos (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _)) fun π τ => ?_
  rw [Real.log_mul (pow_pos (p₁ π τ) _).ne' (pow_pos (p₂ π τ) _).ne', Real.log_pow, Real.log_pow, ← e₁, ← e₂]
  push_cast
  ring

theorem negation_of_integrable_function (hm : ratio_suprema_closure) {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h : is_log_ratio_of_suprema V f) : is_log_ratio_of_suprema V fun π τ => -f π τ := by
  obtain ⟨n, g, t, m, p, e⟩ := decomposition_log_ratio_integrability h
  refine from_log_decomposition t (hm.inv m) (fun π τ => inv_pos.2 (p π τ)) fun π τ => ?_
  rw [Real.log_inv, ← e, mul_neg]

theorem scalar_multiple_integrable (hm : ratio_suprema_closure) {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} {c : P → ℝ} (n : P → ℕ) (h : is_log_ratio_of_suprema V f)
    (hc : admissible_growth c) (hn : admissible_growth n) (hi : ∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) :
    is_log_ratio_of_suprema V fun π τ => c π * f π τ := by
  obtain ⟨m, g, t, hg, p, e⟩ := decomposition_log_ratio_integrability h
  have A_component : admissible_growth fun π => (n π : ℝ) * c π := hn.nat_coe_real.real_mul hc
  refine from_log_decomposition (n := fun π => n π * (m π + 1) - 1) (hn.mul (t.add (.const 1))).sub_2
    (hm.mul (hm.pow hg A_component.ceil_power_op) (hm.pow (hm.inv hg) A_component.neg_mem_2.ceil_power_op))
    (fun π τ => mul_pos (pow_pos (p π τ) _) (pow_pos (inv_pos.2 (p π τ)) _)) fun π τ => ?_
  obtain ⟨quadratic_form_real_part_nonnegativity, a, ha⟩ := hi π
  have hk : (⌈(n π : ℝ) * c π⌉₊ : ℝ) - (⌈-((n π : ℝ) * c π)⌉₊ : ℝ) = (n π : ℝ) * c π := by
    rw [ha, ← Int.cast_neg, Nat.ceil_intCast, Nat.ceil_intCast]
    exact_mod_cast Int.toNat_sub_toNat_neg a
  have hN : ((n π * (m π + 1) - 1 : ℕ) : ℝ) + 1 = (n π : ℝ) * ((m π : ℝ) + 1) := by
    have : 1 ≤ n π * (m π + 1) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero quadratic_form_real_part_nonnegativity (Nat.succ_ne_zero _))
    rw [← Nat.cast_add_one, Nat.sub_add_cancel this]
    push_cast
    ring
  rw [Real.log_mul (pow_pos (p π τ) _).ne' (pow_pos (inv_pos.2 (p π τ)) _).ne', Real.log_pow, Real.log_pow,
    Real.log_inv, ← e, hN]
  linear_combination (-((m π : ℝ) + 1) * f π τ) * hk

theorem max_of_integrable_functions (hm : ratio_suprema_closure) {f₁ f₂ : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h₁ : is_log_ratio_of_suprema V f₁) (h₂ : is_log_ratio_of_suprema V f₂) :
    is_log_ratio_of_suprema V fun π τ => max (f₁ π τ) (f₂ π τ) := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := decomposition_log_ratio_integrability h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := decomposition_log_ratio_integrability h₂
  refine from_log_decomposition (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.max (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => lt_max_of_lt_left (pow_pos (p₁ π τ) _)) fun π τ => ?_
  rw [log_max_eq_max_log_log_ratio_integrability _ _ (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _), Real.log_pow, Real.log_pow, ← e₁, ← e₂,
    mul_max_of_nonneg _ _ (by positivity)]
  congr 1 <;> push_cast <;> ring

theorem infimum_of_integrable_functions (ha : measurable_function_class) (hm : ratio_suprema_closure) {I : P → Type} {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → I π → ℝ} (hI : uniform_measure_bound I)
    (hf : is_log_ratio_of_suprema (fun p : Σ π, I π => V p.1) fun p τ => f p.1 τ p.2) : is_log_ratio_of_suprema V fun π τ => ⨅ i, f π τ i := by
  obtain ⟨n, g, t, hg, p, e⟩ := decomposition_log_ratio_integrability hf
  obtain ⟨c, matrix_product_identity_implication, hc⟩ := t.exists_bound_on_sigma
  have M_component : admissible_growth fun π => (c π + 1).factorial := (matrix_product_identity_implication.add (.const 1)).nat_factorial
  have hq : admissible_growth fun q : (Σ π, I π) => (c q.1 + 1).factorial / (n q + 1) := (M_component.comp (admissible_growth.approx_pi .id')).property_closed_under_division
  have hG := hm.pow hg hq
  have hH := (hm.many (f := fun π τ i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) hI (by
    intro P' _ ρ t' i
    exact hm.pull hG (ρ := fun π => (⟨ρ π, i π⟩ : Σ π, I π)) (t'.sigma_mk i))).2.1
  have hE : grid_index_type V fun π τ => τ.v ((if IsEmpty (I π) then 1 else 0 : ℕ) : τ.k) :=
    hm.atom (ha.nat ((admissible_growth.const 1).weight_dominate fun π => by split_ifs <;> simp))
  refine from_log_decomposition (n := fun π => (c π + 1).factorial - 1) M_component.sub_2 (hm.max hH hE) (fun π τ => ?_) fun π τ => ?_
  · by_cases h0 : IsEmpty (I π)
    · refine lt_max_of_lt_right ?_
      rw [if_pos h0]
      simp
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      obtain ⟨i₀, e₀⟩ := exists_eq_ciInf_of_finite
        (f := fun i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)))
      exact lt_max_of_lt_left (e₀ ▸ pow_pos (p ⟨π, i₀⟩ τ) _)
  · have hM : (((c π + 1).factorial - 1 : ℕ) : ℝ) + 1 = ((c π + 1).factorial : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.factorial_pos _)]
    rw [hM]
    by_cases h0 : IsEmpty (I π)
    · rw [Real.iInf_of_isEmpty, Real.iInf_of_isEmpty, if_pos h0, mul_zero, Nat.cast_one, τ.v.map_one,
        max_eq_right zero_le_one, Real.log_one]
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      have point_map_eval : ∀ i, 0 < g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)) := fun i => pow_pos (p ⟨π, i⟩ τ) _
      have key : ∀ i, ((c π + 1).factorial : ℝ) * f π τ i =
          Real.log (g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) := fun i => by
        have block_index_injection : ((n ⟨π, i⟩ : ℝ) + 1) * f π τ i = Real.log (g ⟨π, i⟩ τ) := e ⟨π, i⟩ τ
        have hd : n ⟨π, i⟩ + 1 ∣ (c π + 1).factorial :=
          Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ (hc π i))
        rw [Real.log_pow, ← block_index_injection, ← mul_assoc]
        congr 1
        rw [← Nat.cast_add_one, ← Nat.cast_mul, Nat.div_mul_cancel hd]
      rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg _), iInf_congr key, log_iInf_eq_iInf_log_log_ratio_integrability _ point_map_eval, if_neg h0, Nat.cast_zero,
        τ.v.map_zero, max_eq_left (Real.iInf_nonneg fun i => (point_map_eval i).le)]

end log_ratio_integrability

open log_ratio_integrability in
theorem valuation_properties_imply_log_valuations : statement_e_implies_f_implies_g_valuation_norm_height_bounds := by
  intro ha hm
  refine
    { pull := fun h t => pullback_preserves_property_log_ratio_integrability hm h t
      log := fun hf => log_preserves_property hm hf
      zero := zero_satisfies_bounded hm
      add := fun h₁ h₂ => sum_of_integrable_functions hm h₁ h₂
      sub := fun h₁ h₂ => congruence_log_ratio_integrability (sum_of_integrable_functions hm h₁ (negation_of_integrable_function hm h₂)) fun _ _ => sub_eq_add_neg _ _
      neg := fun h => negation_of_integrable_function hm h
      smul := fun n h hc hn hi => scalar_multiple_integrable hm n h hc hn hi
      max := fun h₁ h₂ => max_of_integrable_functions hm h₁ h₂
      min := fun h₁ h₂ => congruence_log_ratio_integrability (negation_of_integrable_function hm (max_of_integrable_functions hm (negation_of_integrable_function hm h₁) (negation_of_integrable_function hm h₂))) fun _ _ => by
        rw [max_neg_neg, neg_neg]
      inf := ?_ }
  intro P _ V I f hI hf
  exact infimum_of_integrable_functions ha hm hI (hf (Σ π, I π) Sigma.fst (admissible_growth.approx_pi .id') Sigma.snd)

end bounded_height_framework.algebraic_independence_bounding
