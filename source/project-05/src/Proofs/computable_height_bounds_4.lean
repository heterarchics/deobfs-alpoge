module
public import Proofs.height_bound_predicates

@[expose] public section

namespace computable_height_bounds_2

open diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial

private theorem discriminant_log_nonneg_valuation_height_bounds_5 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private theorem nonneg_bounded_height_framework {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ normalized_varying_places_height x := by
  unfold normalized_varying_places_height
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

theorem eps_monotone {d : ℕ} {ε ε' A A' : ℝ} (h : extended_graph_type d ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    extended_graph_type d ε' A' := by
  intro F _ _ hd x hx0 hx1
  have h1 := h F hd x hx0 hx1
  have hn := nonneg_bounded_height_framework x
  have hD : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := by
    linarith [discriminant_log_nonneg_valuation_height_bounds_5 F]
  have h2 : (1 + ε) * normalized_varying_places_height x ≤ (1 + ε') * normalized_varying_places_height x :=
    mul_le_mul_of_nonneg_right (by linarith) hn
  have h3 : A * (1 + Real.log |(NumberField.discr F : ℝ)|) ≤
      A' * (1 + Real.log |(NumberField.discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right hA hD
  linarith

theorem exists_bound_function_computable_height_bounds_2 {ε : ℝ} (h : uniform_bounded_height ε) : ∃ a : ℕ → ℕ, ∀ d, extended_graph_type d ε (a d) := by
  choose A hA using h
  exact ⟨fun d => ⌈A d⌉₊, fun d => eps_monotone (hA d) le_rfl (Nat.le_ceil _)⟩

theorem exists_two_var_bound (h : bounded_height_for_all_epsilon) : ∃ A : ℕ → ℕ → ℕ, diophantine_approximation_bound_computable_height_bounds_2 A := by
  have hU : ∀ n : ℕ, uniform_bounded_height (1 / ((n : ℝ) + 1)) := fun n => h _ (by positivity)
  choose A hA using fun d n => hU n d
  exact ⟨fun d n => ⌈A d n⌉₊, fun d n => eps_monotone (hA d n) le_rfl (Nat.le_ceil _)⟩

theorem implies_property_computable_height_bounds_2 {s : ℕ → ℕ → ℕ} (h : uniform_polynomial_power_bound_function s) :
    power_value_exponent_bound := by
  intro f hf
  refine ⟨s f.natDegree (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs),
    fun x y m hy hfx => h _ _ f le_rfl (fun i => ?_) hf x y m hy hfx⟩
  rw [Int.abs_eq_natAbs]
  by_cases hi : i ≤ f.natDegree
  · have := Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact_mod_cast this
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp only [Int.natAbs_zero, Nat.cast_zero]
    positivity

theorem exists_computable_bound_computable_height_bounds_2 (h : exists_computable_approximant_two_arg) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ diophantine_approximation_bound_computable_height_bounds_2 A := by
  obtain ⟨A, hA, h_extra_32⟩ := h
  exact ⟨A, hA, fun d n => by simpa using h_extra_32 d n⟩

end computable_height_bounds_2
