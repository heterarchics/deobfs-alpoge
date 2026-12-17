module
public import Proofs.power_basis_height_bound

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

open NumberField Module
open scoped nonZeroDivisors

namespace norm_structure_quotient_norm_decomposition

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]
  (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K)

private lemma norm_zero_at_zero : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma norm_neg_eq_pos (s : E) : N.toFun w (-s) = N.toFun w s := by
  have h := N.smul w (-1) s
  rwa [neg_one_smul, ← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one, one_mul] at h

private lemma norm_nonneg_norm_axioms_number_field_3 (s : E) : 0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, norm_zero_at_zero, norm_neg_eq_pos] at h
  linarith

private lemma norm_pos_of_ne_zero_norm_axioms_number_field {s : E} (hs : s ≠ 0) : 0 < N.toFun w s := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K E, φ s ≠ 0 := by
    by_contra! h
    exact hs ((Module.forall_dual_apply_eq_zero_iff K s).1 h)
  obtain ⟨C, hC⟩ := N.bounded φ w
  refine (N.norm_nonneg_norm_axioms_number_field_3 w s).lt_of_ne fun h => ?_
  have hle := hC s
  rw [← h, mul_zero] at hle
  exact (w.pos_iff.2 hφ).not_ge hle

end norm_structure_quotient_norm_decomposition

theorem norm_bound_from_fractional_ideal_quotient_norm_decomposition_3 : norm_bound_from_fractional_ideal_quotient_norm_decomposition_2 := by
  intro hR K _ _ E _ _ _ _ N M f lam I I₁ hf is_homogeneous_3 hI hI₁ hle exists_orthogonal_nilpotent_element
  set D : ℝ := ((discr K).natAbs : ℝ) with hD
  have h_one_le_abs_discr : |(discr K : ℝ)| = D := by rw [hD, Nat.cast_natAbs, Int.cast_abs]
  have hpos : ∀ w, 0 < N.toFun w f := fun w => N.norm_pos_of_ne_zero_norm_axioms_number_field w hf
  have hx : ∀ w, 1 ≤ lam / N.toFun w f := fun w => (one_le_div (hpos w)).2 (hle w)
  have h_i1_nonneg : (I₁ : ℚ) ≠ 0 := left_ne_zero_of_mul_eq_one hI₁
  have h_one_le_i : (1 : ℝ) ≤ I₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h_i1_nonneg)
  have hnorm : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = 1 / I₁ := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast hI₁
  have H_product_rule : ∏ w, (lam / N.toFun w f / 2) ^ w.mult =
      (∏ w, (lam / N.toFun w f) ^ w.mult) / 2 ^ finrank ℚ K := by
    simp_rw [div_pow (lam / _), Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]
  have v_le_bound_expr : ∏ w, (lam / N.toFun w f) ^ w.mult ≤ 2 ^ finrank ℚ K * √D / I₁ := by
    by_contra! h
    obtain ⟨a, ha, ha0, hlt⟩ := hR K I (fun w => lam / N.toFun w f / 2)
      (fun w => by have := hx w; positivity) (by
        rw [H_product_rule, hnorm, h_one_le_abs_discr, lt_div_iff₀ (by positivity)]
        exact lt_of_eq_of_lt (by ring) h)
    obtain ⟨w, hw⟩ := exists_orthogonal_nilpotent_element _ ((hI a).1 ha) (smul_ne_zero ha0 hf)
    rw [N.smul] at hw
    have h2 := (lt_div_iff₀ (hpos w)).1 ((lt_div_iff₀ two_pos).1 (hlt w))
    linarith
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Int.natAbs_pos.2 (discr_ne_zero K))
  have half_pow_sq : 2 ^ finrank ℚ K * √D ≤ 2 ^ finrank ℚ K * D :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.2 (Or.inr hD1)) (by positivity)
  have hsq : 2 ^ finrank ℚ K * √D / I₁ ≤ 2 ^ finrank ℚ K * D :=
    (div_le_self (by positivity) h_one_le_i).trans half_pow_sq
  constructor
  · have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ ∏ w, (lam / N.toFun w f) ^ w.mult :=
      Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hx w)
    have := house_one_le_one_house_function_and_theta_polynomials.trans v_le_bound_expr
    rw [le_div_iff₀ (by positivity), one_mul] at this
    exact this.trans half_pow_sq
  · intro w
    have sieve_exists : (lam / N.toFun w f) ^ w.mult ≤ ∏ v, (lam / N.toFun v f) ^ v.mult := by
      simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {w})
        (fun v _ => by have := hx v; positivity) fun v _ _ => one_le_pow₀ (hx v)
    have := ((le_self_pow₀ (hx w) InfinitePlace.mult_ne_zero).trans sieve_exists).trans
      (v_le_bound_expr.trans hsq)
    rwa [div_le_iff₀ (hpos w)] at this

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
