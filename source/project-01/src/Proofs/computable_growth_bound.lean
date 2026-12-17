import Proofs.padic_norm_computable_bound
import Proofs.covering_existence_nf

namespace matrix_quadratic_forms_2

open Module NumberField galois_stabilizer_spec

theorem is_quasi_polarizable_by.bounded_by_exists_sup {β : ℕ → ℕ} (h : is_quasi_polarizable_by β) (r : ℕ) : ∃ H : ℕ → ℕ, Computable H ∧ (∀ n, r ≤ H n) ∧
    ∀ n, bounded_finrank_property_transfer (β n) n fun {_ _ _ g} F => ∃ X : abelian_variety_data g (H n).factorial _ _, F.covering_structure X := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => H n + r, galois_stabilizer_arithmetic.prime_ideal_containment_set.add hH (.const r), fun _ => le_add_self, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨X, hX⟩ := h n K A e g F a b c d
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right (H n) r)
  exact ⟨{ X with
    ne_zero := Nat.factorial_ne_zero _
    exponent := fun l => by rw [hq, mul_nsmul, map_nsmul, X.exponent, nsmul_zero] }, hX⟩

attribute [local irreducible] Computable in
theorem main_result_matrix_quadratic_forms_2 {β : ℕ → ℕ} (hβ : Computable β) (frames : motive_exists_character_and_torsion_finiteness) (linear : motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2)
    (covers : is_quasi_polarizable_by β) (automorphism_invariant_existence : computable_bounded_realization β) (betweenness_triangle_inequality : period_relation_characterization) (exists_prime_set_bounding_discriminant : p_adic_invariance_discriminant_criterion)
    (random_group_action_step : span_membership_from_condition_matrix_quadratic_forms_3) : computable_bound_exists_matrix_quadratic_forms_3 β := by
  obtain ⟨k, hk, base_case_implies_step, covers⟩ := covers.bounded_by_exists_sup 6
  obtain ⟨B, hB, automorphism_invariant_existence⟩ := automorphism_invariant_existence
  have h₁ : Computable fun n => bound_b_k (β n) (k n).factorial := by
    unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms
    fun_prop
  have h₂ : Computable fun n => B n (bound_b_k (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, tower_function_8 (β n) n (k n).factorial
      (B n (bound_b_k (β n) (k n).factorial)) + n * B n (bound_b_k (β n) (k n).factorial) *
        (2 * bound_b_k (β n) (k n).factorial ^ 2) + B n (bound_b_k (β n) (k n).factorial) = D n :=
    ⟨_, galois_stabilizer_arithmetic.prime_ideal_containment_set.add (galois_stabilizer_arithmetic.prime_ideal_containment_set.add (height_bound_computable_matrix_quadratic_forms hβ (by fun_prop) h₂) (galois_stabilizer_arithmetic.prime_ideal_containment_set.mul (galois_stabilizer_arithmetic.prime_ideal_containment_set.mul .id h₂)
      (galois_stabilizer_arithmetic.prime_ideal_containment_set.mul (.const 2) (galois_stabilizer_arithmetic.prime_ideal_containment_set.pow h₁ (.const 2))))) h₂, fun _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, 3 ^ (D n * D n) = H n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (H n * H n) ^ H n * 2 ^ H n * H n ^ H n + H n + ((k n).factorial + D n + D n), by fun_prop,
    fun K _ n A hn hd field_sum_sq_bound ⟨d₂, good⟩ => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) field_sum_sq_bound
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := automorphism_invariant_existence n (bound_b_k (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (bound_b_k (dim A) (k n).factorial) X (by unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (monotone_in_first_arg_matrix_quadratic_forms (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, p, q, r, -⟩ := computable_height_bound_for_number_fields frames linear betweenness_triangle_inequality random_group_action_step cover d₂ hn hK.1
    ((exists_prime_set_bounding_discriminant K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans field_sum_sq_bound))
    ⟨le_rfl, good⟩ c₀ h low (eq n) (eq' n)
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (base_case_implies_step n)), p, q, r⟩

end matrix_quadratic_forms_2
