import Proofs.witt_frobenius_weighted

open MvPolynomial
noncomputable section
namespace bounded_height_framework.witt_vector_weighted_frobenius
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem membership_monotone_in_parameter {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} {v : Fin 3} {e : ℕ} {g g' : ℝ}
    (hP : P ∈ derivative_constraint_submodule p K m v e g) (hg : g' ≤ g) : P ∈ derivative_constraint_submodule p K m v e g' := by
  refine mem_derivative_constraint_iff.2 fun I => ?_
  have h1 := mem_derivative_constraint_iff.1 hP I
  rw [support_growth_submodule, mem_restrictSupport_iff] at h1 ⊢
  intro a ha
  have h2 := h1 ha
  simp only [Set.mem_ofPred_eq] at h2 ⊢
  linarith

private theorem membership_at_nonpositive_threshold (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) {v : Fin 3} {e : ℕ} {g : ℝ} (hg : g ≤ 0) :
    P ∈ derivative_constraint_submodule p K m v e g := by
  refine mem_derivative_constraint_iff.2 fun I => ?_
  rw [support_growth_submodule, mem_restrictSupport_iff]
  intro a _
  have h0 : 0 ≤ ((e : ℝ) + m + 1) * dual_vector_sum_formula p 1 I :=
    mul_nonneg (by positivity) (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I)
  have h1 : 0 ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := by positivity
  simp only [Set.mem_ofPred_eq]
  linarith

private theorem one_in_norm_set {ω : Fin 2 → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simpa [dual_vector_sum_formula] using hγ

private theorem binomial_coefficient_bound_witt_vector_weighted_frobenius {l : ℕ} (hl : l < 3) (k : ℕ) : height_bound_monomial_system.existence_property_height_bound_monomial_system 4 l k (witt_vector_dimension l) := by
  intro p _ K _ _ _ r _ _
  refine ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, Nat.zero_le _, ?_⟩
  rw [map_one]
  refine Submodule.subset_span ⟨1, mem_iff_conjunction.2 ⟨fun i => one_in_norm_set (by positivity), fun v e he _ =>
    membership_at_nonpositive_threshold _ ?_⟩, 1, one_in_norm_set (by simp), (mul_one 1).symm⟩
  have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hl
  have coroot_commutes_with_other_e : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 coroot_commutes_with_other_e) (sub_nonneg.2 hl')]

theorem cc_implies_final_weighted_degree_support_3 : cc_implies_final_weighted_degree_support_2 := by
  intro lemma_nat_inequality aux elim l
  by_cases hl : l < 3
  · exact binomial_coefficient_bound_witt_vector_weighted_frobenius hl _
  obtain ⟨h, rfl⟩ : ∃ h, l = h + 3 := ⟨l - 3, by omega⟩
  have hcd : half_power_of_two (h + 3) = 2 ^ h := by simp [half_power_of_two]
  intro p _ K _ _ _ r hr hκ
  unfold witt_vector_dimension at hκ
  rw [hcd] at hκ ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (2 ^ h + 1) ^ 2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h_t_lower_bound : 5 ≤ t := by rw [ht]; nlinarith
  have sieve_card_bound := lemma_nat_inequality h t h_t_lower_bound
  have hT : (0 : ℝ) < 4 * t / Real.log 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  obtain ⟨P, hP0, hPN, hPdeg, cardinality_bound⟩ := aux p K (2 ^ h) _ _ _ _ hT hm1 (by omega) sieve_card_bound
  have hN : 8 * t * (h + 3) + 17 * t = composite_bound_b (h + 3) := by
    rw [composite_bound_b, hcd, ht]; ring
  rw [hN] at hPN
  obtain ⟨f, δ, rational_in_zmultiples_implies_zero, hf, hδ, hI⟩ := elim p K 2 (2 ^ h) (composite_bound_b (h + 3)) P _
    (Nat.succ_le_of_lt (by unfold composite_bound_b; positivity)) hκ hP0 hPN le_rfl
  refine ⟨f, δ, rational_in_zmultiples_implies_zero, hf, hδ, Submodule.span_mono ?_ (filtration_membership_span_decomposition hPN (algebra_map_homogeneous_degree_bound (fun _ => Nat.succ_pos _) hf) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, mem_iff_conjunction.2 ⟨fun j => ?_, fun v e he positive_definite_lattice_reduction_holds => ?_⟩, A, hA, rfl⟩
  · have h1 := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I (hPdeg j)
    have h0 : 0 ≤ dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {j}) I := weighted_sum_nonneg_graded_ideal_witt_constructions (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num) I
    refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h1 a ha).trans ?_
    have hsub : ((8 * t * (h + 3) + 17 * t : ℕ) : ℝ) - ((4 * t * (h + 3) : ℕ) : ℝ) - (t : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * (((h + 3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) := by
      subst ht; push_cast; ring
    linarith
  · have hp : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (positive_definite_lattice_reduction_holds.trans_lt hr)
    refine membership_monotone_in_parameter (mem_derivative_graded_ideal_witt_constructions_2 (cardinality_bound v e hp) I) ?_
    have hD : ((4 * t * (h + 3) : ℕ) : ℝ) = ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * ((h + 3 : ℕ) : ℝ) := by
      subst ht; push_cast; ring
    have cast_expansion_eq : ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) = 8 * (((2 ^ h : ℕ) : ℝ) + 1) ^ 2 := by push_cast; ring
    have hx : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hm1
    have moller_character_formula : 0 ≤ dual_vector_sum_formula p 1 I := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I
    have hd : dual_vector_sum_formula p 1 I ≤ 4 * ((2 ^ h : ℕ) : ℝ) + 3 := by
      have h2 := hIc
      push_cast at h2 ⊢
      linarith
    have coroot_commutes_with_other_e : (1 : ℝ) ≤ e := by exact_mod_cast he
    rw [hD, cast_expansion_eq]
    set x : ℝ := ((2 ^ h : ℕ) : ℝ)
    have ceiling_quotient_formula : ((e : ℝ) + x + 1) * dual_vector_sum_formula p 1 I ≤ ((e : ℝ) * (x + 2)) * (4 * (x + 1)) :=
      mul_le_mul (by nlinarith) (by linarith) moller_character_formula (by positivity)
    have degree_formula_local_embedding_approximation : 0 ≤ (e : ℝ) * ((x + 1) * (7 * x + 6)) := by positivity
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
    linarith

end bounded_height_framework.witt_vector_weighted_frobenius
