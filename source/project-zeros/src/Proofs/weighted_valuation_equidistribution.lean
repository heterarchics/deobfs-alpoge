module

public import Proofs.le_act_box_mod_quotient
public import Proofs.convolution_foldr_distance_bounds
public import Proofs.entropy_w_function_bounds
public import Proofs.transport_shift_bounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

open spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.box_shift_operator_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

namespace weighted_valuation_module_setup

theorem zero_add_eq {A : matroid_structure_entropy_decomposition_determinant_3} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := op_smul_add (0 : ℝ≥0) 1 x
  rwa [normed_smul_metric_space.zero_smul', one_smul, zero_add, one_smul] at h

variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ)

def def_weighted_valuation (a : ℕ) (q : σ → ℕ) (S : Finset Pl) (c : Pl → Fin 3) : Pl → ℤ := fun π =>
  if π ∈ S then -((a : ℤ) * q (e.up π) * ternary_coefficients (c π)) else 0

theorem def_weighted_valuation_empty (a : ℕ) (q : σ → ℕ) (c : Pl → Fin 3) : def_weighted_valuation e a q ∅ c = 0 := by
  funext π
  simp [def_weighted_valuation]

theorem embedding_up_injective : Function.Injective e.up := by
  intro π π' h
  simpa [root_continuity_and_factorization.up] using h

end weighted_valuation_module_setup

theorem shift_increases_element {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_pl_type] {e : root_continuity_and_factorization Pl h_pl_type σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2)
    (hT : zmod_equidistribution_main.sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (term_odirzr : 1 ≤ Hn) (sieve_nonzero_cond : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (left_kernel_of_one_minus_eps : 4 ≤ J)
    (h_bound_71 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α)) (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π))) :
    Le (fun b c => box_add_at_index e 0 (fun π => -((a : ℤ) * q (e.up π) * e.inverse_linear_comb a wi c π)) b)
      (encoding_sum_construction e h_log_deriv (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (perturbed_element_construction 1 (e.inverse_sign_indicator a wi) (zero_2 : approximation_data_field_sieve_construction w (Box (e.rescale_modulus a q))))
      (zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ)) := by
  refine ⟨fun d => box_shift_bijective e _, fun A X h_mul_le_16 => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, h_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_mul_le_16
  set β : product_finite_type → Pl → Fin 3 := fun o => e.inverse_sign_indicator a wi (X o) with h_le_min_2
  have h_unitary_cond : measurable_wrt β X := fun ω ω' h => by simp only [h_le_min_2, h]
  have h_pair_dependent : Loc β := hX.1.pair_relation_base h_unitary_cond
  set dual_pair_condition_orthogonal_partial_sums_bilinear_forms := encoding_sum_construction e h_log_deriv (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) with h_extra_hypothesis_4
  set c0 : ℝ := 50 * sc.e + 20 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T with hc0
  have hy : (perturbed_element_construction 1 (e.inverse_sign_indicator a wi) (zero_2 : approximation_data_field_sieve_construction w (Box (e.rescale_modulus a q)))).Y X = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β := by
    show (0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β
    rw [one_smul, weighted_valuation_module_setup.zero_add_eq]
  set B : Finset Pl → product_finite_type → Box (e.rescale_modulus a Q) :=
    fun S o => box_add_at_index e 0 (weighted_valuation_module_setup.def_weighted_valuation e a q S (β o)) (A o) with h_l1_norm_height
  have hact : (fun o => box_add_at_index e 0 (fun π => -((a : ℤ) * q (e.up π) * e.inverse_linear_comb a wi (X o) π)) (A o)) =
      B Finset.univ := by
    funext o
    simp only [h_l1_norm_height]
    congr 1
    funext π
    simp only [weighted_valuation_module_setup.def_weighted_valuation, Finset.mem_univ, if_true, h_le_min_2]
    rw [ternary_value_equals_coefficient e ha.1 main_implication_one_holds_number_theoretic_transfer hw hwH term_odirzr sieve_nonzero_cond left_kernel_of_one_minus_eps (X o) π]
  rw [hy, hact]
  have h_bounded_2 : ∀ S, uniform_random_variable (B S) ∧ Indep β (B S) := by
    intro S
    have h := Indep.rel_update hA h_bounds (fun x : Box (e.rescale_modulus a q) =>
      Equiv.ofBijective _ (box_shift_bijective e (Q' := e.rescale_modulus a Q) (weighted_valuation_module_setup.def_weighted_valuation e a q S (e.inverse_sign_indicator a wi x))))
    exact ⟨h.1, (h.2.mono (fun _ _ h => h) h_unitary_cond).symm⟩
  have h_card_le_3 : Fintype.card Pl ≤ Fintype.card σ := Fintype.card_le_of_injective _ (weighted_valuation_module_setup.embedding_up_injective e)
  have hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by exact_mod_cast h_card_le_3) hσ
  have hH : H β ≤ sc.G := entropy_bound_by_G h_pair_dependent sc hT hPl
  have cumulative_implication : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.sc_T_lower_bound 10)
  have h_tau0_nonneg : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) cumulative_implication
    simpa [one_div] using h1
  have hκ : ∀ (π₀ : Pl) (c : Pl → Fin 3), |(((-((a : ℤ) * q (e.up π₀) * ternary_coefficients (c π₀))) : ℤ) : ℝ)| ≤
      (sc.T ^ 10)⁻¹ * (e.rescale_modulus a Q (e.up π₀) : ℝ) := by
    intro π₀ c
    have hd : |((ternary_coefficients (c π₀) : ℤ) : ℝ)| ≤ 1 := by
      generalize c π₀ = i
      fin_cases i <;> simp [ternary_coefficients]
    have hq : (q (e.up π₀) : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q (e.up π₀) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [hQ (e.up π₀)]
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q (e.up π₀) := by positivity
    rw [at_up_equals_a_times_q e a Q π₀]
    push_cast
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg zero_character_bounded_denominator]
    calc (a : ℝ) * q (e.up π₀) * |((ternary_coefficients (c π₀) : ℤ) : ℝ)| ≤ a * q (e.up π₀) * 1 := by gcongr
      _ ≤ a * ((sc.T ^ 10)⁻¹ * Q (e.up π₀)) := by rw [mul_one]; gcongr
      _ = (sc.T ^ 10)⁻¹ * (a * Q (e.up π₀)) := by ring
  have reduce_polynomial_identity_to_S : ∀ (S : Finset Pl) (π₀ : Pl), π₀ ∉ S →
      dist (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Y (B S) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Y (B (insert π₀ S)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) ≤ c0 := by
    intro S π₀ hπ₀
    set k : (Pl → Fin 3) → ℤ := fun c => -((a : ℤ) * q (e.up π₀) * ternary_coefficients (c π₀)) with factorial_divisibility_preservation
    have hk : ∀ c, (a : ℤ) ∣ k c := fun c => by
      simp only [factorial_divisibility_preservation]
      exact (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _).neg_right
    have hB' : B (insert π₀ S) = fun o => box_add_at_index e 0 (fun π => if π = π₀ then k (β o) else 0) (B S o) := by
      funext o
      simp only [h_l1_norm_height]
      rw [box_shift_compose]
      congr 1
      funext π
      simp only [factorial_divisibility_preservation, Pi.add_apply, weighted_valuation_module_setup.def_weighted_valuation, Finset.mem_insert]
      by_cases hπ : π = π₀
      · rw [hπ]
        simp [hπ₀]
      · simp [hπ]
    refine (dist_box_shift_bound h_log_deriv (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) h_pair_dependent
      (h_bounded_2 S).1 (h_bounded_2 _).1 (h_bounded_2 S).2 (h_bounded_2 _).2 π₀ k hk hB').trans ?_
    have hU : uniform_random_variable (fun o => B S o (e.up π₀)) := uniform_random_variable.comp (h_bounded_2 S).1 (box_projection_surjective_box_surjectivity_constructions (Q := e.rescale_modulus a Q) (e.up π₀))
    have h_indep_56 : Indep (fun o => B S o (e.up π₀)) β :=
      (h_bounded_2 S).2.symm.mono (fun ω ω' h => congrFun h _) (fun _ _ h => h)
    exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_tau0 w (J' (e.up π₀)) hU h_pair_dependent h_indep_56 hH k h_tau0_nonneg (hκ π₀)
  have hchain : ∀ S : Finset Pl,
      dist (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Y A ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Y (B S) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) ≤ S.card * c0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : B ∅ = A := by
        funext o
        simp only [h_l1_norm_height, weighted_valuation_module_setup.def_weighted_valuation_empty, box_shift_zero]
      rw [h0, dist_self]
      simp
    · intro π₀ S hπ₀ ih
      calc dist (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Y A ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Y (B (insert π₀ S)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β)
          ≤ dist (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Y A ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Y (B S) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) +
            dist (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Y (B S) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Y (B (insert π₀ S)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) :=
            dist_triangle _ _ _
        _ ≤ S.card * c0 + c0 := add_le_add ih (reduce_polynomial_identity_to_S S π₀ hπ₀)
        _ = (insert π₀ S).card * c0 := by
            rw [Finset.card_insert_of_notMem hπ₀]
            push_cast
            ring
  refine (hchain Finset.univ).trans ?_
  rw [Finset.card_univ]
  exact linear_bound_involving_sqrt_m sc hT h_card_le_3 Fintype.card_pos hσ

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds
