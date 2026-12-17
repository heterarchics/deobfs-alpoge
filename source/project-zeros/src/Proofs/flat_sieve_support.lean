module

public import Proofs.sieve_weighted_bounds
public import Proofs.weighted_sum_truncation
public import Proofs.stepped_function_weighted_sum

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.sieve_support_properties

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem flat :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      (∀ p : R.supp, ∀ b : Fin tendsto_to_zero_transverse_tendsto.I,
        (R.L' p).flat_structure_diophantine_approximation_main_10 tendsto_to_zero_transverse_tendsto.a₀ (fun k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b} => R.S k.1) tendsto_to_zero_transverse_tendsto.sc.n ⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  refine ⟨max 8 (15 + 3 * ((a + 12) * cH + 10 * (a + 8))), fun tendsto_to_zero_transverse_tendsto R hx p b => ?_⟩
  have h_x_le_pow8 : 8 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hx
  have hxC : 15 + 3 * ((a + 12) * cH + 10 * (a + 8)) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have ha := R.a_nonneg
  have h_card_mul_le : (1 : ℝ) ≤ cH := by exact_mod_cast R.c_h_lower_bound
  have fourier_parity : 1 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have h_eta_le := tendsto_to_zero_transverse_tendsto.eta_bound_7
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.h_m0_pos
  have eta_bound : 0 < R.rescaled_eta := div_pos hη (by linarith)
  have h_setoid_ker_le : R.rescaled_eta ≤ tendsto_to_zero_transverse_tendsto.η := div_le_self hη.le hM
  have h_ker_bound_3 : R.rescaled_eta ≤ 1 / 10 := by linarith
  have h_nat_between : tendsto_to_zero_transverse_tendsto.x ≤ (R.q₀ : ℝ) := by
    have h1 : tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 fourier_parity
    exact h1.trans R.analytic_closure_bound
  have zero_character_bounded_denominator : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
  have h_height_bound_23 : Real.log tendsto_to_zero_transverse_tendsto.x ≤ R.log_q_zero := Real.log_le_log hx0 h_nat_between
  have hL2 : 2 ≤ R.log_q_zero := by
    have he : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.exp 2 ≤ R.q₀ := by linarith
    have h2 := Real.log_le_log (Real.exp_pos 2) this
    rw [Real.log_exp] at h2
    exact h2
  have hT : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T ^ c := one_le_pow₀ (by linarith [tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound])
  have hh : 1 ≤ tendsto_to_zero_transverse_tendsto.h := hT.trans tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have ha₀ : 0 < tendsto_to_zero_transverse_tendsto.a₀ := mul_pos (by linarith) hx0
  have hn : tendsto_to_zero_transverse_tendsto.x ≤ (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) := by rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq]; exact Nat.le_ceil _
  have hnm : ∀ ν τ u, stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ≠ 0 →
      (tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η ≤ u ∧ u < tendsto_to_zero_transverse_tendsto.start ν * tendsto_to_zero_transverse_tendsto.η + β₀ ∧ ∃ j, tendsto_to_zero_transverse_tendsto.ψ ν τ j ≠ 0 :=
    fun ν τ u h => stepped_function_weighted_sum.weighted_sum_nonzero_support hη (fun j hj => tendsto_to_zero_transverse_tendsto.ψ_zero ν τ j hj) h
  have h_first_col_nonzero : ∀ ν τ u, stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ≠ 0 →
      0 ≤ u ∧ u < Real.log tendsto_to_zero_transverse_tendsto.x := by
    intro ν τ u h
    obtain ⟨h1, h2, -⟩ := hnm ν τ u h
    have := tendsto_to_zero_transverse_tendsto.sup_exp_bound_upper_bound ν
    exact ⟨le_trans (by positivity) h1, by linarith⟩
  have hnd : ∀ ν ν' τ u, ν ≠ ν' → tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν' →
      stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ≠ 0 →
      stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν' τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν') u ≠ 0 → False := by
    intro ν ν' τ u kernel_nonzero_2 hb h h'
    obtain ⟨h1, h2, h3⟩ := hnm ν τ u h
    obtain ⟨h_coeff_eq_5, h2', h_g3_fixed⟩ := hnm ν' τ u h'
    rcases tendsto_to_zero_transverse_tendsto.reduced_matrix_construction ν ν' kernel_nonzero_2 hb τ h3 h_g3_fixed with hc | hc <;> linarith
  have closure_ops_nonneg : ∀ b' τ u, 0 ≤ tendsto_to_zero_transverse_tendsto.field_access b' τ u := by
    intro b' τ u; unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
    exact Finset.sum_nonneg fun ν _ => stepped_function_weighted_sum.nonneg_three_step_matrix_construction_2 _ _ _ _
  have h_finite_cover : ∀ b' τ u, ∃ m : ℕ, tendsto_to_zero_transverse_tendsto.field_access b' τ u = m := by
    intro b' τ u; unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
    refine Finset.sum_induction _ (fun r : ℝ => ∃ m : ℕ, r = m) ?_ ⟨0, by simp⟩
      fun ν _ => stepped_function_weighted_sum.weighted_sum_is_natural _ _ _ _
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m + m', by push_cast; ring⟩
  have h_cover_le_n : ∀ b' τ u, tendsto_to_zero_transverse_tendsto.field_access b' τ u ≤ tendsto_to_zero_transverse_tendsto.sc.n := by
    intro b' τ u; unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
    by_cases h : ∃ ν, tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b' ∧ stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ≠ 0
    · obtain ⟨ν, term_evmoge, hν⟩ := h
      rw [Finset.sum_eq_single_of_mem ν (by simp [term_evmoge]) ?_]
      · have := tendsto_to_zero_transverse_tendsto.num_le ν
        exact (stepped_function_weighted_sum.span_le_submodule (M := tendsto_to_zero_transverse_tendsto.num ν) (fun j => tendsto_to_zero_transverse_tendsto.psi_upper_bound ν τ j) u).trans (by linarith)
      · intro ν' hν' kernel_nonzero_2; by_contra hc
        exact hnd ν' ν τ u kernel_nonzero_2 ((Finset.mem_filter.1 hν').2.trans term_evmoge.symm) hc hν
    · push Not at h
      rw [Finset.sum_eq_zero fun ν hν => h ν (Finset.mem_filter.1 hν).2]; positivity
  have windowed_fn_nonzero : ∀ b' (i : ℕ) τ u, indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b') i τ u ≠ 0 →
      R.log_q_zero ≤ u ∧ u < 2 * R.log_q_zero := by
    intro b' i τ u h
    have hp : box_expand R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b') τ u ≠ 0 := by
      unfold indexed_windowed_function at h; split_ifs at h
      · exact h
      · exact absurd rfl h
    constructor
    · by_contra hc; push Not at hc
      exact hp (windowed_vanishes_outside eta_bound τ (Or.inl hc))
    · by_contra hc; push Not at hc
      exact hp (windowed_vanishes_outside eta_bound τ (Or.inr hc))
  have hpc : ∀ b' (i : ℕ) τ u, indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b') i τ u = 0 ∨
      indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b') i τ u = box_expand R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b') τ u := by
    intro b' i τ u; unfold indexed_windowed_function; split_ifs <;> simp
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := by
    intro k τ u; cases k with
    | inl ν => exact stepped_function_weighted_sum.nonneg_three_step_matrix_construction_2 _ _ _ _
    | inr bi =>
      show 0 ≤ indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ u
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      exact windowed_nonneg (h_cover_le_n bi.1) τ u
  have rank_is_nat : ∀ k τ u, ∃ m : ℕ, R.S k τ u = m := by
    intro k τ u; cases k with
    | inl ν => exact stepped_function_weighted_sum.weighted_sum_is_natural _ _ _ _
    | inr bi =>
      show ∃ m : ℕ, indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ u = m
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · exact ⟨0, by simp⟩
      · exact windowed_integer_valued (closure_ops_nonneg bi.1) (h_cover_le_n bi.1) (h_finite_cover bi.1) τ u
  have h_s_le_bound : ∀ k τ u, R.S k τ u ≤ tendsto_to_zero_transverse_tendsto.sc.n := by
    intro k τ u; cases k with
    | inl ν =>
      have := tendsto_to_zero_transverse_tendsto.num_le ν
      exact (stepped_function_weighted_sum.span_le_submodule (M := tendsto_to_zero_transverse_tendsto.num ν) (fun j => tendsto_to_zero_transverse_tendsto.psi_upper_bound ν τ j) u).trans (by linarith)
    | inr bi =>
      show indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ u ≤ tendsto_to_zero_transverse_tendsto.sc.n
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · positivity
      · exact windowed_le_n (closure_ops_nonneg bi.1) τ u
  have h_lift_endomorphism_bound : ∀ k τ u, R.S k τ u ≠ 0 → 0 ≤ u ∧ u < 2 * R.log_q_zero := by
    intro k τ u h; cases k with
    | inl ν => have := h_first_col_nonzero ν τ u h; exact ⟨this.1, by linarith⟩
    | inr bi => have := windowed_fn_nonzero bi.1 bi.2 τ u h; exact ⟨by linarith, this.2⟩
  have distinct_components_zero : ∀ k k' τ u, R.index_to_component k = R.index_to_component k' → k ≠ k' → R.S k τ u = 0 ∨ R.S k' τ u = 0 := by
    intro k k' τ u hb kernel_nonzero_2
    by_contra hc; push Not at hc; obtain ⟨h, h'⟩ := hc
    cases k with
    | inl ν => cases k' with
      | inl ν' => exact hnd ν ν' τ u (fun e => kernel_nonzero_2 (by rw [e])) hb h h'
      | inr bi' => have := h_first_col_nonzero ν τ u h; have := (windowed_fn_nonzero bi'.1 bi'.2 τ u h').1; linarith
    | inr bi => cases k' with
      | inl ν' => have := h_first_col_nonzero ν' τ u h'; have := (windowed_fn_nonzero bi.1 bi.2 τ u h).1; linarith
      | inr bi' =>
        obtain ⟨choice_2_aI1_n1_le_k0_2T, i⟩ := bi; obtain ⟨choice_a_n1_bound, i'⟩ := bi'
        have hb' : choice_2_aI1_n1_le_k0_2T = choice_a_n1_bound := hb
        subst hb'
        have hii : (i : ℕ) ≠ i' := fun e => kernel_nonzero_2 (by rw [Fin.ext e])
        rcases components_disjoint_support (η' := R.rescaled_eta) (L := R.log_q_zero) (n := tendsto_to_zero_transverse_tendsto.sc.n) (F := tendsto_to_zero_transverse_tendsto.field_access choice_2_aI1_n1_le_k0_2T) hii τ u with e | e
        · exact h e
        · exact h' e
  refine
    { a_pos_2 := ha₀
      nonneg := fun k τ u => hS0 k.1 τ u
      nat := fun k τ u => rank_is_nat k.1 τ u
      sum_le := ?_
      disjoint_spans_preserved := fun k k' τ u kernel_nonzero_2 => distinct_components_zero k.1 k'.1 τ u (k.2.trans k'.2.symm) (fun e => kernel_nonzero_2 (Subtype.ext e))
      shift_join := ?_
      supp := ?_
      common_energy_set_of_element := ?_ }
  · intro τ u
    by_cases h : ∃ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, R.S k.1 τ u ≠ 0
    · obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := h
      rw [Finset.sum_eq_single drop_first_var_aeval (fun k _ kernel_nonzero_2 => (distinct_components_zero k.1 drop_first_var_aeval.1 τ u (k.2.trans drop_first_var_aeval.2.symm)
        (fun e => kernel_nonzero_2 (Subtype.ext e))).resolve_right transition_matrix_existence) (by simp)]
      exact h_s_le_bound drop_first_var_aeval.1 τ u
    · push Not at h; rw [Finset.sum_eq_zero fun k _ => h k]; positivity
  · rintro ⟨k, hk⟩
    have linear_le_tower : (1 : ℝ) / 10 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    cases k with
    | inl ν =>
      refine ⟨tendsto_to_zero_transverse_tendsto.start ν * tendsto_to_zero_transverse_tendsto.η, fun τ u h => ?_⟩
      obtain ⟨h1, h2, -⟩ := hnm ν τ u h
      have := R.h_beta_bound
      exact ⟨h1, by linarith⟩
    | inr bi =>
      obtain ⟨hW, h_prod_bound_2⟩ := step_size_positive_and_log_bound eta_bound h_ker_bound_3
      refine ⟨(((⌈R.log_q_zero / R.rescaled_eta⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (grid_count_param R.rescaled_eta : ℝ)) * R.rescaled_eta,
        fun τ u h => ?_⟩
      have hz : u < (((⌈R.log_q_zero / R.rescaled_eta⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (grid_count_param R.rescaled_eta : ℝ)) * R.rescaled_eta ∨
          (((⌈R.log_q_zero / R.rescaled_eta⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (grid_count_param R.rescaled_eta : ℝ)) * R.rescaled_eta ≤ u →
          indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2 τ u = 0 := fun boolean_component_weight =>
        component_vanishing_outside_interval eta_bound h_ker_bound_3 _ τ (by exact_mod_cast boolean_component_weight)
      have h' : ¬ _ := fun boolean_component_weight => h (hz boolean_component_weight)
      push Not at h'
      have fiber_product_construction : (((⌈R.log_q_zero / R.rescaled_eta⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (grid_count_param R.rescaled_eta : ℝ)) * R.rescaled_eta =
          (((⌈R.log_q_zero / R.rescaled_eta⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (grid_count_param R.rescaled_eta : ℝ)) * R.rescaled_eta +
            R.rescaled_eta * (grid_count_param R.rescaled_eta : ℝ) := by ring
      exact ⟨h'.1, by linarith [h'.2]⟩
  · rintro ⟨k, hk⟩ τ u h
    obtain ⟨hu0, hu2⟩ := h_lift_endomorphism_bound k τ u h
    have hβ : (R.L' p).g.β = R.β := R.beta_preserved p.1 p.2
    have h3 : Real.exp (3 * R.log_q_zero) = (R.q₀ : ℝ) ^ 3 := by
      unfold full_sieve_construction.log_q_zero
      rw [show 3 * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log zero_character_bounded_denominator]
    constructor
    · rw [hβ, R.β_eq, ← h3, Real.exp_neg]
      show tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / _ < tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x * _
      rw [← div_eq_mul_inv]
      exact div_lt_div_of_pos_left ha₀ (Real.exp_pos _) (Real.exp_lt_exp.2 (by linarith))
    · have htop := R.closure_under_ops_bound p.1 p.2
      have padic_val_bound : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc tendsto_to_zero_transverse_tendsto.a₀ * Real.exp (-u) ≤ tendsto_to_zero_transverse_tendsto.a₀ := mul_le_of_le_one_right ha₀.le padic_val_bound
        _ ≤ _ := by
          show tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ≤ (R.pl p.1 p.2).g.β * Real.exp ((((R.pl p.1 p.2).alg_closure_zmod_p_unitary_approximation_setup - (R.pl p.1 p.2).m₁ : ℕ) : ℝ) *
            (R.pl p.1 p.2).N₁ * (R.pl p.1 p.2).g.η)
          rw [Nat.cast_sub (R.pl p.1 p.2).m1_le_closure, R.beta_preserved p.1 p.2]
          exact htop
  · intro τ
    set m := ⌈β₀ / tendsto_to_zero_transverse_tendsto.η⌉₊ with hm
    have card_lower_bound_3 : β₀ ≤ m * tendsto_to_zero_transverse_tendsto.η := by
      have := Nat.le_ceil (β₀ / tendsto_to_zero_transverse_tendsto.η); rwa [div_le_iff₀ hη] at this
    set D : Finset ℝ := (Finset.univ.filter (fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b)).biUnion
      (fun ν => (Finset.range (m + 1)).image (fun j : ℕ => ((tendsto_to_zero_transverse_tendsto.start ν : ℝ) + j) * tendsto_to_zero_transverse_tendsto.η)) with hD
    set triple_interaction_limit : Finset ℤ := ((Finset.range (R.chain_module_at_index + 2)).image
        (fun j : ℕ => ⌈R.log_q_zero / R.rescaled_eta⌉ + (j : ℤ) * (grid_count_param R.rescaled_eta : ℤ))) ∪ {⌊2 * R.log_q_zero / R.rescaled_eta⌋} ∪
      D.biUnion (fun d => {⌊(d + R.log_q_zero) / R.rescaled_eta⌋ - 1, ⌊(d + R.log_q_zero) / R.rescaled_eta⌋, ⌊(d + R.log_q_zero) / R.rescaled_eta⌋ + 1})
      with main_implication
    have hFc : ∀ v v', v ≤ v' → (∀ d ∈ D, d < v ∨ v' < d) → tendsto_to_zero_transverse_tendsto.field_access b τ v = tendsto_to_zero_transverse_tendsto.field_access b τ v' := by
      intro v v' h_mul_self_sqrt hd
      unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
      refine Finset.sum_congr rfl fun ν hν =>
        stepped_function_weighted_sum.sum_invariance_outside_grid hη m card_lower_bound_3 (fun j hj => tendsto_to_zero_transverse_tendsto.ψ_zero ν τ j hj) h_mul_self_sqrt fun j hj => hd _ ?_
      exact Finset.mem_biUnion.2 ⟨ν, by simpa using hν, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
    have key : ∀ (k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}) (v v' : ℝ), v ≤ v' →
        (∀ z ∈ D ∪ triple_interaction_limit.image (fun z : ℤ => (z : ℝ) * R.rescaled_eta), z < v ∨ v' < z) →
        R.S k.1 τ v = R.S k.1 τ v' := by
      rintro ⟨k, hk⟩ v v' h_mul_self_sqrt hs
      have h_pow_2 : ∀ d ∈ D, d < v ∨ v' < d := fun d hd => hs d (Finset.mem_union_left _ hd)
      have hsS : ∀ z ∈ triple_interaction_limit, (z : ℝ) * R.rescaled_eta < v ∨ v' < z * R.rescaled_eta := fun z hz =>
        hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
      cases k with
      | inl ν =>
        have hk' : tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b := hk
        refine stepped_function_weighted_sum.sum_invariance_outside_grid hη m card_lower_bound_3 (fun j hj => tendsto_to_zero_transverse_tendsto.ψ_zero ν τ j hj) h_mul_self_sqrt fun j hj => h_pow_2 _ ?_
        exact Finset.mem_biUnion.2 ⟨ν, by simpa using hk', Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
      | inr bi =>
        obtain ⟨choice_2_aI1_n1_le_k0_2T, i⟩ := bi
        have hb1 : choice_2_aI1_n1_le_k0_2T = b := hk
        subst choice_2_aI1_n1_le_k0_2T
        obtain ⟨hW, -⟩ := step_size_positive_and_log_bound eta_bound h_ker_bound_3
        have h_final_4 : (0 : ℤ) < (grid_count_param R.rescaled_eta : ℤ) := by exact_mod_cast hW
        have perm_avoiding_bound : (i : ℕ) < R.chain_module_at_index := i.2
        show indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) i τ v = indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) i τ v'
        rw [stepped_function_weighted_sum.group_term_floor_eval, stepped_function_weighted_sum.group_term_floor_eval]
        refine stepped_function_weighted_sum.floor_step_equality eta_bound _ h_mul_self_sqrt fun z hz hz' => ?_
        obtain ⟨coordinate_satisfies_H, hz2⟩ := stepped_function_weighted_sum.floor_interval_containment eta_bound hz hz'
        have hnot : z + 1 ∉ triple_interaction_limit := by
          intro hm'
          rcases hsS _ hm' with h | h <;> push_cast at h <;> linarith
        have hcol : ∀ j : ℕ, j < R.chain_module_at_index + 2 → ⌈R.log_q_zero / R.rescaled_eta⌉ + (j : ℤ) * (grid_count_param R.rescaled_eta : ℤ) ∈ triple_interaction_limit :=
          fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
        have hDz : ∀ d ∈ D, d < (z : ℝ) * R.rescaled_eta - R.log_q_zero ∨ ((z : ℝ) + 2) * R.rescaled_eta - R.log_q_zero < d := by
          intro d hd
          by_contra hc; push Not at hc
          have he1 : z ≤ ⌊(d + R.log_q_zero) / R.rescaled_eta⌋ := Int.le_floor.2 (by rw [le_div_iff₀ eta_bound]; linarith)
          have e2_intertwining : ⌊(d + R.log_q_zero) / R.rescaled_eta⌋ < z + 3 :=
            Int.floor_lt.2 (by push_cast; rw [div_lt_iff₀ eta_bound]; nlinarith)
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, hd, ?_⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have spectrum_map_composition_2 : tendsto_to_zero_transverse_tendsto.field_access b τ ((z : ℝ) * R.rescaled_eta - R.log_q_zero) = tendsto_to_zero_transverse_tendsto.field_access b τ (((z : ℝ) + 1) * R.rescaled_eta - R.log_q_zero) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp id fun h => by nlinarith
        have zmod_two_2 : tendsto_to_zero_transverse_tendsto.field_access b τ (((z : ℝ) + 1) * R.rescaled_eta - R.log_q_zero) =
            tendsto_to_zero_transverse_tendsto.field_access b τ (((z : ℝ) + 2) * R.rescaled_eta - R.log_q_zero) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp (fun h => by nlinarith) id
        refine stepped_function_weighted_sum.group_term_step_equality eta_bound h_final_4 ?_ ?_ ?_ ?_ spectrum_map_composition_2 zmod_two_2
        · intro e; apply hnot; rw [e]; exact hcol i (by omega)
        · intro e; apply hnot; rw [e]
          have := hcol (i + 1) (by omega); push_cast at this; exact this
        · intro e; apply hnot; rw [e]
          have := hcol 0 (by omega); simpa using this
        · intro e; apply hnot; rw [e]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    refine ⟨D ∪ triple_interaction_limit.image (fun z : ℤ => (z : ℝ) * R.rescaled_eta), ?_, ?_⟩
    · have hdc_2 : (D.card : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x * (m + 1) := by
        have h1 : D.card ≤ (Finset.univ.filter (fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b)).card * (m + 1) := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum (g := fun _ => m + 1) fun ν _ => Finset.card_image_le.trans (by simp)).trans ?_
          simp
        have h2 := tendsto_to_zero_transverse_tendsto.fiber_card_bound_2 b
        calc (D.card : ℝ) ≤ (((Finset.univ.filter (fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b)).card * (m + 1) : ℕ) : ℝ) := by
              exact_mod_cast h1
          _ ≤ tendsto_to_zero_transverse_tendsto.x * (m + 1) := by push_cast; gcongr
      have h_card_bound_23 : triple_interaction_limit.card ≤ (R.chain_module_at_index + 2) + 1 + 3 * D.card := by
        refine (Finset.card_union_le _ _).trans ?_
        refine add_le_add ((Finset.card_union_le _ _).trans
          (add_le_add (Finset.card_image_le.trans (by simp)) (by simp))) ?_
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_sum fun d _ => Finset.card_le_three).trans ?_
        simp [mul_comm]
      have eval2_homogeneous_scaling_compatible_embedding_lifting : (D ∪ triple_interaction_limit.image (fun z : ℤ => (z : ℝ) * R.rescaled_eta)).card ≤ D.card + triple_interaction_limit.card :=
        (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le)
      have h_e_eq_zero : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by linarith
      have hP : (R.chain_module_at_index : ℝ) ≤ 3 + 3 * ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * tendsto_to_zero_transverse_tendsto.x := by
        have h1 : (R.chain_module_at_index : ℝ) ≤ 3 * R.log_q_zero := grid_count_bound eta_bound h_ker_bound_3 hL2
        have h2 : R.log_q_zero ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log tendsto_to_zero_transverse_tendsto.x := by
          unfold full_sieve_construction.log_q_zero
          have hq := R.q_le_two_x
          calc Real.log R.q₀ ≤ Real.log (2 * tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8))) :=
                Real.log_le_log zero_character_bounded_denominator hq
            _ = Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log tendsto_to_zero_transverse_tendsto.x := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0]
        have h3 : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
        have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have h5 := mul_le_mul_of_nonneg_left h3 h_e_eq_zero
        linarith
      have hcard : ((D ∪ triple_interaction_limit.image (fun z : ℤ => (z : ℝ) * R.rescaled_eta)).card : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 3) :=
        (Nat.cast_le.2 eval2_homogeneous_scaling_compatible_embedding_lifting).trans (stepped_function_weighted_sum.B_bound hx1 hxC h_e_eq_zero ha R.h_beta_pos_2 R.h_beta_bound tendsto_to_zero_transverse_tendsto.eta_lower_bound_2 hη hdc_2 hP
          (by omega))
      exact Nat.cast_le.1 (hcard.trans (Nat.le_ceil _))
    · intro k u u' hs
      rcases le_total u u' with h | h
      · exact key k u u' h fun z hz => by
          have := hs z hz; rwa [min_eq_left h, max_eq_right h] at this
      · exact (key k u' u h fun z hz => by
          have := hs z hz; rwa [min_eq_right h, max_eq_left h] at this).symm

end spectral_character_approximation.sieve_support_properties
