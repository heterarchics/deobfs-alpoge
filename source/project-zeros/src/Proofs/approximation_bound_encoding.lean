module
public import Proofs.place_encoding_extract

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.encoding_fiber_decomposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.partition_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem main_approximation_bound_encoding_fiber_decomposition (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, matrix_word_data.good_point_condition_predicate_height_bounds ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ X : product_finite_type → Box Q, uniform_random_variable X →
      norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y X) ≤
        √(∑ π, norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v =>
              lift_zmod_to_box unit_empty_equiv_fin_two (fun i => (J (index_pair_from_pi e π i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
              (fun o i => X o (index_pair_from_pi e π i))) ^ 2 +
          ∑ i, norm_from_origin ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
  refine ⟨c₁ + 4, ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi h_bound_70 J k ν hν hk h_length_bound_2
    diff_helper σ' hσ1 h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs h_exp_bound_35 X hX
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_ramification_tower : sc.e ≤ (sc.T ^ c)⁻¹ := quadratic_fourier_bound.1.1
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_sigma_exists : (0 : ℝ) < σ' := by linarith
  have pos_diff_sum : (0 : ℝ≥0) < σ' := by exact_mod_cast h_sigma_exists
  have transition_matrix_existence : 0 < k := by omega
  have h_card_pair_sum : Fintype.card (Pl ⊕ h_pl_type) ≤ Fintype.card σ := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have h_symplectic_invariance : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have term_nrlupm : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans h_symplectic_invariance
  set M := max 1 (Fintype.card (Pl ⊕ h_pl_type)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have m_le_g : (M : ℝ) ≤ sc.G := by
    have : (M : ℝ) ≤ max 1 (Fintype.card σ : ℝ) := by
      rw [hM, Nat.cast_max, Nat.cast_one]
      exact max_le_max le_rfl (by exact_mod_cast h_card_pair_sum)
    exact this.trans (max_le (by linarith) (by linarith))
  set R' := R / M with hR'
  have h_matrix_eq : Fintype.card (Pl ⊕ h_pl_type) * R' ≤ R :=
    (Nat.mul_le_mul_right _ (le_max_right _ _)).trans (by rw [mul_comm]; exact Nat.div_mul_le_self R M)
  have h_convergence : R' ≤ R := Nat.div_le_self R M
  have h_bound_30 : 2 * sc.G ≤ (R' : ℝ) / σ' := by
    rw [le_div_iff₀ h_sigma_exists]
    have h_scale_lower : 100 ≤ sc.G := by linarith
    have hlt : (R : ℝ) < R' * M + M := by exact_mod_cast Nat.lt_div_mul_add (by omega : 0 < M)
    have h1 : (R' : ℝ) * M ≤ R' * sc.G := mul_le_mul_of_nonneg_left m_le_g (by positivity)
    have h2 : (σ' * sc.G ^ 4 - 1) * sc.G < (R' : ℝ) * sc.G := by nlinarith
    have h3 : (σ' : ℝ) * sc.G ^ 4 - 1 < R' := lt_of_mul_lt_mul_right h2 (by linarith)
    have term_pfijol : 100 * sc.G ≤ sc.G ^ 2 := by nlinarith
    have h_implication : 2 * sc.G + 1 ≤ sc.G ^ 4 := by
      have : sc.G ^ 2 ≤ sc.G ^ 4 := by
        rw [show sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 by ring]
        nlinarith
      linarith
    have h4 : (σ' : ℝ) * (2 * sc.G + 1) ≤ σ' * sc.G ^ 4 := mul_le_mul_of_nonneg_left h_implication h_sigma_exists.le
    nlinarith
  set congruence_vanishing_with_moment_data : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α)) := fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with h_fin_family
  set X' : product_finite_type → ∀ x, fiber_type_encoding_fiber_decomposition e Q x := fun o => block_2 e Q (X o) with hx'_def
  have hX' : uniform_random_variable X' := projections e hX
  have hUx : ∀ x, uniform_random_variable (fun o => X' o x) := fun x => (indep_pi_iff.mp hX').1 x
  set z : Fin k → ∀ x, approximation_data_field_sieve_construction w (fiber_type_encoding_fiber_decomposition e Q x) := fun v => lift_j e congruence_vanishing_with_moment_data (ν v) with hz
  set o : ℝ := 2 * sc.e with ho
  have h_coeff_filter : ∀ v x, matrix_word_data.approximable_by_ball (z v x) ((R' : ℝ) / σ') o := by
    intro v x
    rcases x with π | j
    · exact two_indexed_measure_bound (fun i => J (index_pair_from_pi e π i)) (ν v) h_bound_30
    · exact tower_existence_from_parameters (J (e (.inr j))) (by linarith [h_bound_30, h_ideal_gen_prop, hT])
  have hA : (matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e congruence_vanishing_with_moment_data (ν v)).Y X =
      (matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => approximation_data_field_sieve_construction.iInf_mem_x (z v)).Y X' := eval_commute_block_multidim e congruence_vanishing_with_moment_data hν (s, 1) σ' R X hX
  have hB := matrix_word_data.approximation_bound_composite hν hs transition_matrix_existence pos_diff_sum h_matrix_eq z h_coeff_filter X' hX'
  let F' : ∀ x, approximation_data_field_sieve_construction w (fiber_type_encoding_fiber_decomposition e Q x) := fun x => match x with
    | .inl π => matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => z v (.inl π)
    | .inr j => congruence_vanishing_with_moment_data (e (.inr j))
  have h_dist_bound_18 : ∀ x, dist ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
      ((F' x).Y (fun o => X' o x)) ≤ 4 * o + 22 / σ' := by
    intro x
    have h4 : 4 / (σ' : ℝ) ≤ 22 / σ' := div_le_div_of_nonneg_right (by norm_num) h_sigma_exists.le
    have h_o_nonneg : 0 ≤ o := by positivity
    rcases x with π | j
    · have := matrix_word_data.approximation_bound_monotone_predicate_height_bounds hν hs transition_matrix_existence pos_diff_sum h_convergence (fun v => z v (.inl π))
        (fun v => h_coeff_filter v (.inl π)) _ (hUx (.inl π))
      exact this.trans (by linarith)
    · have := matrix_word_data.approximation_bound_single hν hs transition_matrix_existence pos_diff_sum (y := congruence_vanishing_with_moment_data (e (.inr j))) (h_coeff_filter ⟨0, transition_matrix_existence⟩ (.inr j)) _
        (hUx (.inr j))
      exact this.trans (by linarith)
  have hBC : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun x => matrix_word_data.to_multilinear_map hν (s, 1) σ' R' fun v => z v x).Y X') ((approximation_data_field_sieve_construction.iInf_mem_x F').Y X') ≤
      Fintype.card (Pl ⊕ h_pl_type) * (4 * o + 22 / σ') := by
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
    calc ∑ x ∈ Finset.univ, dist ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
          ((F' x).Y (fun o => X' o x)) ≤ ∑ _x ∈ (Finset.univ : Finset (Pl ⊕ h_pl_type)), (4 * o + 22 / σ') :=
          Finset.sum_le_sum fun x _ => h_dist_bound_18 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_norm_sq_sum : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x F').Y X') ^ 2 = ∑ x, norm_from_origin ((F' x).Y (fun o => X' o x)) ^ 2 := by
    rw [show (approximation_data_field_sieve_construction.iInf_mem_x F').Y X' = finsum_list (Finset.univ : Finset (Pl ⊕ h_pl_type)).toList
      (fun x => (F' x).Y (fun o => X' o x)) from rfl,
      binary_product_norm_squared hX' _ (fun x => (F' x).mean _ (hUx x)) (fun x => (F' x).fix _ (hUx x)) _
        (Finset.nodup_toList _), Finset.sum_map_toList]
  have hsum : ∑ x, norm_from_origin ((F' x).Y (fun o => X' o x)) ^ 2 =
      ∑ π, norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v =>
              lift_zmod_to_box unit_empty_equiv_fin_two (fun i => (J (index_pair_from_pi e π i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
              (fun o i => X o (index_pair_from_pi e π i))) ^ 2 +
          ∑ i, norm_from_origin ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 :=
    Fintype.sum_sum_type _
  have h_complexity_eq : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x F').Y X') = √(∑ π, norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v =>
                         lift_zmod_to_box unit_empty_equiv_fin_two (fun i => (J (index_pair_from_pi e π i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
                         (fun o i => X o (index_pair_from_pi e π i))) ^ 2 +
          ∑ i, norm_from_origin ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) := by
    rw [← hsum, ← h_norm_sq_sum]
    exact (Real.sqrt_sq dist_nonneg).symm
  have hAB := hB
  have distance_triangle_ineq : norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e congruence_vanishing_with_moment_data (ν v)).Y X) ≤
      norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x F').Y X') + dist ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => approximation_data_field_sieve_construction.iInf_mem_x (z v)).Y X')
        ((approximation_data_field_sieve_construction.iInf_mem_x fun x => matrix_word_data.to_multilinear_map hν (s, 1) σ' R' fun v => z v x).Y X') +
      dist ((approximation_data_field_sieve_construction.iInf_mem_x fun x => matrix_word_data.to_multilinear_map hν (s, 1) σ' R' fun v => z v x).Y X') ((approximation_data_field_sieve_construction.iInf_mem_x F').Y X') := by
    rw [hA]
    show dist _ 0 ≤ dist _ 0 + _ + _
    linarith [dist_triangle ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => approximation_data_field_sieve_construction.iInf_mem_x (z v)).Y X')
      ((approximation_data_field_sieve_construction.iInf_mem_x fun x => matrix_word_data.to_multilinear_map hν (s, 1) σ' R' fun v => z v x).Y X') 0,
      dist_triangle ((approximation_data_field_sieve_construction.iInf_mem_x fun x => matrix_word_data.to_multilinear_map hν (s, 1) σ' R' fun v => z v x).Y X') ((approximation_data_field_sieve_construction.iInf_mem_x F').Y X') 0]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hfin : 12 * sc.T * (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := twelve_T_over_T_pow_c_le_inv_T_pow_c1 sc.T hT hc
  have h_card_bound_24 : (Fintype.card (Pl ⊕ h_pl_type) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h_card_pair_sum
  have h_card_nonneg : (0 : ℝ) ≤ Fintype.card (Pl ⊕ h_pl_type) := by positivity
  have h_sum_bound_3 : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_pl_type)) + Fintype.card (Pl ⊕ h_pl_type) * (4 * o + 22 / σ') ≤
      (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
    have e1 : (Fintype.card (Pl ⊕ h_pl_type) : ℝ) * sc.e ≤ sc.T * (sc.T ^ c)⁻¹ :=
      mul_le_mul (h_card_bound_24.trans term_nrlupm) h_ramification_tower he0.le valuation_subring_integral.le
    have e2 : 44 * (Fintype.card (Pl ⊕ h_pl_type) : ℝ) / σ' ≤ 60 * Fintype.card σ / σ' :=
      div_le_div_of_nonneg_right (by linarith) h_sigma_exists.le
    have eval_rename_sum_inr_eq_aeval_map : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_pl_type)) + Fintype.card (Pl ⊕ h_pl_type) * (4 * o + 22 / σ') =
        12 * (Fintype.card (Pl ⊕ h_pl_type) * sc.e) + 44 * Fintype.card (Pl ⊕ h_pl_type) / σ' := by
      rw [ho]
      field_simp
      ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    linarith
  calc norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e congruence_vanishing_with_moment_data (ν v)).Y X)
      ≤ norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x F').Y X') + ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_pl_type)) +
          Fintype.card (Pl ⊕ h_pl_type) * (4 * o + 22 / σ') := by linarith [distance_triangle_ineq, hAB, hBC]
    _ ≤ _ := by rw [h_complexity_eq]; linarith [h_sum_bound_3]

end spectral_character_approximation.encoding_fiber_decomposition

