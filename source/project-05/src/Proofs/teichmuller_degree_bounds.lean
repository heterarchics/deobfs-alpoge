module
public import Proofs.local_diophantine_auxiliary
public import Proofs.ring_filtration_operations
public import Proofs.local_variable_substitution
public import Proofs.mv_poly_coefficient_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc.field_extension_data
open loc_prop_h entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core

theorem main_degree_bound_result_teichmuller_lift_bounds (symplectic_faithful : global_witt_condition) {γ σ ν η ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) {δ n combined_param infinite_place_coefficient_data k lift_upper_half_plane equiv_via_e6 k' κ m J₀' Q' J₀ Q : ℕ} (hn : 0 < n) (hk : 0 < k) (zero_le_w_mul_d : 𝒜.W.natDegree ≤ δ)
    (h_last_intro_2 : ∀ f i, (𝒜.substitution_preserves_property f i).natDegree ≤ δ) (hermitian_matrix_eq : local_auxiliary_evaluation_property δ n combined_param)
    {D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ} {M N : Option φ → ℕ}
    {b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ}
    (h_analytic_at_6 : ∀ f, local_solvability_property (extend_polynomial_system 𝒜 δ f) (combined_param * infinite_place_coefficient_data) (degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k) (D' f) (N f) (b' f))
    (hF : ∀ g, local_p_adic_auxiliary 𝒜 δ k (combined_param * infinite_place_coefficient_data) (N (some g)) g (D' (some g)) (b' (some g)) lift_upper_half_plane)
    (hI : local_archimedean_auxiliary 𝒜 δ k (N none) (D' none) (b' none) equiv_via_e6) (hk' : 2 * k + 2 * degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k + 2 + lift_upper_half_plane + equiv_via_e6 ≤ k')
    (hS : ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J → (∀ g, Q * negation_vector (c g) ≤ J) → height_bound_algebraic_independence k' Q' J (mv_eval_with_integer_and_ring_vars c X (reduce_b_x D' N)) ∧
      (∀ f w, height_bound_algebraic_independence k' Q' J (mv_eval_with_integer_and_ring_vars c X (reduce_a_x D' N M b' f w))) ∧ ∀ w, height_bound_algebraic_independence k' Q' J (mv_eval_with_integer_and_ring_vars c X (loc_aux_poly_for_sigma D' N M w)))
    (h_extra_32 : core_main_condition σ (local_state_type ν ζ φ δ) (error_correction_log_power_decay_bounds σ φ M) (Option φ) n k' κ m J₀' Q') (hJ₀ : J₀' + 2 * k + 2 * Q' * equiv_via_e6 + 1 ≤ J₀)
    (hQ : 2 * Q' * equiv_via_e6 + 1 ≤ Q) : bounded_model_framework.number_field_auxiliary_condition 𝒜 δ n (δ * (δ + 1) ^ 4 * (combined_param + 1)) infinite_place_coefficient_data k κ m J₀ Q := by
  classical
  let eval_map_3 : Option (Option φ) → error_correction_log_power_decay_bounds σ φ M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ := fun o =>
    o.elim (reduce_a_x D' N M b' none) fun o' => o'.elim (loc_aux_poly_for_sigma D' N M) fun g => reduce_a_x D' N M b' (some g)
  let admissible_data_fn : Option (Option φ) → local_state_type ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  intro J c t matrix_entries_in_subalgebra_galois_analytic_approximation left_kernel_of_one_minus_eps hc minimal_bound_result h_log_height_bound_3 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ h_extra_56 hWs h_weight_bound_3 h_threshold_pos hbv hPs h_product_factorization eval_degree_bound hyv evaluation_degree_bound_weighted_homogeneity_evaluation_integral
    cl_plus_aj_bound group_convolution_form
  replace hS := hS J c left_kernel_of_one_minus_eps hc
  have hJ' := (Nat.cast_le.2 hJ₀).trans left_kernel_of_one_minus_eps
  have hQ' := (Nat.cast_le (α := ℝ)).2 hQ
  push_cast at hJ' hQ'
  generalize (Q : ℝ) = good_bound_structure_approximation_hypotheses_valuation_definiti at hc hyv evaluation_degree_bound_weighted_homogeneity_evaluation_integral hQ'
  have witness_not_subset : (0 : ℝ) ≤ J₀' := Nat.cast_nonneg _
  have h_deriv_ne_zero : (0 : ℝ) ≤ Q' * equiv_via_e6 := by positivity
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have h_q_plus_one_bound : 1 ≤ good_bound_structure_approximation_hypotheses_valuation_definiti := by linarith
  have q_pos_2 : 0 < good_bound_structure_approximation_hypotheses_valuation_definiti := by linarith
  have h_extra_13 : ∀ g, negation_vector (c g) ≤ J := fun g =>
    le_trans (le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) h_q_plus_one_bound) (hc g)
  have h_bound_41 : good_system_conditions 𝒜 δ k J c t L ϑ := ⟨⟨zero_le_w_mul_d, h_last_intro_2⟩, ⟨hJ1, h_extra_13, h_log_height_bound_3⟩, ⟨minimal_bound_result, hD0, hsep⟩, ⟨h_extra_56, hWs, h_weight_bound_3, h_threshold_pos⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w h_bound_41
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      h_product_factorization) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact eval_degree_bound q hq')
  choose main_existence_conjecture_p_adic_valuation_galois_2 h_log_height_4 h_second_5 h_base_change_eq h_ratios using hY
  set h := J / good_bound_structure_approximation_hypotheses_valuation_definiti with hh
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := div_nonneg j_squared_eq_neg_one q_pos_2.le
  obtain ⟨index_pair_type_sieve_bilinear_intersection_axioms, second_component, h_intersection_axiom, obtain_fourth, loc_log_exp_bound_2⟩ := hI J c t L ϑ τ h h_bound_41 height_bound_with_discriminant_height_and_lattice_definitions (fun i => loc_log_exp_bound q_pos_2 (hyv i))
    (fun i => loc_log_exp_bound q_pos_2 (evaluation_degree_bound_weighted_homogeneity_evaluation_integral i))
  let t' : σ ⊕ local_state_type ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim index_pair_type_sieve_bilinear_intersection_axioms main_existence_conjecture_p_adic_valuation_galois_2 s.2))
  have h_t_prime_order_one : t' ∘ sum_map_inl_x = t := by funext l; rcases l with l | l <;> rfl
  have h_delta_poly_bound : ∀ f, mv_eval_with_integer_and_ring_vars c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (loc_log_exp_bound_2 t' h_t_prime_order_one fun _ => rfl).1
    | some g => exact (h_ratios g t' h_t_prime_order_one fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N) ≠ 0 := by
    rw [loc_eval_product_factorization, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (h_delta_poly_bound f)
  have w_pos_4 : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at h_threshold_pos
      simp [eval_mod_p] at h_threshold_pos
    · exact h0
  have degree_le_x : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine h_extra_32 J t' (mv_eval_with_integer_and_ring_vars c X (reduce_b_x D' N)) (fun o w => mv_eval_with_integer_and_ring_vars c X (eval_map_3 o w)) admissible_data_fn
    (fun q => if q ∈ Ps then some (cls q) else none) matrix_entries_in_subalgebra_galois_analytic_approximation ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (h_log_height_bound_3 (.inl l)).trans (mul_le_mul_of_nonneg_right degree_le_x j_squared_eq_neg_one)
    · exact (h_log_height_bound_3 (.inr l)).trans (mul_le_mul_of_nonneg_right degree_le_x j_squared_eq_neg_one)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (second_component v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : equiv_via_e6 ≤ k')) j_squared_eq_neg_one)
    · exact (h_log_height_4 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : lift_upper_half_plane ≤ k')) j_squared_eq_neg_one)
  · exact hS.1
  · rintro (_ | _ | g) w'
    exacts [hS.2.1 none w', hS.2.2 w', hS.2.1 (some g) w']
  · rw [aeval_substitution_lemma_local_variable_substitution]
    exact hden
  · rintro (_ | _ | g)
    · exact h_intersection_axiom
    · exact one_ne_zero
    · exact h_second_5 g
  · intro q w'
    rw [aeval_substitution_lemma_local_variable_substitution, aeval_substitution_lemma_local_variable_substitution]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' (reduce_a_x D' N M b' (some (cls q)) (.inl s)) / mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N))
        rw [loc_ratio_option D' N M b' c t' hu h_delta_poly_bound]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_ratios (cls q) t' h_t_prime_order_one fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' (loc_aux_poly_for_sigma D' N M (.inr (.inl l))) / _)
        rw [loc_ratio_sigma_inl D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' (loc_aux_poly_for_sigma D' N M (.inr (.inr ()))) / _)
        rw [loc_ratio_sigma_inr_inr D' N M c t' hu hden]
        simp
  · have h_val_bound_2 : 2 * ((Q' : ℝ) * equiv_via_e6) ≤ good_bound_structure_approximation_hypotheses_valuation_definiti := by linarith
    have e2 : h * good_bound_structure_approximation_hypotheses_valuation_definiti = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (equiv_via_e6 * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left h_val_bound_2 height_bound_with_discriminant_height_and_lattice_definitions]
    intro w'
    rw [aeval_substitution_lemma_local_variable_substitution, aeval_substitution_lemma_local_variable_substitution]
    have hbound : |((mv_eval_with_integer_and_ring_vars c t' (eval_map_3 none w') / mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N) : ℚ) : ℝ)| ≤ Real.exp (equiv_via_e6 * (h + 1)) := by
      rcases w' with s | l
      · show |((mv_eval_with_integer_and_ring_vars c t' (reduce_a_x D' N M b' none (.inl   s)) / mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N) : ℚ) : ℝ)| ≤ _
        rw [loc_ratio_option D' N M b' c t' hu h_delta_poly_bound]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (loc_log_exp_bound_2 t' h_t_prime_order_one fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((mv_eval_with_integer_and_ring_vars c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((mv_eval_with_integer_and_ring_vars c t' (eval_map_3 none w')      / mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N) : ℚ) : ℝ)| ≤ Real.exp (equiv_via_e6 * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((mv_eval_with_integer_and_ring_vars c t'          (eval_map_3 none w') / mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N) : ℚ) : ℝ)|)
        ≤ Q' * (equiv_via_e6 * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (equiv_via_e6 * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (admissible_data_fn (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (main_existence_conjecture_p_adic_valuation_galois_2 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have log_height_bound : ∀ q ∈ Ps, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (𝒜.evaluate_be_over_D c t ϑ (cls q)) - 1 -
        if 𝒜.holds_scheme_height_bounds (cls q) then ((δ * (δ + 1) ^ 4 * (combined_param + 1) : ℕ) : ℝ) * (infinite_place_coefficient_data + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (main_existence_conjecture_p_adic_valuation_galois_2 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := h_base_change_eq (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (auxiliary_degree_bound_local_embedding_approximation δ (𝒜.holds_scheme_height_bounds (cls q)) : ℝ) * (((combined_param * infinite_place_coefficient_data : ℕ) : ℝ) + 1) ≤
          if 𝒜.holds_scheme_height_bounds (cls q) then ((δ * (δ + 1) ^ 4 * (combined_param + 1) : ℕ) : ℝ) * (infinite_place_coefficient_data + 1) else 0 := by
        unfold auxiliary_degree_bound_local_embedding_approximation
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ combined_param := Nat.cast_nonneg _
          have h_nonneg_expression : (0 : ℝ) ≤ infinite_place_coefficient_data := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd h_nonneg_expression]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum log_height_bound
    have h_norm_pos_4 : 0 < ‖τ (𝒜.evaluate_be_over_D c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have h_decomp_12 : 0 < |(index_pair_type_sieve_bilinear_intersection_axioms (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast h_intersection_axiom)
    have nonvanishing_log_representation : Real.log |(index_pair_type_sieve_bilinear_intersection_axioms (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.evaluate_be_over_D c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero h_norm_pos_4.ne']
      exact Real.log_le_log h_decomp_12 obtain_fourth
    have linear_le_tower : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have transfer_prop_a : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have h_left_kernel_6 : 2 * (k : ℝ) ≤ J := by linarith
    have log_height_division_bound : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left j_squared_eq_neg_one (by positivity) transfer_prop_a
    have half_r_s_eq : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((index_pair_type_sieve_bilinear_intersection_axioms (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right degree_le_x j_squared_eq_neg_one)
  · intro p _ hp h_mem_filter_snd
    obtain ⟨Q₀, R, h_log_height_nonneg_2, h_top_le_preimage, hR⟩ := group_convolution_form p (by omega) h_mem_filter_snd
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] [CharP Ω p]
        (x : tree_truncation_data p (σ ⊕ local_state_type ν ζ φ δ) Ω) (r : tree_truncation_data p (Fin (M f)) Ω), (mv_eval_with_integer_and_ring_vars c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, mv_eval_with_integer_and_ring_vars c x (D' f) ^ N f * r a = mv_eval_with_integer_and_ring_vars c x (b' f a)) →
        ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin (M f) => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((2 * degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (build_triple f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => hermitian_matrix_eq γ σ ν η ζ φ 𝒜 infinite_place_coefficient_data k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn w_pos_4 (fun i => h_last_intro_2 _ i) (h_analytic_at_6 f) minimal_bound_result (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have aeval_gen_zero : ∀ o : Option (Option φ), ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : error_correction_log_power_decay_bounds σ φ M => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k' : ℝ),
        coefficient_identity_mod_p p n (mv_eval_with_integer_and_ring_vars c X (reduce_b_x D' N)) (fun w => mv_eval_with_integer_and_ring_vars c X (eval_map_3 o w)) (admissible_data_fn o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := loc_main_existence_option D' N M b' c symplectic_faithful n hn none Q₀ _ (hprime none)
        exact ⟨R', norm_set_monotone_root_height_bounds_3 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := loc_main_existence_sigma D' N M c symplectic_faithful n hn Q₀ k h_top_le_preimage
        exact ⟨R', norm_set_monotone_root_height_bounds_3 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := loc_main_existence_option D' N M b' c symplectic_faithful n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', norm_set_monotone_root_height_bounds_3 hK1 h1, h2⟩
    choose h_choose_3 witness_pair using aeval_gen_zero
    exact ⟨Q₀, h_choose_3, h_log_height_nonneg_2, norm_set_monotone_root_height_bounds_3 degree_le_x h_top_le_preimage, witness_pair⟩

theorem eval_bound_from_degree {γ ι : Type} [Fintype γ] {F : MvPolynomial (γ ⊕ ι) ℤ} {s g Q T : ℕ} {J : ℝ} {c : γ → ℤ}
    (hF : bounded_model_framework.bounded_height_number_field_structure s F) (hγ : Fintype.card γ ≤ g) (hT : 2 * Q * s * (g + 1) ≤ T) (left_kernel_of_one_minus_eps : T ≤ J)
    (hc : ∀ x, T * negation_vector (c x) ≤ J) : height_bound_algebraic_independence s Q J (mv_eval_with_integer_and_ring_vars c X F) := by
  refine ⟨(eval_total_degree_le c F).trans hF.1, fun a => ?_⟩
  have relative_measure_of_cell_submodule : ∀ x, 0 ≤ negation_vector (c x) := fun x => Real.log_nonneg (le_max_left _ _)
  have S0 : 0 ≤ ∑ x, negation_vector (c x) := Finset.sum_nonneg fun x _ => relative_measure_of_cell_submodule x
  have h₁ : negation_vector ((mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤ s + s * ∑ x, negation_vector (c x) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity))
      ((eval_coeff_bound_with_norm c F a).trans ?_))
    rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun x _ => ?_) (by positivity) (by positivity)
    · rw [← mul_one (s : ℝ), Real.exp_nat_mul]
      exact le_trans (by exact_mod_cast hF.2) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) s)
    · rw [Real.exp_nat_mul, negation_vector, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ (le_max_left _ _) hF.1
  have hT' : (2 * Q * s * (g + 1) : ℝ) ≤ T := by exact_mod_cast hT
  have eisenstein_lambert_series : 0 ≤ J := (Nat.cast_nonneg T).trans left_kernel_of_one_minus_eps
  have h₂ : T * ∑ x, negation_vector (c x) ≤ (g + 1) * J := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ J fun x _ => hc x).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ.trans g.le_succ) eisenstein_lambert_series
  have h₃ : 2 * Q * s * ∑ x, negation_vector (c x) ≤ J := le_of_mul_le_mul_left
    (a := (g : ℝ) + 1) (by linarith [mul_le_mul_of_nonneg_right hT' S0]) (by positivity)
  have h₄ : (0 : ℝ) ≤ Q * s * g := by positivity
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) Q)]

theorem poly_variable_degree_bound {ι : Type} (v : ι) : bounded_model_framework.bounded_height_number_field_structure 1 (X v : MvPolynomial ι ℤ) :=
  ⟨(totalDegree_X v).le, (algebraic_height_bounds_4.mv_polynomial_l1_norm_monomial _ _).trans_le (by norm_num)⟩

theorem rename_preserved {ι ι' : Type} (f : ι → ι') {g G : ℕ} (hG : g ≤ G) {P : MvPolynomial ι ℤ} (h : bounded_model_framework.bounded_height_number_field_structure g P) :
    bounded_model_framework.bounded_height_number_field_structure G (rename f P) := by
  refine (mv_polynomial_total_degree_filter ι').mono ⟨(totalDegree_rename_le f P).trans h.1, le_trans ?_ h.2⟩ hG
  conv_lhs => rw [P.as_sum, map_sum]
  refine (algebraic_height_bounds_4.mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, algebraic_height_bounds_4.mv_polynomial_l1_norm_monomial]

theorem arrangement_component_degree_bound {γ σ ν η ζ φ : Type} {𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ} {δ g G : ℕ} (h : bounded_model_framework.algebraic_structure_bounded_at_level g 𝒜) (hδ : δ ≤ g)
    (hG : g + 1 ≤ G) (f : Option φ) : (extend_polynomial_system 𝒜 δ f).bounded_height_number_field_structure G := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  have up : ∀ {q}, bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework g q → bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G (q.map
      (rename (R := ℤ) (Sum.map (id : γ → γ) (sum_map_inl_x (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact rename_preserved _ (by omega) (hq.2 k)⟩
  have var : ∀ v, bounded_model_framework.bounded_height_number_field_structure G (X v : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) := fun v =>
    (mv_polynomial_total_degree_filter _).mono (poly_variable_degree_bound v) (by omega)
  have new : ∀ v : Fin δ → γ ⊕ (σ ⊕ local_state_type ν ζ φ δ),
      bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G (∑ k : Fin δ, Polynomial.C (X (v k) : MvPolynomial _ ℤ) * Polynomial.X ^ (k : ℕ)) := fun v =>
    ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega), fun k => by
      rw [Polynomial.finset_sum_coeff]
      refine (mv_polynomial_total_degree_filter _).mono ((mv_polynomial_total_degree_filter _).max_coeff_sum_le (a := 1) (c := δ) _ _ (by simp) fun j _ => ?_) (by omega)
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      exacts [poly_variable_degree_bound _, (mv_polynomial_total_degree_filter _).zero_2 1]⟩
  exact ⟨⟨rename_preserved _ (by omega) h1, var _, var _⟩, ⟨up h2, up (h3 _), new _⟩, fun j => up (h4 _ j),
    fun i => ⟨up (h5 _ i), up (reduction_coordinate_height_dichotomy _ i), up (h7 _ i), new _, new _⟩⟩

variable (combined_param : ℕ → ℕ → ℕ) (lift_upper_half_plane equiv_via_e6 ce : ℕ → ℕ)

def degree_param_formula (δ n : ℕ) : ℕ := δ * (δ + 1) ^ 4 * (combined_param δ n + 1)
def auxiliary_count_formula (g : ℕ) : ℕ := combined_param g g * g + degree_formula_local_embedding_approximation (combined_param g g) g g + g + 1
def ceiling_bound_formula (g : ℕ) : ℕ :=
  (g + 1) * ((ce (auxiliary_count_formula combined_param g) + 1) * ce (auxiliary_count_formula combined_param g)) + 2 * ce (auxiliary_count_formula combined_param g) + 2
def composite_step_bound (g : ℕ) : ℕ :=
  2 * auxiliary_count_formula combined_param g + lift_upper_half_plane (auxiliary_count_formula combined_param g) + equiv_via_e6 (auxiliary_count_formula combined_param g) + ceiling_bound_formula combined_param ce g
def bound_k_g_N (g : ℕ) : ℕ :=
  2 * composite_step_bound combined_param lift_upper_half_plane equiv_via_e6 ce g * (g + 1) + (g + 1) * (g * (2 * g) + (g + 2)) + (g + 1) * ce (auxiliary_count_formula combined_param g) + 6 * g + 4

variable {combined_param lift_upper_half_plane equiv_via_e6 ce}

theorem main_bound_existence_teichmuller_lift_bounds (symplectic_faithful : global_witt_condition) (hP : ∀ δ n, local_auxiliary_evaluation_property δ n (combined_param δ n)) (hermitian_matrix_eq : ∀ δ n g, δ ≤ g → n ≤ g → combined_param δ n ≤ combined_param g g)
    (hF : local_p_adic_property_e_family lift_upper_half_plane) (hI : local_archimedean_property_e_family equiv_via_e6) (hC : monic_polynomial_factorization_bound ce) :
    bounded_model_framework.number_field_to_galois_transfer (degree_param_formula combined_param) (bound_k_g_N combined_param lift_upper_half_plane equiv_via_e6 ce) := by
  classical
  intro sum_lo_sq_times geometric_bound_sequence h_intro_var_37 δ n γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 infinite_place_coefficient_data k g m hn hk zero_le_w_mul_d h_last_intro_2 hg hA
  have c1 := hermitian_matrix_eq δ n g (by omega) (by omega)
  have c2 : combined_param δ n * infinite_place_coefficient_data ≤ combined_param g g * g := Nat.mul_le_mul c1 (by omega)
  have matrix_divisibility_implies_subspace_preservation : degree_formula_local_embedding_approximation (combined_param δ n) infinite_place_coefficient_data k ≤ degree_formula_local_embedding_approximation (combined_param g g) g g := by
    unfold degree_formula_local_embedding_approximation
    gcongr <;> omega
  simp only [bounded_model_framework.scaled_bound_bounded_model_framework_2, Function.comp]
  obtain ⟨S, hS⟩ : ∃ S, S = bound_k_g_N combined_param lift_upper_half_plane equiv_via_e6 ce g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = composite_step_bound combined_param lift_upper_half_plane equiv_via_e6 ce g := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ceiling_bound_formula combined_param ce g := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = auxiliary_count_formula combined_param g := ⟨_, rfl⟩
  rw [← hS]
  rw [bound_k_g_N, ← hK, ← hG] at hS
  rw [composite_step_bound, ← hs, ← hG] at hK
  rw [ceiling_bound_formula, ← hG] at hs
  rw [auxiliary_count_formula] at hG
  have poly : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}, bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework g q → bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G q := fun h =>
    ⟨h.1.trans (by omega), fun i => (mv_polynomial_total_degree_filter _).mono (h.2 i) (by omega)⟩
  have hA' : bounded_model_framework.algebraic_structure_bounded_at_level G 𝒜 := ⟨(mv_polynomial_total_degree_filter _).mono hA.1 (by omega), poly hA.2.1, fun f => poly (hA.2.2.1 f),
    fun f i => poly (hA.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.2.1 f i),
    fun f i => poly (hA.2.2.2.2.2.2 f i)⟩
  choose D' M N b' h_analytic_at_6 hM hN hD hb using fun f : Option φ => hC _ η ζ (extend_polynomial_system 𝒜 δ f) (combined_param δ n * infinite_place_coefficient_data) (degree_formula_local_embedding_approximation (combined_param δ n) infinite_place_coefficient_data k) G
    (𝒜.monic.1.map _) (fun i => (𝒜.monic.2 _ i).map _) (by omega) (arrangement_component_degree_bound hA (by omega) (by omega) f)
  have homogeneous_dynamical_system : Fintype.card (Option φ) ≤ g + 1 := by rw [Fintype.card_option]; omega
  have quaternion_lie_algebra_lift : 2 * K + 2 * K * g ≤ 2 * K * (g + 1) := le_of_eq (by ring)
  have h_extra_32 := h_intro_var_37 σ (local_state_type ν ζ φ δ) (error_correction_log_power_decay_bounds σ φ M) (Option φ) n K S m hn (by omega) (by
    have h₁ : ∑ f, M f ≤ (g + 1) * ce G :=
      (Finset.sum_le_card_nsmul _ _ _ fun f _ => hM f).trans (Nat.mul_le_mul_right _ homogeneous_dynamical_system)
    have h₂ : (Fintype.card φ + 1) * (Fintype.card ζ * (2 * δ) + (δ + 2)) ≤ (g + 1) * (g * (2 * g) + (g + 2)) := by
      gcongr <;> omega
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sigma,
      Fintype.card_unit]
    omega)
  generalize geometric_bound_sequence S m = T at h_extra_32 ⊢
  have t1 : T * (2 * equiv_via_e6 G + 1) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have t2 : T * (2 * K * (g + 1)) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hk₂ : 0 < degree_formula_local_embedding_approximation (combined_param δ n) infinite_place_coefficient_data k := Nat.succ_pos _
  refine main_degree_bound_result_teichmuller_lift_bounds symplectic_faithful 𝒜 hn hk zero_le_w_mul_d h_last_intro_2 (hP δ n) h_analytic_at_6
    (fun f => hF γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G f _ _ hA' (by omega) hk₂ (h_analytic_at_6 _))
    (hI γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G _ _ hA' (by omega) hk₂ (h_analytic_at_6 _)) (by omega) (fun J c left_kernel_of_one_minus_eps hc => ?_) h_extra_32
    (by linarith [show 2 * k + 1 ≤ S by omega]) (by linarith [show 1 ≤ S by omega, Nat.zero_le T])
  have from_good : ∀ {a} {F : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ}, (mv_polynomial_total_degree_filter _).F a F → a ≤ K → height_bound_algebraic_independence K T J (mv_eval_with_integer_and_ring_vars c X F) :=
    fun h ha => eval_bound_from_degree ((mv_polynomial_total_degree_filter _).mono h ha) (by omega : Fintype.card γ ≤ g) (by linarith [Nat.zero_le S]) left_kernel_of_one_minus_eps hc
  have prod : ∀ t : Finset (Option φ), (mv_polynomial_total_degree_filter _).F ((g + 1) * ((ce G + 1) * ce G)) (∏ f ∈ t, D' f ^ (N f + 1)) :=
    fun t => (mv_polynomial_total_degree_filter _).finset_prod_x _ _ ((Finset.card_le_univ t).trans homogeneous_dynamical_system) fun f _ =>
      (mv_polynomial_total_degree_filter _).pow (hD f) (Nat.succ_le_succ (hN f))
  have den := (mv_polynomial_total_degree_filter _).mul (poly_variable_degree_bound variable_as_unit) (prod Finset.univ)
  refine ⟨from_good den (by omega), ?_, ?_⟩
  · rintro f (w | w)
    · rw [reduce_a_x, Sum.elim_inl]
      split_ifs
      · exact from_good ((mv_polynomial_total_degree_filter _).mul ((mv_polynomial_total_degree_filter _).mul ((mv_polynomial_total_degree_filter _).mul (poly_variable_degree_bound _) (hb _ _)) (hD _)) (prod _)) (by omega)
      · exact from_good ((mv_polynomial_total_degree_filter _).zero_2 0) K.zero_le
    · exact from_good ((mv_polynomial_total_degree_filter _).zero_2 0) K.zero_le
  · rintro (w | w | w)
    exacts [from_good ((mv_polynomial_total_degree_filter _).zero_2 0) K.zero_le, from_good ((mv_polynomial_total_degree_filter _).mul den (poly_variable_degree_bound _)) (by omega),
      from_good (prod _) (by omega)]

end bounded_height_framework.height_bound_implications.Loc.field_extension_data
