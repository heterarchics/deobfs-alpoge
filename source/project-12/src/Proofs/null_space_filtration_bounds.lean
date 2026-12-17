import Proofs.assignment_weight_existence
import Proofs.graded_ideal_witt_constructions
import Proofs.witt_vector_evaluation
import Proofs.finsupp_weight_bounds
import Proofs.witt_vector_variables

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem null_space_step_recurrence (p : ℕ) [Fact p.Prime] (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) (j : ℕ) :
    null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r τ γ U (j + 1) = null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r τ γ U j ⊔ submodule_intersection_condition p n k r τ γ U j :=
  rfl

theorem evaluation_nonzero_witness_exists (p : ℕ) [Fact p.Prime] (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) (w : main_hypothesis_structure_valuation_geometric_conditions_2 p ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    ∀ (j : ℕ) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n), F ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r τ γ U j →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submodule_intersection_condition p n k r τ γ U i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, kernel_nonzero_3 => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (kernel_nonzero_3 (by rw [h0, map_zero])).elim
  | j + 1, F, hF, kernel_nonzero_3 => by
    rw [null_space_step_recurrence] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases corollary_Q : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact kernel_nonzero_3 (by rw [map_add, h, corollary_Q, add_zero])
      obtain ⟨i, hi, G, hG, h_min_spec⟩ := evaluation_nonzero_witness_exists p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, h_min_spec⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, corollary_Q⟩

theorem evaluation_congruence_reduction (p : ℕ) [Fact p.Prime] (y : diagram_energy_bounds ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y) (pair_shift (κ := κ) (φ := φ) (s := s) p n F) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) F := by
  unfold pair_shift ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := truncate_teichmuller_congr (p := p) (S := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 ht v.1.2 v.2

private theorem index_bound_by_n (hn : 0 < n) (l : diagram_energy_bounds ι κ φ s) : node_weight_hilbert_nullstellensatz_core ι κ φ n s l ≤ n := by
  rcases l with m | c | wronskian_like_quotient | def_valuation_family_main_theorem_8 | u
  all_goals first | exact le_rfl | exact hn

end chain

section constants
private theorem geometric_decay_term_nonneg (k s j : ℕ) : 0 ≤ geometric_decay_term_power_sum_bounds k s j := by
  unfold geometric_decay_term_power_sum_bounds k_sq_plus_k_hilbert_nullstellensatz_core inverse_twelve_k_sq
  split_ifs
  · exact le_rfl
  · positivity

theorem nonneg_transcendence_size_parameter_3 (k : ℕ) : 0 ≤ inverse_twelve_k_sq k := by
  unfold inverse_twelve_k_sq; positivity

theorem le_transcendence_size_parameter_3 {k s : ℕ} (hθ : 0 < base_scale_factor k s) (j : ℕ) : base_scale_factor k s ≤ linear_weighted_base k s j := by
  unfold linear_weighted_base
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem le_transcendence_size_parameter_4 (k s j : ℕ) : base_scale_factor k s ≤ accumulated_bound k s j := by
  unfold accumulated_bound
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => geometric_decay_term_nonneg k s i))
  unfold k_sq_plus_k_hilbert_nullstellensatz_core; positivity

theorem monotone_in_index_transcendence_size_parameter {k s i j : ℕ} (hij : i ≤ j) : growth_factor_expr k s i ≤ growth_factor_expr k s j := by
  unfold growth_factor_expr
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (geometric_decay_term_nonneg k s 1) (nonneg_transcendence_size_parameter_3 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * inverse_twelve_k_sq k) := div_nonneg (sq_nonneg _) (by have := nonneg_transcendence_size_parameter_3 k; positivity)
  linarith

private theorem positivity_hilbert_nullstellensatz_core (k : ℕ) : (0 : ℝ) < tower_height k := by
  unfold tower_height; positivity
end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem at_last_is_univ_transcendence_size_parameter (hs : 0 < s) : prefix_filter_set (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [prefix_filter_set, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | wronskian_like_quotient | def_valuation_family_main_theorem_8 | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := def_valuation_family_main_theorem_8.1.isLt; simp only; omega)
  · trivial


theorem card_bound_of (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) ≃ Σ l, Fin (node_weight_hilbert_nullstellensatz_core ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, node_weight_hilbert_nullstellensatz_core, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem finrank_positive_for_prime_module {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) ∈ filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N := by
    rw [mem_open_sublevel_iff]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [dual_vector_sum_formula] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem membership_in_two_filtered_sets {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : computable_with_exp_bound K dep} (hR : R ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 (θ * N)) :
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (μ * N) ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (μ * N) := by
  have h_theta_mu : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_closed_sublevel_iff]
    intro a ha
    have h1 : dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions T) a ≤ dual_vector_sum_formula p 1 a :=
      weighted_sum_monotone_in_weights (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> simp) a
    linarith [(mem_open_sublevel_iff.1 hR) a ha]
  · rw [mem_closed_sublevel_iff]
    intro a ha
    linarith [(mem_open_sublevel_iff.1 hR) a ha]
end count

section existence_of_eighth_root_solution
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem congruence_mod_powers_of_prime (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ)
    (hc : approx_mod_integer p n y' (four_tuple_map (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ prefix_filter_set κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ n s l] := by
  intro l hl
  have key : four_tuple_map (s := s) (k := k) n z ρ u (.inr (.inl i)) l = four_tuple_map (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | wronskian_like_quotient | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [prefix_filter_set, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [four_tuple_map, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (index_bound_by_n hn l)) h

theorem combined_framework_conclusion_hilbert_nullstellensatz_core : main_implication_chain_hilbert_nullstellensatz_core := by
  intro h1 h_aeval_invariance h1f h2 h_sub_ne_zero eval_sum_result hd_one_one ι κ φ _ _ _ n s k hι hκ hφ quadratic_form_real_part_nonnegativity hnk hsk z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    h_scaled_bound_5 hcong factorial_smul_divided_power sieve_nonzero_cond h_rules_length_le h_good_regime F hF
  by_contra kernel_nonzero_3
  obtain ⟨i, hi, G, hG, h_min_spec⟩ := evaluation_nonzero_witness_exists p _ τ γ _ _ s F hF kernel_nonzero_3
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  obtain ⟨h_theta_bound_5, hθ, -, h_theta_bound_4, -, h_theta_bound_3, -⟩ := hd_one_one k s hk hsk
  have h_pos_n : 0 < N := lt_of_lt_of_le (positivity_hilbert_nullstellensatz_core k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have ik_le_jk_plus_lk : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have quad_form_nonneg := h_sub_ne_zero ι κ φ n s k hι hκ hφ quadratic_form_real_part_nonnegativity hnk hsk z ρ u g τ γ x p N y' h_good_regime (fun c => (hρ c).1) hu hp hN h_scaled_bound_5
    hcong i' (fun _ => G) (fun _ => hG)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y' (.inr (.inl L))))
      (∏ _a : Fin (floor_scaled_decay k s (i' + 1) N), pair_shift (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [evaluation_congruence_reduction p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_min_spec
  have hE := h_aeval_invariance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (.inr (.inl L)) (base_scale_factor k s) (rule_kernel_hilbert_nullstellensatz_core κ n x i')
    (∏ _a : Fin (floor_scaled_decay k s (i' + 1) N), pair_shift (κ := κ) (φ := φ) (s := s) p n G) homogeneous_form_eval_diophantine_approximation_main_2 hθ
    (fun R hR => quad_form_nonneg R
      (membership_in_two_filtered_sets p _ (prefix_filter_set (ι := ι) (φ := φ) κ i') h_pos_n.le (le_transcendence_size_parameter_3 hθ _) hR).1
      (membership_in_two_filtered_sets p _ (prefix_filter_set (ι := ι) (φ := φ) κ i') h_pos_n.le (le_transcendence_size_parameter_4 k s _) hR).2)
  have hL : (boolean_formula.atom (move_type.t (.inr (.inl L)) Finset.univ (base_scale_factor k s)) :
      boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k)))) = atom_construction_hilbert_nullstellensatz_core_2 κ n L := by
    simp only [atom_construction_hilbert_nullstellensatz_core_2, L, at_last_is_univ_transcendence_size_parameter hs]
  rw [hL] at hE
  have h_main_result_2 := eval_sum_result h1 h1f h2 hd_one_one ι κ φ n s k hι hκ hφ quadratic_form_real_part_nonnegativity hnk hsk z ρ u x p N y' dp dq hρ hu hp hN h_scaled_bound_5 hcong
    factorial_smul_divided_power sieve_nonzero_cond h_rules_length_le i'
  have h_submodule_le : submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i') ≤ submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n L) := by
    have hsub : prefix_filter_set (ι := ι) (φ := φ) κ i' ⊆ prefix_filter_set (ι := ι) (φ := φ) κ L := by
      rw [show prefix_filter_set (ι := ι) (φ := φ) κ L = Finset.univ from at_last_is_univ_transcendence_size_parameter hs]; exact Finset.subset_univ _
    have h1f_applied := h1f p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (prefix_filter_set (ι := ι) (φ := φ) κ i') (prefix_filter_set (ι := ι) (φ := φ) κ L)
      (base_scale_factor k s * N) (congruence_mod_powers_of_prime p quadratic_form_real_part_nonnegativity z ρ u y' hcong i' L ik_le_jk_plus_lk) hsub
    exact fun Q hQ => h1f_applied hQ
  have spectrum_map_comp := h1 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n L) (atom_construction_hilbert_nullstellensatz_core_2 κ n i') (rule_kernel_hilbert_nullstellensatz_core κ n x i')
  have house_zero_eq_zero_house_function_and_theta_polynomials := spectrum_map_comp.2.2.2.2.1 h_submodule_le
  have distance_triangle_ineq := spectrum_map_comp.2.2.2.2.2.1
  have hcard := card_bound_of (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h_theta_bound_3)).trans hN
  have hR := finrank_scaling_inequality (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hθ h_pos_n hb
  have hD := finrank_positive_for_prime_module p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) h_pos_n
  have ideal_restriction_norm_bound : (base_scale_factor k s / 2) ^ Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) ≤
      (Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weight_lt_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (base_scale_factor k s * N)) : ℝ) /
        Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have h_theta_le_bound : base_scale_factor k s / 2 ≤ 1 := by linarith [le_transcendence_size_parameter_4 k s 0]
  have house_pow_le_pow_house : (base_scale_factor k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ≤ (base_scale_factor k s / 2) ^ Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) :=
    pow_le_pow_of_le_one (by positivity) h_theta_le_bound hcard
  have h_ih_result_2 : growth_factor_expr k s (i' : ℕ) / (tower_height k : ℝ) ≤ growth_factor_expr k s s / (tower_height k : ℝ) :=
    div_le_div_of_nonneg_right (monotone_in_index_transcendence_size_parameter (by simp only [i']; omega)) (positivity_hilbert_nullstellensatz_core k).le
  linarith
end existence_of_eighth_root_solution

end bounded_height_framework.hilbert_nullstellensatz_core
