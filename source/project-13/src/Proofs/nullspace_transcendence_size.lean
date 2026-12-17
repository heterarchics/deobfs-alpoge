import Proofs.filtration_submodule_def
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

theorem null_step_recurrence (p : ℕ) [Fact p.Prime] (r : tree_lift_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) (j : ℕ) :
    null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r τ γ U (j + 1) =
        null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r τ γ U j ⊔ filtration_submodule_def p n k r τ γ U j :=
  rfl

theorem nullspace_nonvanishing_witness (p : ℕ) [Fact p.Prime] (r : tree_lift_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) (w : tree_lift_data p ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    ∀ (j : ℕ) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n), F ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r τ γ U j →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ filtration_submodule_def p n k r τ γ U i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, kernel_nonzero => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (kernel_nonzero (by rw [h0, map_zero])).elim
  | j + 1, F, hF, kernel_nonzero => by
    rw [null_step_recurrence] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases corollary_Q : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact kernel_nonzero (by rw [map_add, h, corollary_Q, add_zero])
      obtain ⟨i, hi, G, hG, h_min_spec⟩ := nullspace_nonvanishing_witness p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, h_min_spec⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, corollary_Q⟩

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

theorem monotone_hilbert_nullstellensatz_core {k s i j : ℕ} (hij : i ≤ j) : growth_factor_expr k s i ≤ growth_factor_expr k s j := by
  unfold growth_factor_expr
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (geometric_decay_term_nonneg k s 1) (nonneg_transcendence_size_parameter_3 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * inverse_twelve_k_sq k) :=
      div_nonneg (sq_nonneg _) (by have := nonneg_transcendence_size_parameter_3 k; positivity)
  linarith

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem at_last_is_univ_hilbert_nullstellensatz_core (hs : 0 < s) : prefix_filter_set (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) =
    Finset.univ := by
  ext l
  simp only [prefix_filter_set, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | twisted_determinant | valuation_ratio_of_bases | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := valuation_ratio_of_bases.1.isLt; simp only; omega)
  · trivial

theorem card_bound_hilbert_nullstellensatz_core (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) ≤
        (4 * k ^ 2 + 2 * k + 1) * k := by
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

theorem finrank_positive_hilbert_nullstellensatz_core {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) ∈ filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N := by
    rw [mem_open_sublevel_iff]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [degree_2] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem membership_transfer_to {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : computable_with_exp_bound K dep}
    (hR : R ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 (θ * N)) :
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (μ * N) ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (μ * N) := by
  have h_theta_mu : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_closed_sublevel_iff]
    intro a ha
    have h1 : degree_2 p (indicator_function_graded_ideal_witt_constructions T) a ≤ degree_2 p 1 a :=
      weighted_sum_monotone_in_weights (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> simp) a
    linarith [(mem_open_sublevel_iff.1 hR) a ha]
  · rw [mem_closed_sublevel_iff]
    intro a ha
    linarith [(mem_open_sublevel_iff.1 hR) a ha]
end count

end bounded_height_framework.hilbert_nullstellensatz_core
