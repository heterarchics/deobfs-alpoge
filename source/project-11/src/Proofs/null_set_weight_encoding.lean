import Proofs.weighted_solution_construction
import Proofs.graded_ideal_witt_constructions
import Proofs.witt_vector_evaluation_3
import Proofs.finsupp_weight_bounds
import Proofs.witt_vector_variables

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open bounded_height_framework bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

variable [size_parameter_class]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

private theorem null_set_succ_decomposition (p : ℕ) [Fact p.Prime] (r : witt_vector_family p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) (j : ℕ) :
    null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r τ γ U (j + 1) = null p
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r τ γ U j ⊔ tower_double_exp_bound.submodule_intersection_construction_recursive_bound_estimates p n k r τ γ U j :=
  rfl

theorem null_set_nonvanishing_witness (p : ℕ) [Fact p.Prime] (r : witt_vector_family p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) (w : witt_vector_family p ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    ∀ (j : ℕ) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n), F ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r τ γ U j →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ tower_double_exp_bound.submodule_intersection_construction_recursive_bound_estimates p n k r τ γ U i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, kernel_nonzero => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (kernel_nonzero (by rw [h0, map_zero])).elim
  | j + 1, F, hF, kernel_nonzero => by
    rw [null_set_succ_decomposition] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases corollary_Q : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact kernel_nonzero (by rw [map_add, h, corollary_Q, add_zero])
      obtain ⟨i, hi, G, hG, h_min_spec⟩ := null_set_nonvanishing_witness p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, h_min_spec⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, corollary_Q⟩

theorem evaluation_congruence_transfer (p : ℕ) [Fact p.Prime] (y : tower_double_exp_bound.entropy_method_data ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (tower_double_exp_bound.color_assignment ι κ φ n s) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y)
        (tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s :=
        s) p n F) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) F := by
  unfold tower_double_exp_bound.algebra_equiv_rename_constant_color ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := truncate_teichmuller_congr (p := p) (S := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 ht v.1.2 v.2

end chain

section constants
private theorem nonneg_combinatorial_weight_encoding (k s j : ℕ) : 0 ≤ tower_double_exp_bound.geometric_term k s j := by
  unfold tower_double_exp_bound.geometric_term tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates tower_double_exp_bound.inv_twelve_k_sq
  split_ifs
  · exact le_rfl
  · positivity

theorem le_combinatorial_weight_encoding_2 {k s : ℕ} (hθ : 0 < tower_double_exp_bound.base_weight k s) (j : ℕ) : tower_double_exp_bound.base_weight k s ≤
    tower_double_exp_bound.scaled_weight_recursive_bound_estimates k s j := by
  unfold tower_double_exp_bound.scaled_weight_recursive_bound_estimates
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem le_combinatorial_weight_encoding_3 (k s j : ℕ) : tower_double_exp_bound.base_weight k s ≤ tower_double_exp_bound.partial_sum_bound_recursive_bound_estimates_2 k s j := by
  unfold tower_double_exp_bound.partial_sum_bound_recursive_bound_estimates_2
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => nonneg_combinatorial_weight_encoding k s i))
  unfold tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates; positivity

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem membership_in_sets {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : computable_with_exp_bound K dep} (hR : R ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1
        (θ * N)) :
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (μ * N) ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (μ * N) := by
  have h_theta_mu : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_closed_sublevel_iff]
    intro a ha
    have h1 : field_extension_degree p (indicator_function_graded_ideal_witt_constructions T) a ≤ field_extension_degree p 1 a :=
      weighted_sum_monotone_in_weights (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> simp) a
    linarith [(mem_open_sublevel_iff.1 hR) a ha]
  · rw [mem_closed_sublevel_iff]
    intro a ha
    linarith [(mem_open_sublevel_iff.1 hR) a ha]
end count

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
