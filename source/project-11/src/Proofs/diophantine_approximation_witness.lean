import Proofs.triple_exponential_bound

noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds

open Classical in
def main_approximation_property_multivariate_polynomial_homogeneous {A : adelic_structure} (d : entropy_structure A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
  ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' →
      probabilistic_independence_bounds.hi_embedding ((Real.log J)⁻¹ ^ 2) l ≤ probabilistic_independence_bounds.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').variance_and_distance_property ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : product_finite_type → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J →
        probabilistic_independence_bounds.distribution_approximation J z L →
        ∃ (y : A.M.F) (option_condition : Finset ℕ), A.finite_step_range_condition y ∧ y.step_mean = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * probabilistic_independence_bounds.lo ((Real.log J)⁻¹ ^ 2) l *
            probabilistic_independence_bounds.eval_option_pl_u ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (option_condition.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ option_condition → ∀ (E : product_finite_type → ZMod ((p : ℕ) ^ n)) (I : Finset pair_index_type_entropy_decomposition_determinant),
            uniform_random_variable E → tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker E) I → tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker L) I →
            probabilistic_independence_bounds.approx_probability I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.res_functorial_map p y)
                ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem witness_data_multivariate_polynomial_homogeneous.existence_of_scaled_witness {A : adelic_structure} (d : entropy_structure A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ)
    (hd : d.good_curve_structure c₀) (left_kernel_of_one_minus_eps : growth_conditions n b C c₀ J (Real.log J))
    (hL : main_approximation_property_multivariate_polynomial_homogeneous d (fun p _ _ _ 𝒥 => module_map_teichmuller.approximation_bound_property_module_map_teichmuller (p := p) 𝒥) n 10 2 b C J) :
    ∃ W : witness_data_multivariate_polynomial_homogeneous d n, W.scale = J ∧ W.witness_degree = b ∧ W.nat_degree = C ∧
      W.degree_bound_formula_smooth_frame_approximation_height_bounds = c₀ := by
  classical
  have ht : (20 : ℝ) ≤ Real.log J :=
    (le_add_of_nonneg_left (by positivity)).trans left_kernel_of_one_minus_eps.growth_bound.2.1
  have hb : 2 ≤ b := le_trans (by norm_num) left_kernel_of_one_minus_eps.b_lower_bound
  obtain ⟨hη, eta_bound⟩ := inv_sq_bounds (by linarith : (3 : ℝ) ≤ Real.log J)
  have hθ : (1 : ℝ) / 2 < 1 := by norm_num
  have h_log_sq_bound : 3 * inv_sq J < 1 - 1 / 2 := by
    have : inv_sq J ≤ 1 / 400 := by
      rw [inv_sq, inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hpos : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := sequence_finset (1 / 2) (inv_sq J) (Real.log J ^ b)
  have mem := finset_element_bounds le_rfl hθ hη eta_bound hpos
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hpos).trans_le (mem l hl).1
  obtain ⟨𝒥, jacket_instance, lifts⟩ := hL Λ (fun l hl => ⟨(mem l hl).1,
    (le_mul_of_one_le_right (pos l hl).le (by linarith)).trans (mem l hl).2⟩)
    (set_elements_strictly_increasing le_rfl hη eta_bound hpos)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith [left_kernel_of_one_minus_eps.j_lower_bound_2]) (by norm_num)
    nlinarith [left_kernel_of_one_minus_eps.h_growth_bound_4, left_kernel_of_one_minus_eps.j_lower_bound_2]
  choose ζ' coproduct_filter_object using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_approx_congruence_approximation_sandwich_bounds_2 (jacket_instance P h.1 h.2).2 hη.le (theta_eta_set_nonempty le_rfl hθ hη eta_bound hpos h_log_sq_bound)
      (theta_eta_set_subset le_rfl hθ hη eta_bound low (high.trans h.1)) (theta_eta_set_card_bound le_rfl hθ hη eta_bound)
      (lam := nat_ceil_pow b J) fun l hl => (mem l hl).2.trans le_nat_ceil_pow
  let ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then pairing_map (𝒥 P h.1 h.2) else fun _ _ => 0
  let ξ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have good_set_exists : good_set_existence d b C J Λ ζ := by
    refine ⟨by linarith, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
      (set_cardinality_bound le_rfl hθ hη eta_bound).trans_eq ?_, 𝒥, fun P h h' => ⟨(jacket_instance P h h').1, ?_⟩, lifts⟩
    · rw [inv_sq, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩
  refine ⟨⟨b, C, c₀, J, hd, left_kernel_of_one_minus_eps, ζ, ξ, good_set_exists, fun P h h' => ?_⟩, rfl, rfl, rfl, rfl⟩
  exact (coproduct_filter_object P ⟨h, h'⟩).congr (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)
    (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)

end multivariate_polynomial_homogeneous
