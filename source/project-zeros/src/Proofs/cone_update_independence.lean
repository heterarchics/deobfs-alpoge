module

public import Proofs.cone_error_bound_2
public import Proofs.cone_decomposition_validity
public import Proofs.cone_entropy_shift_identity
import Proofs.cone_entropy_inequality
import Proofs.gaussian_factor_summation
import Proofs.event_probability_bounds
import Proofs.good_regime_eventual_bounds
import Proofs.product_distance_decomposition_2

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations cone_correction_entropy_inequality

section valuation_linear_combination_transcendence

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ}

private theorem cone_update_identity {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → product_finite_type → ZMod (p ^ n)) (i j : σ) (s : ℤ) :
    cone_construction_additive_combinatorics_sieve S n b E i j s =
      Cone.cone_module_from_family S n b (fun ω => Function.update (fun α => E α ω) i (E i ω + (s : ZMod (p ^ n)) * E j ω)) := by
  unfold cone_construction_additive_combinatorics_sieve update_add_multiple_additive_combinatorics_sieve
  congr 1
  funext ω α
  by_cases h : α = i
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem independence_add_right {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    uniform_random_variable fun ω => Function.update (fun α => E α ω) i (E i ω + c * E j ω) := by
  have h := entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition.independence_via_updated_family hE hij 1 c
  convert h using 2 with ω
  funext α
  by_cases h' : α = i
  · subst h'; simp
  · simp [Function.update_of_ne h']

private theorem double_update_sum_decomposition {ι X : Type} [Fintype ι] [DecidableEq ι] (f : ι → X) {i j : ι} (hij : i ≠ j)
    (u v : X) (g : X → ℝ) :
    ∑ β, g (Function.update (Function.update f i u) j v β) =
      ∑ β, g (f β) + (g u - g (f i)) + (g v - g (f j)) := by
  have h : ∀ β, g (Function.update (Function.update f i u) j v β) =
      g (f β) + (if β = i then g u - g (f i) else 0) + (if β = j then g v - g (f j) else 0) := by
    intro β
    by_cases hj : β = j
    · subst hj; simp [Ne.symm hij]
    · by_cases hi : β = i
      · subst hi; simp [hj]
      · simp [hi, hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

end valuation_linear_combination_transcendence

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T homogeneous_approximation lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem main_theorem_with_constraints (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ homogeneous_approximation)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ homogeneous_approximation)
    (E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod (p ^ n)) (hE : uniform_random_variable fun ω α => E α ω) :
    let x := cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j))
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, norm_from_origin (x s) ^ 2 = cone_sum_additive_combinatorics_sieve_2 p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * cone_sum_additive_combinatorics_sieve_2 p n b - 2 * N.card * sum_range_truncated_energy p n (b none) (b (some (.inr j))) ≤
      norm_from_origin (fibonacci_map_zmod_p p N (one_point_elim_weight x) r) ^ 2) ∧
    ∀ s : ℤ, dist (fibonacci_map_zmod_p p N (one_point_elim_weight x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * homogeneous_approximation * T := by
  intro x
  have kernel_nonzero_2 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, x s = Cone.cone_module_from_family S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := fun s => cone_update_identity S b E _ _ s
  have hU : ∀ c : ZMod (p ^ n), uniform_random_variable fun ω =>
      Function.update (fun α => E α ω) none (E none ω + c * E (some (.inr j)) ω) := independence_add_right hE kernel_nonzero_2
  have hper : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s' := by
    intro s s' h
    obtain ⟨t, ht⟩ := h.dvd
    have hs' : s' = s + p * t := by linarith
    rw [hxs, hxs, ← Cone.invariant_under_update S hb kernel_nonzero_2 1 (fun m μ _ => by simpa using (hint m μ).2) 1
      (t : ZMod (p ^ n)) (hU _)]
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self, Function.update_of_ne kernel_nonzero_2.symm]
    rw [hs']
    simp only [Fin.isValue, Fin.val_one, pow_one]
    push_cast
    ring_nf
  have transition_matrix_existence : 0 < N.card := by omega
  have hne' : some (.inr j) ≠ (none : Option (σ₀ ⊕ σ₁)) := kernel_nonzero_2.symm
  have hac : ∀ i, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (sieve_nonzero_cond m μ h0).2
  have n_sum_formula : ∀ v ∈ N, v ≠ OnePoint.infty := fun v boolean_component_weight h => infty_not_in_good_set (h ▸ boolean_component_weight)
  have one_point_weighted_sum_probabilistic_independence_bounds : Indep (fun ω α => E α ω) (fun _ : product_finite_type => ()) := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.indep_trivial hE.1
  have hy : ∀ v ∈ N, stabilizer_of_coloring (fun _ : product_finite_type => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _
  have hL : ∀ r, fibonacci_map_zmod_p p N (one_point_elim_weight x) r = fibonacci_map_zmod_p p N (fun v => Cone.cone_module_from_family S n b (fun ω => Function.update
      (fun α => E α ω) none (one_point_linear_combo (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
        (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.sum_congr_fun N r fun v boolean_component_weight => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd boolean_component_weight infty_not_in_good_set
    | coe w =>
      rw [entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right]
      show x (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.cone_correction_term N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t) with hA'
  have h_separation_2 : ∀ w : ZMod p, fibonacci_map_zmod_p p N (one_point_elim_weight x) w = (N.card : ℝ≥0) • Cone.cone_module_from_family S n A' (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + ((w.val : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro w
    rw [hL]
    refine (Cone.cone_main_convolution_average_identity S hW hb kernel_nonzero_2 hac hk hd n_sum_formula hE one_point_weighted_sum_probabilistic_independence_bounds hy w).trans ?_
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.vanishing_of_constant_function, entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right]
    simp only [Int.cast_natCast]
    rfl
  have h_k_pos : (0 : ℝ) < N.card := by exact_mod_cast transition_matrix_existence
  have nonvanishing_log_representation : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine ⟨hper, fun s => ?_, fun r => ?_, fun s => ?_⟩
  · rw [hxs, ← entropy_decomposition_determinant.normed_smul_metric_space.norm_sq_eq_sq_norm, Cone.transform_inner_product_formula S hb hb (hU _)]
    rfl
  · rw [entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.sum_indep_of_second_arg N r ((0 : ZMod p) : OnePoint (ZMod p)), hL]
    refine le_of_le_of_eq ?_ (Cone.cone_main_convolution_second_moment S hW hb kernel_nonzero_2 hac hk hd n_sum_formula hE one_point_weighted_sum_probabilistic_independence_bounds hy 0).symm
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.vanishing_of_constant_function]
    have h0 : norm_from_origin (0 : W.M.F) = 0 := by simp [norm_from_origin]
    have hs := double_update_sum_decomposition b kernel_nonzero_2 (b none - t) (b (some (.inr j)) + t) (fun a => Cone.cross_sum_p_adic p n a a)
    rw [h0, hs]
    have hg := cone_entropy_inequality (p := p) (n := n) hW transition_matrix_existence hlo (hb none) (hb _) (fun m μ => hint m μ) sieve_nonzero_cond
    have h2 : (N.card : ℝ) ^ 2 * (2 / N.card * sum_range_truncated_energy p n (b none) (b (some (.inr j)))) =
        2 * N.card * sum_range_truncated_energy p n (b none) (b (some (.inr j))) := by
      field_simp
    unfold cone_sum_additive_combinatorics_sieve_2
    nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (N.card : ℝ))]
  · have complex_sign_to_zmod2 : s ≡ (((s : ZMod p).val : ℕ) : ℤ) [ZMOD p] := by
      rw [ZMod.val_intCast]
      exact (Int.mod_modEq s p).symm
    rw [hper s _ complex_sign_to_zmod2, h_separation_2, hxs, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_natCast]
    have hst := cone_splitting_preserves transition_matrix_existence hlo hlh (hb none) (hb _) (fun m μ => hint m μ) sieve_nonzero_cond
    have hA : ∀ β, decreasing_truncated_sequence_prop n (A' β) := by
      intro β
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simpa [A'] using hst.2
      · by_cases hβ' : β = none
        · subst hβ'
          simpa [A', Function.update_of_ne kernel_nonzero_2] using hst.1
        · simpa [A', Function.update_of_ne hβ, Function.update_of_ne hβ'] using hb β
    have existence_special_eigenvector : ∀ β m μ, |(A' β m μ : ℝ) - b β m μ| ≤ hi / N.card := by
      intro β m μ
      obtain ⟨h1, h2, -⟩ := cone_correction_pointwise_bounds (a := b none) (c := b (some (.inr j))) transition_matrix_existence hlo hlh sieve_nonzero_cond m μ
      have hc0 := (b (some (.inr j)) m μ).coe_nonneg
      have height_of_finite_family_nonneg := (t m μ).coe_nonneg
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simp only [A', Function.update_self, Pi.add_apply, NNReal.coe_add, add_sub_cancel_left]
        rw [abs_of_nonneg height_of_finite_family_nonneg]
        exact h2
      · by_cases hβ' : β = none
        · subst hβ'
          have hle : t m μ ≤ b none m μ := by
            rw [← NNReal.coe_le_coe]
            linarith
          simp only [A', Function.update_of_ne kernel_nonzero_2, Function.update_self, Pi.sub_apply,
            NNReal.coe_sub hle, sub_sub_cancel_left, abs_neg]
          rw [abs_of_nonneg height_of_finite_family_nonneg]
          exact h2
        · simp only [A', Function.update_of_ne hβ, Function.update_of_ne hβ', sub_self, abs_zero]
          exact div_nonneg (hlo.le.trans hlh) h_k_pos.le
    have hsum : ∑ β, Cone.defect_log p n (A' β) (b β) ≤
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p)) := by
      calc ∑ β, Cone.defect_log p n (A' β) (b β) ≤ ∑ _β : Option (σ₀ ⊕ σ₁), n * ((hi / N.card) ^ 2 * Real.log p) :=
            Finset.sum_le_sum fun β _ => bound_by_measure (existence_special_eigenvector β)
        _ = _ := by simp
    have key := (Cone.transform_distance_formula_cone_evaluation_decomposition S hA hb (hU ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)))).le.trans hsum
    set X := dist (Cone.cone_module_from_family S n A' (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)))
      (Cone.cone_module_from_family S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω))) with hX
    have h_log_height_nonneg_4 : 0 ≤ X := dist_nonneg
    have h_approx_nonneg : 0 ≤ homogeneous_approximation := by linarith
    have e : (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) =
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := by
      field_simp
    have h_hi_sq_le : hi ^ 2 ≤ homogeneous_approximation ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
    have hsq : ((N.card : ℝ) * X) ^ 2 ≤ (T * homogeneous_approximation) ^ 2 := by
      calc ((N.card : ℝ) * X) ^ 2 = (N.card : ℝ) ^ 2 * X ^ 2 := by ring
        _ ≤ (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := e
        _ ≤ T * T * homogeneous_approximation ^ 2 :=
          mul_le_mul (mul_le_mul hcard hn (by positivity) (by linarith)) h_hi_sq_le (sq_nonneg _) (by positivity)
        _ = (T * homogeneous_approximation) ^ 2 := by ring
    have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    nlinarith

end additive_combinatorics_sieve
