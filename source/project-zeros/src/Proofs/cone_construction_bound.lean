module
public import Proofs.cone_update_independence
import Proofs.cone_distance_bound_5
import Proofs.cone_module_reindexing

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T homogeneous_approximation : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace index_reindexing_bounds

def option_equiv_index_type {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit) ≃ I where
  toFun
    | none => i
    | some (.inl x) => x.1
    | some (.inr _) => j
  invFun x := if h : x = i then none else if h' : x = j then some (.inr ()) else some (.inl ⟨x, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨x, hx1, hx2⟩ | ⟨⟩))
    · simp
    · simp [hx1, hx2]
    · simp [Ne.symm hij]
  right_inv := by
    intro x
    by_cases h : x = i
    · subst h; simp
    · by_cases h' : x = j
      · subst h'; simp [h]
      · simp [h, h']

theorem reindex_preserves_pair_property {κ I Γ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype Γ] (f : κ ≃ I) {E : I → product_finite_type → Γ}
    (hE : uniform_random_variable fun ω α => E α ω) : uniform_random_variable fun ω α => E (f α) ω := by
  let g : (I → Γ) ≃ (κ → Γ) :=
    { toFun := fun h α => h (f α)
      invFun := fun h k => h (f.symm k)
      left_inv := fun h => by funext k; simp
      right_inv := fun h => by funext α; simp }
  exact independent_family_measure.indep_equiv_map hE g

theorem equals_function_update {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → product_finite_type → ZMod m) (i j : σ) (c : ZMod m)
    (k : σ) (ω : product_finite_type) :
    update_add_multiple_additive_combinatorics_sieve E i j c k ω = Function.update (fun α => E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i
  · subst h; simp [update_add_multiple_additive_combinatorics_sieve]
  · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne h]

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) {i j : I}

theorem via_option_equiv (hij : i ≠ j) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (E : I → product_finite_type → ZMod (p ^ n))
    (hE : uniform_random_variable fun ω α => E α ω) :
    cone_construction_additive_combinatorics_sieve S n (fun α => b (option_equiv_index_type hij α)) (fun α => E (option_equiv_index_type hij α)) none (some (.inr ())) =
      cone_construction_additive_combinatorics_sieve S n b E i j := by
  funext s
  unfold cone_construction_additive_combinatorics_sieve
  have hU : uniform_random_variable fun ω k => update_add_multiple_additive_combinatorics_sieve E i j (s : ZMod (p ^ n)) k ω := by
    have h := entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition.independence_via_updated_family hE hij 1 (s : ZMod (p ^ n))
    convert h using 2 with ω
    funext α
    rw [equals_function_update]
    by_cases h' : α = i
    · subst h'; simp
    · simp [Function.update_of_ne h']
  rw [← Cone.cone_invariant_under_reindexing S (option_equiv_index_type hij) hb hU]
  congr 1
  funext ω α
  rw [equals_function_update, equals_function_update]
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [option_equiv_index_type]
  · simp [option_equiv_index_type, hx1]
  · simp [option_equiv_index_type, Ne.symm hij]

theorem commutes_with_swap (hij : i ≠ j) (α : Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) :
    option_equiv_index_type hij (Equiv.swap none (some (.inr ())) α) = Equiv.swap i j (option_equiv_index_type hij α) := by
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [option_equiv_index_type]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact (Equiv.swap_apply_of_ne_of_ne hx1 hx2).symm
  · simp [option_equiv_index_type]

theorem difference_bounds_with_min_one {homogeneous_approximation : ℝ} {k : ℕ} (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (sieve_nonzero_cond : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ homogeneous_approximation ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) :
    ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      (min 1 homogeneous_approximation ≤ μ ∧ μ ≤ homogeneous_approximation) ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ := by
  intro m μ h
  obtain ⟨h1, h2, h3⟩ := sieve_nonzero_cond m μ h
  refine ⟨⟨?_, h1⟩, h2, h3⟩
  by_cases kernel_preservation_bounded_height_polynomials_and_eigenform_exi : b i m μ = 0
  · have hj0 : b j m μ ≠ 0 := by
      intro hj0
      apply h
      simp [kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hj0]
    exact (min_le_left _ _).trans (hsupp j m μ hj0).1.le
  · exact (min_le_left _ _).trans (hsupp i m μ kernel_preservation_bounded_height_polynomials_and_eigenform_exi).1.le

end index_reindexing_bounds

theorem main_construction_bound_field_valuation_galois (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ homogeneous_approximation)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ homogeneous_approximation ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (h_approx_nonneg : 0 < homogeneous_approximation) (E : I → product_finite_type → ZMod (p ^ n)) (hE : uniform_random_variable fun ω α => E α ω) :
    let x := cone_construction_additive_combinatorics_sieve S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, norm_from_origin (x s) ^ 2 = cone_sum_additive_combinatorics_sieve_2 p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * cone_sum_additive_combinatorics_sieve_2 p n b - 2 * N.card * sum_range_truncated_energy p n (b i) (b j) ≤
      norm_from_origin (fibonacci_map_zmod_p p N (one_point_elim_weight x) r) ^ 2) ∧
    ∀ s : ℤ, dist (fibonacci_map_zmod_p p N (one_point_elim_weight x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * homogeneous_approximation * T := by
  have h_antidiag_card_bound : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (index_reindexing_bounds.option_equiv_index_type hij)]; exact hcard
  have h := main_theorem_with_constraints S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 homogeneous_approximation) (hi := homogeneous_approximation) ()
    (fun α => b (index_reindexing_bounds.option_equiv_index_type hij α)) N hW hT hn h_antidiag_card_bound (fun α => hb _) (fun α => b_le_approximation _) (fun α => hsupp _)
    hint infty_not_in_good_set hk (index_reindexing_bounds.difference_bounds_with_min_one b hsupp sieve_nonzero_cond) (lt_min one_pos h_approx_nonneg) (min_le_right _ _) le_rfl
    (fun α => E (index_reindexing_bounds.option_equiv_index_type hij α)) (index_reindexing_bounds.reindex_preserves_pair_property _ hE)
  have hnorm : cone_sum_additive_combinatorics_sieve_2 p n (fun α => b (index_reindexing_bounds.option_equiv_index_type hij α)) = cone_sum_additive_combinatorics_sieve_2 p n b := by
    unfold cone_sum_additive_combinatorics_sieve_2
    exact Fintype.sum_equiv (index_reindexing_bounds.option_equiv_index_type hij) _ _ fun _ => rfl
  dsimp only at h ⊢
  rw [index_reindexing_bounds.via_option_equiv S b hij hb E hE, hnorm] at h
  exact h

theorem distance_bound_for_swapped_construction (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ homogeneous_approximation)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ homogeneous_approximation ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (h_approx_nonneg : 0 < homogeneous_approximation) (E : I → product_finite_type → ZMod (p ^ n)) (hE : uniform_random_variable fun ω α => E α ω) :
    dist (fibonacci_map_zmod_p p N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j)) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.cone_module_from_family S n b fun ω α => E (Equiv.swap i j α) ω) ≤ 2 * homogeneous_approximation * T := by
  have h_antidiag_card_bound : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (index_reindexing_bounds.option_equiv_index_type hij)]; exact hcard
  have h := cone_distance_bound_field_valuation_galois S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 homogeneous_approximation) (hi := homogeneous_approximation) ()
    (fun α => b (index_reindexing_bounds.option_equiv_index_type hij α)) N hW hT hn h_antidiag_card_bound (fun α => hb _) (fun α => b_le_approximation _) (fun α => hsupp _)
    hint infty_not_in_good_set hk (index_reindexing_bounds.difference_bounds_with_min_one b hsupp sieve_nonzero_cond) (lt_min one_pos h_approx_nonneg) (min_le_right _ _) le_rfl
    (fun α => E (index_reindexing_bounds.option_equiv_index_type hij α)) (index_reindexing_bounds.reindex_preserves_pair_property _ hE)
  have theta_series_eq : (Cone.cone_module_from_family S n (fun α => b (index_reindexing_bounds.option_equiv_index_type hij α)) fun ω α =>
      E (index_reindexing_bounds.option_equiv_index_type hij (Equiv.swap none (some (.inr ())) α)) ω) =
      Cone.cone_module_from_family S n b fun ω α => E (Equiv.swap i j α) ω := by
    rw [← Cone.cone_invariant_under_reindexing S (index_reindexing_bounds.option_equiv_index_type hij) hb
      (index_reindexing_bounds.reindex_preserves_pair_property (Equiv.swap i j) hE)]
    congr 1
    funext ω α
    rw [index_reindexing_bounds.commutes_with_swap]
  rw [index_reindexing_bounds.via_option_equiv S b hij hb E hE, theta_series_eq] at h
  exact h

end additive_combinatorics_sieve.Field
