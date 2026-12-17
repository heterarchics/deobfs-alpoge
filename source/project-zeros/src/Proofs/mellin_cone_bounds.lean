module
public import Proofs.galois_separation_bounds
public import Proofs.frobenius_twist_construction
public import Proofs.zeta_frobenius_convergence
public import Proofs.cone_construction_bound
public import Proofs.projection_contraction_props
public import Proofs.row_operation_weight_decomp
public import Proofs.cone_decomposition_validity
public import Proofs.cone_construction_properties
public import Proofs.finset_sum_pairing_identities
public import Proofs.finset_sum_pair_ops

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.mellin_transform_and_cone_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem mellin_transform_congruence {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') :
    limit_of_frobenius_twists p (Finset.univ.image fun v => ((c v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
        (fun s => if h : ∃ v, ((c v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = s then x (c h.choose) else 0) OnePoint.infty =
      fibonacci_map_zmod_p p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (one_point_elim_weight x) OnePoint.infty := by
  have h_injective_6 : Function.Injective (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).injective
  have hcast : ∀ n : ℤ, onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
    intro n
    simp [onepoint_embedding_zmodp_to_k, map_intCast]
  have hinf : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl
  unfold fibonacci_map_zmod_p
  rw [hinf]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) =
      Finset.univ.image fun v => ((c v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply sum_congr_probabilistic_independence_bounds
  intro v boolean_component_weight
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
  have hex : ∃ i', ((c i' : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = ((c i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = (c i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := OnePoint.coe_injective hex.choose_spec
    apply h_injective_6
    simpa [map_intCast] using h2
  rw [hi]
  have hinv : Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) ((c i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective _
  simp only [hinv, one_point_elim_weight, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem cone_invariance_under_reindexing {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, decreasing_truncated_sequence_prop n (a k)) {F : product_finite_type → κ → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    Cone.cone_module_from_family S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.cone_module_from_family S n a F := by
  have hU := (indep_pi_iff (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family hU.2 (x := fun k => mollifier_function_construction S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.cone_construction_is_cone S (ha k)).apply_satisfies _ (hU.1 k), (Cone.cone_construction_is_cone S (ha k)).eqv.span_implies (hU.1 k)⟩
  have h := cone_indep_bounds.sum_embedding_map e.toEmbedding (t := Finset.univ) (u := fun k => mollifier_function_construction S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

open Classical in
theorem dist_bound_under_swap_and_scaling (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (hP : P ∈ w.multiplicative_submultiplicative) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T homogeneous_approximation e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, decreasing_truncated_sequence_prop n (b i)) (const_coeff_one : 1 ≤ homogeneous_approximation)
    (b_le_approximation : ∀ i m μ, (b i m μ : ℝ) ≤ homogeneous_approximation) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≤ b (none, approximation_step_frobenius_approximation_convergence) m μ ∧
      b (none, approximation_step_frobenius_approximation_convergence) (m + 1) μ ≤ b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ) {k : ℕ} (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≠ 0 → μ ≤ homogeneous_approximation ∧
      2 * μ / k ≤ (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ∧
      (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (almost_every : ∀ v, dist (w.residual_map P (z v))
      (w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (x : w.W.M.F)
    (hx : dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P n (b ∘ Equiv.swap (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence)) E) ≤ e) :
    dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image fun v => ((c v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
        (fun s => if h : ∃ v, ((c v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = s then w.residual_map P (z h.choose) else 0)
        OnePoint.infty)
      (w.residual_map P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * homogeneous_approximation * T + k * e := by
  classical
  have := (w.core P).dense
  have transition_matrix_existence : 0 < k := by omega
  have hij : ((none, approximation_step_frobenius_approximation_convergence) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), approximation_step_frobenius_approximation_convergence) := by simp
  set x' : ℤ → (w.core P).W'.M.F := cone_construction_additive_combinatorics_sieve (w.sys P h7) n b E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have infty_not_in_good_set : OnePoint.infty ∉ N := by
    simp [hN]
  have k_at_least_three : 3 ≤ N.card := hNcard ▸ hk
  have h_min_gap : ∀ m μ, (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≠ 0 → μ ≤ homogeneous_approximation ∧
      2 * μ / N.card ≤ (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ∧
      (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≤ μ := by
    intro m μ hd
    rw [hNcard]
    exact sieve_nonzero_cond m μ hd
  have h_approx_nonneg : 0 < homogeneous_approximation := by linarith
  have hw := main_construction_bound_field_valuation_galois (w.sys P h7) b N w.rational_linear_map_integrality hT hn hij hcard hb b_le_approximation hsupp hint infty_not_in_good_set k_at_least_three h_min_gap h_approx_nonneg E hE
  have hinf := distance_bound_for_swapped_construction (w.sys P h7) b N w.rational_linear_map_integrality hT hn hij hcard hb b_le_approximation hsupp hint infty_not_in_good_set k_at_least_three h_min_gap
    h_approx_nonneg E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, -⟩ := hw
  rw [hNcard] at hinf
  have g_lt_encard : ∀ s : ℤ, w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).core_morphism_map (x' s) := by
    intro s
    rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve w.omega_is_good P h7]
    rfl
  set N' : Finset (OnePoint (algebraic_closure_zmod P)) := Finset.univ.image fun v => ((c v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) with hN'
  set y : OnePoint (algebraic_closure_zmod P) → (w.core P).W'.M.F :=
    fun s => if h : ∃ v, ((c v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = s then x' (c h.choose) else 0 with hy
  set M₀ : (w.core P).W'.M.F := Cone.cone_module_from_family (w.sys P h7) n b
    (fun ω α => E (Equiv.swap (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) α) ω) with h_continuous_bound
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (almost_every ⟨0, transition_matrix_existence⟩)
  have e1 : dist (limit_of_frobenius_twists (P : ℕ) N'
      (fun s => if h : ∃ v, ((c v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = s then w.residual_map P (z h.choose) else 0)
      OnePoint.infty) (limit_of_frobenius_twists (P : ℕ) N' (fun s => (w.core P).core_morphism_map (y s)) OnePoint.infty) ≤ k * e₁ := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ N', e₁ := by
          apply Finset.sum_le_sum
          intro v boolean_component_weight
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
          have hex : ∃ i', ((c i' : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = ((c i : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := ⟨i, rfl⟩
          simp only [hy]
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          rw [← g_lt_encard]
          exact almost_every _
      _ = N'.card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (limit_of_frobenius_twists (P : ℕ) N' (fun s => (w.core P).core_morphism_map (y s)) OnePoint.infty)
      ((w.core P).core_morphism_map ((k : ℝ≥0) • M₀)) ≤ 2 * homogeneous_approximation * T := by
    have hh : limit_of_frobenius_twists (P : ℕ) N' (fun s => (w.core P).core_morphism_map (y s)) OnePoint.infty =
        (w.core P).core_morphism_map (limit_of_frobenius_twists (P : ℕ) N' y OnePoint.infty) :=
      commorphism_preserves_weighted_sum (P : ℕ) N' y OnePoint.infty (w.core P).φ ((w.core P).is_pow_of_succ Unit)
    have hR' : limit_of_frobenius_twists (P : ℕ) N' y OnePoint.infty = fibonacci_map_zmod_p (P : ℕ) N (one_point_elim_weight x') OnePoint.infty :=
      mellin_transform_congruence c hc x' hcong
    rw [hh, (w.core P).core_map_is_isometry.dist_eq, hR']
    exact hinf
  have eval_rename_sum_inr_eq_aeval_map : dist ((w.core P).core_morphism_map ((k : ℝ≥0) • M₀)) (w.residual_map P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).core_morphism_map ((k : ℝ≥0) • M₀) = (k : ℝ≥0) • (w.core P).core_morphism_map M₀ := by
      simp only [Core.core_morphism_map]
      exact finite_strict_complete_distance.map_preserves_smul _ _ _ _
    have hasFDeriv_re_of_hasDerivAt := cone_invariance_under_reindexing (w.sys P h7) (Equiv.swap (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence))
      (a := b ∘ Equiv.swap (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence)) (fun _ => hb _) hE
    simp only [Function.comp_apply, Equiv.swap_apply_self] at hasFDeriv_re_of_hasDerivAt
    have hM : (w.core P).core_morphism_map M₀ = w.omega_is_good.cone_module_from_family P n (b ∘ Equiv.swap (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence)) E := by
      rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve w.omega_is_good P h7, h_continuous_bound, hasFDeriv_re_of_hasDerivAt]
      rfl
    rw [hi, w.operator_homogeneity P, normed_smul_metric_space.dist_smul_nnreal, dist_comm, hM]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ _ := dist_triangle4 _ (limit_of_frobenius_twists (P : ℕ) N' (fun s => (w.core P).core_morphism_map (y s)) OnePoint.infty)
        ((w.core P).core_morphism_map ((k : ℝ≥0) • M₀)) _
    _ ≤ k * e₁ + 2 * homogeneous_approximation * T + k * e := by linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.mellin_transform_and_cone_invariance
