module

public import Proofs.three_point_counting_identity
public import Proofs.mollifier_step_functions
public import Proofs.modular_approximation_bounds
public import Proofs.probabilistic_independence_bounds
public import Proofs.scaled_convex_hull
public import Proofs.perm_group_action_commutes
public import Proofs.convolution_shift_compat

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

open Classical in
theorem three_point_amalgamation_identity (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {a : ℝ≥0} (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b β))
    (hc : ∀ β, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (c β)) (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ open_interval_one_to_p (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      w.cone_module_from_family P n (fun x : 𝔅 × Fin (r + 1) => (a • weight_function_linear r (b x.1) (c x.1)) x.2)
        fun x ω => binomial_power_matrix (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) (s : ℤ) :
    limit_of_frobenius_twists (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) z
        (((s : algebraic_closure_zmod P)) : OnePoint (algebraic_closure_zmod P)) =
      w.cone_module_from_family P n (fun x : 𝔅 × Fin (r + 1) => ((3 * a) • weight_function_adjusted r a (b x.1) (c x.1)) x.2)
        fun x ω => binomial_power_matrix ((s : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 := by
  haveI := (w.core P).dense
  set S := w.sys P h7 with hS
  set cc : Fin 3 → ℤ := fun v => ((v.val + 1 : ℕ) : ℤ) with hcc
  have h_theta : 3 < (P : ℕ) := by omega
  have complex_sign_to_zmod2 : ∀ v : Fin 3, ((cc v : ℤ) : ZMod (P : ℕ)).val = v.val + 1 := fun v => by
    simp only [hcc, Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (by omega)
  have next_witness : Function.Injective fun v => ((cc v : ℤ) : ZMod (P : ℕ)) := fun i j h => by
    have := congrArg ZMod.val h
    simp only [complex_sign_to_zmod2] at this
    exact Fin.ext (by omega)
  have h_alg_map_in_e : Function.Injective fun v => ((cc v : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := fun i j h => by
    apply next_witness
    apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).injective
    simpa [map_intCast] using h
  set X : ℤ → (w.core P).W'.M.F := fun t =>
    span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • weight_function_linear r (b β) (c β)) (fun ω => Z ω β) t with hX
  have h_weight_eq : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = (w.core P).core_morphism_map (X (cc v)) := by
    intro v
    rw [hz v]
    exact scaled_convex_hull_decomposition.core_operator_decomposition w P h7 one_point_weighted_sum_probabilistic_independence_bounds _ (fun β => scaled_convex_hull_decomposition.scaled_convex_hull_membership a (hb β) (hc β)) (cc v)
  have h1 : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
      z (((s : algebraic_closure_zmod P)) : OnePoint (algebraic_closure_zmod P)) = entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) cc (fun v => (w.core P).core_morphism_map (X (cc v))) s := by
    unfold entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_weighted_sum_probabilistic_independence_bounds
    apply sum_congr_probabilistic_independence_bounds
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ i', ((cc i' : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = ((((i.val + 1 : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) :=
      ⟨i, rfl⟩
    rw [dif_pos hex, h_weight_eq i]
    have hi : hex.choose = i := h_alg_map_in_e (OnePoint.coe_injective hex.choose_spec)
    rw [hi]
  have h2 := additive_combinatorics_sieve.map_commutes_with_additive_combinatorics_sieve_5 (w.core P) cc h_alg_map_in_e (fun v => X (cc v)) s
  have prime_avoid_divisibility : entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S (P : ℕ) cc = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} := by
    ext u
    simp only [entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S, entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, hcc]
    norm_num
    tauto
  have h3 : entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) cc (fun v => X (cc v)) s =
      fibonacci_map_zmod_p (P : ℕ) {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => X (one_point_to_int v))
        (OnePoint.some (s : ZMod (P : ℕ))) := by
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.eval_eq_image_sum_mod_p (w := fun v => X (one_point_to_int v)) (fun i => ?_) s, prime_avoid_divisibility]
    all_goals first
      | rfl
      | (show X (one_point_to_int (((cc i : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = X (cc i)
         congr 1
         change (((cc i : ℤ) : ZMod (P : ℕ)).val : ℤ) = cc i
         rw [complex_sign_to_zmod2 i])
  have h4 := three_point_counting_identity S w.rational_linear_map_integrality hn h_theta hrp one_point_weighted_sum_probabilistic_independence_bounds ha b c hb hc hb01 hbs hcb s
  rw [h1, ← h2, h3, h4]
  exact (scaled_convex_hull_decomposition.core_operator_decomposition w P h7 one_point_weighted_sum_probabilistic_independence_bounds _
    (fun β => scaled_convex_hull_decomposition.ternary_scaled_combination_property ha (hb β) (hc β) (hb01 β) fun j μ h => ⟨(hbs β j μ h).2.1, (hbs β j μ h).2.2⟩) s).symm

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
