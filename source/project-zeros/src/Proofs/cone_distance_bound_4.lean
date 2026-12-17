module

public import Proofs.foldl_distance_bound
public import Proofs.triangular_map_contraction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem cone_distance_bound_cone_approximation_reindexing (S : zeta_measure_structure D) {n r : ℕ} {ι Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
    (rk : ι → Fin (r + 1)) {A : ι → ℕ → ℝ → ℝ≥0} (hA : ∀ x, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A x)) {ϱ : ℝ≥0}
    (h_kernel_cond : ∀ x, ∀ μ ∈ open_interval_one_to_p p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → partition_block) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, product_finite_type → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, product_finite_type → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (kernel_quotient_path_construction W (G l)) (kernel_quotient_path_construction W (G' l)) ≤ η₁ l)
    {V : product_finite_type → Θ} {E : product_finite_type → ι → ZMod (p ^ n)} (h_proper_analytic_38 : uniform_random_variable (shifted_pair E V))
    (ideal_restriction_norm_bound : ∀ l, measurable_wrt (fun ω (x : {x : ι // rk x < l}) => E ω x) (G' l))
    (hU : ∀ l, uniform_random_variable (shifted_pair (fun ω (x : {x : ι // l ≤ rk x}) => E ω x) (G' l)))
    (u : ι → (ZMod (p ^ n))ˣ) (φ : ι → Θ → (ι → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : ι → ZMod (p ^ n)), (∀ x', rk x' < rk x → X x' = X' x') → φ x t X = φ x t X')
    (hV : ∀ l x, rk x ≤ l → measurable_wrt (fun ω => φ x (V ω) (E ω)) (G' l))
    (h_choose_4 : ∀ l, ∃ y₀ : W.M.F, (B l).is_pull_family y₀ ∧
      dist (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : {x : ι // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) y₀ ≤ η₂ l)
    (hb_applied : ∀ l, ∃ z₀ : W.M.F, (B l).twisted_all_steps_in_complement W z₀ ∧
      dist (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : {x : ι // l ≤ rk x} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (foldl_step_construction W B ϱ (additive_combinatorics_sieve.Cone.cone_module_from_family S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)))
      (additive_combinatorics_sieve.Cone.cone_module_from_family S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  classical
  have h_norm_bound_13 : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (single_step W (B l) ϱ a) (single_step W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold single_step
    have h1 := op_lipschitz (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).tag_negate W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).tag_negate W)
    have h2 := op_lipschitz a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set M : ℕ → product_finite_type → ι → ZMod (p ^ n) := fun k ω x =>
    if (rk x : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) else E ω x with hM
  have h_mul_vec_zero : ∀ k, uniform_random_variable (M k) := by
    intro k
    have h := triangular_map_cone_decomposition.add_group_shift_preserves_property rk h_proper_analytic_38 (fun x => if (rk x : ℕ) < k then u x else 1)
      (fun x t X => if (rk x : ℕ) < k then φ x t X else 0) (fun x t X X' h => by
        split_ifs
        · exact hφ x t X X' h
        · rfl)
    convert h using 1
    funext ω x
    simp only [hM]
    split_ifs <;> simp
  have h_dual_deriv_2 : uniform_random_variable fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) :=
    triangular_map_cone_decomposition.add_group_shift_preserves_property rk h_proper_analytic_38 u φ hφ
  set Z : ℕ → W.M.F := fun k => additive_combinatorics_sieve.Cone.cone_module_from_family S n A (M k) with one_point_weighted_sum_probabilistic_independence_bounds
  have reduce_polynomial_identity_to_S : ∀ l : Fin (r + 1), dist (single_step W (B l) ϱ (Z ((l : ℕ) + 1))) (Z l) ≤ 2 * ϱ * η₁ l + 4 * η₂ l := by
    intro l
    have hPQ : ∀ x, l ≤ rk x ↔ ¬ rk x < l := fun x => not_lt.symm
    have sp := fun k => triangular_map_cone_decomposition.cone_decomposition_by_predicate S (fun x => rk x < l) (fun x => l ≤ rk x) hPQ hA (h_mul_vec_zero k)
    have func_eq_for_k : ∀ k, (l : ℕ) ≤ k → (fun ω (x : {x // rk x < l}) => M k ω x) =
        fun ω (x : {x // rk x < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
      intro k hk
      funext ω x
      have : ((rk x : Fin (r + 1)) : ℕ) < k := lt_of_lt_of_le (Fin.lt_def.1 x.2) hk
      simp only [hM, if_pos this]
    have m_eq_e : (fun ω (x : {x // l ≤ rk x}) => M l ω x) = fun ω (x : {x // l ≤ rk x}) => E ω x := by
      funext ω x
      have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l := not_lt.2 (Fin.le_def.1 x.2)
      simp only [hM, if_neg this]
    let f : ι → Γ' l → ZMod (p ^ n) := fun x g =>
      if h : ∃ ω, G' l ω = g then φ x (V h.choose) (E h.choose) else 0
    have hf : ∀ x, rk x ≤ l → ∀ ω, f x (G' l ω) = φ x (V ω) (E ω) := by
      intro x hx ω
      have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
      simp only [f, dif_pos h]
      exact hV l x hx _ _ h.choose_spec
    have h_fun_eq_2 : (fun ω (x : {x // l ≤ rk x}) => M ((l : ℕ) + 1) ω x) =
        fun ω (x : {x // l ≤ rk x}) => ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
          (if rk x = l then f x (G' l ω) else 0) := by
      funext ω x
      by_cases hx : rk x = l
      · have : ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by rw [hx]; exact Nat.lt_succ_self _
        simp only [hM, if_pos this, if_pos hx, hf x hx.le ω]
      · have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by
          intro h
          exact hx (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 h) (Fin.le_def.1 x.2)))
        simp only [hM, if_neg this, if_neg hx, Units.val_one, one_mul, add_zero]
    have h_height_bound_3 : stabilizer_of_coloring (G' l) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : {x // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) := by
      refine stabilizer_of_coloring.mono (additive_combinatorics_sieve.Cone.transform_output_property S (fun x => hA x)
        (triangular_map_cone_decomposition.injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds (fun x => rk x < l) h_dual_deriv_2)) ?_
      intro ω ω' h
      funext x
      have h1 := congrFun (ideal_restriction_norm_bound l ω ω' h) x
      have h2 := hV l x (le_of_lt x.2) ω ω' h
      simp only at h1 h2 ⊢
      rw [h1, h2]
    have key := cone_distance_bound_sieve_cone_convolution_main_constructions_3 S (σ := {x // l ≤ rk x}) (fun x => hA x) (fun x => h_kernel_cond x) (hG l) (h₁ l)
      (F := fun ω x => E ω x) (hU l) (η₃ := 0) ⟨_, h_height_bound_3, by rw [dist_self]⟩ (h_choose_4 l) (hb_applied l)
      (fun x => if rk x = l then u x else 1) (fun x g => if rk x = l then f x g else 0)
    have e1 : Z ((l : ℕ) + 1) = additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : {x // l ≤ rk x} => A x) (fun ω x =>
          ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
            (if rk x = l then f x (G' l ω) else 0)) := by
      simp only [one_point_weighted_sum_probabilistic_independence_bounds]
      rw [sp, func_eq_for_k _ (Nat.le_succ _), h_fun_eq_2]
    have e0 : Z l = additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : {x // l ≤ rk x} => A x) (fun ω x => E ω x) := by
      simp only [one_point_weighted_sum_probabilistic_independence_bounds]
      rw [sp, func_eq_for_k _ le_rfl, m_eq_e]
    rw [e1, e0]
    refine key.trans (le_of_eq ?_)
    ring
  have key := triangular_map_cone_decomposition.foldl_nonexp_distance_bound (r + 1) (fun l => single_step W (B l) ϱ) h_norm_bound_13 Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l) reduce_polynomial_identity_to_S (Z (r + 1))
  have hz_property : Z (r + 1) = additive_combinatorics_sieve.Cone.cone_module_from_family S n A fun ω x =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
    simp only [one_point_weighted_sum_probabilistic_independence_bounds, hM]
    congr 1
    funext ω x
    rw [if_pos (rk x).isLt]
  have h_z_nonneg : Z 0 = additive_combinatorics_sieve.Cone.cone_module_from_family S n A E := by
    simp only [one_point_weighted_sum_probabilistic_independence_bounds, hM, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, hz_property, h_z_nonneg] at key
  exact key

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing
