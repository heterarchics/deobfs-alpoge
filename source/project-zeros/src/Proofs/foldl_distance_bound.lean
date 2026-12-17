module

public import Proofs.cone_distance_bound_3
public import Proofs.cone_level_step_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

def foldl_step_construction {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {r : ℕ} (B : Fin (r + 1) → partition_block) (ϱ : ℝ≥0)
    (y : W.M.F) : W.M.F :=
  (List.finRange (r + 1)).reverse.foldl (fun x l => single_step W (B l) ϱ x) y

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem foldl_bound.foldl_nonexp_distance_bound {X : Type*} [PseudoMetricSpace X] : ∀ (m : ℕ) (f : Fin m → X → X)
    (_ : ∀ l a b, dist (f l a) (f l b) ≤ dist a b) (Z : ℕ → X) (e : Fin m → ℝ)
    (_ : ∀ l : Fin m, dist (f l (Z ((l : ℕ) + 1))) (Z l) ≤ e l) (a : X),
    dist ((List.finRange m).reverse.foldl (fun x l => f l x) a) (Z 0) ≤ dist a (Z m) + ∑ l, e l
  | 0, f, hf, Z, e, reduce_polynomial_identity_to_S, a => by simp
  | m + 1, f, hf, Z, e, reduce_polynomial_identity_to_S, a => by
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.foldl_cons, List.foldl_map]
    have ih := foldl_bound.foldl_nonexp_distance_bound m (fun l => f (Fin.castSucc l))
      (fun l a b => hf _ a b) Z (fun l => e (Fin.castSucc l))
      (fun l => by simpa only [Fin.coe_castSucc] using reduce_polynomial_identity_to_S (Fin.castSucc l)) (f (Fin.last m) a)
    have h1 := hf (Fin.last m) a (Z (m + 1))
    have h2 := reduce_polynomial_identity_to_S (Fin.last m)
    simp only [Fin.val_last] at h2
    have h3 := dist_triangle (f (Fin.last m) a) (f (Fin.last m) (Z (m + 1))) (Z m)
    rw [Fin.sum_univ_castSucc]
    linarith

theorem cone_distance_bound_sieve_cone_convolution_main_constructions_4 (S : zeta_measure_structure D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A x)) {ϱ : ℝ≥0}
    (h_kernel_cond : ∀ x, ∀ μ ∈ open_interval_one_to_p p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → partition_block) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, product_finite_type → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, product_finite_type → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (kernel_quotient_path_construction W (G l)) (kernel_quotient_path_construction W (G' l)) ≤ η₁ l)
    {T : product_finite_type → Θ} {E : product_finite_type → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, measurable_wrt T (G' l))
    (ideal_restriction_norm_bound : ∀ l, measurable_wrt (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, uniform_random_variable (shifted_pair (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (h_choose_4 : ∀ l, ∃ y₀ : W.M.F, (B l).is_pull_family y₀ ∧
      dist (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (hb_applied : ∀ l, ∃ z₀ : W.M.F, (B l).twisted_all_steps_in_complement W z₀ ∧
      dist (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (foldl_step_construction W B ϱ (additive_combinatorics_sieve.Cone.cone_module_from_family S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)))
      (additive_combinatorics_sieve.Cone.cone_module_from_family S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  have h_norm_bound_13 : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (single_step W (B l) ϱ a) (single_step W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold single_step
    have h1 := op_lipschitz (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).tag_negate W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).tag_negate W)
    have h2 := op_lipschitz a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set Z : ℕ → W.M.F := fun k => additive_combinatorics_sieve.Cone.cone_module_from_family S n A fun ω x =>
    if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x with one_point_weighted_sum_probabilistic_independence_bounds
  have key := foldl_bound.foldl_nonexp_distance_bound (r + 1) (fun l => single_step W (B l) ϱ) h_norm_bound_13 Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l)
    (fun l => partial_unit_update_cone_levels.cone_level_step_bound S hA h_kernel_cond B G hG G' η₁ η₂ h₁ hT ideal_restriction_norm_bound hU u φ hφ h_choose_4 hb_applied l)
    (Z (r + 1))
  have hz_property : Z (r + 1) = additive_combinatorics_sieve.Cone.cone_module_from_family S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    simp only [one_point_weighted_sum_probabilistic_independence_bounds]
    congr 1
    funext ω x
    rw [if_pos x.1.isLt]
  have h_z_nonneg : Z 0 = additive_combinatorics_sieve.Cone.cone_module_from_family S n A E := by
    simp only [one_point_weighted_sum_probabilistic_independence_bounds, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, hz_property, h_z_nonneg] at key
  exact key

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
