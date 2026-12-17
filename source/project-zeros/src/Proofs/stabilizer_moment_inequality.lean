module

public import Proofs.binomial_cone_transform
public import Proofs.cone_evaluation_sieve
public import Proofs.cone_eval_mod_p
public import Proofs.cone_weighted_sieve
public import Proofs.independent_family_isomorphism
public import Proofs.independent_family_props
public import Proofs.gaussian_factor_summation
public import Proofs.group_action_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.moment_inequality_stabilizer

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

omit [W.IsDense] in
theorem zero_satisfies_stabilizer_of_coloring_moment_inequality_stabilizer {Γ : Type} (Z : product_finite_type → Γ) : stabilizer_of_coloring Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

omit [Fact p.Prime] [W.IsDense] in
theorem scalar_multiple_preserves_property_moment_inequality_stabilizer {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (hf : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n f) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hf
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [Fact p.Prime] [W.IsDense] in
theorem combination_preserves_property {n r : ℕ} {ω c : ℕ → ℝ → ℝ≥0} (hω : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n ω) (hc : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n c) :
    all_satisfy_predicate n (affine_cone_generator r ω c) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hω
  obtain ⟨hm', ⟨B', hB'⟩, h_finrank_mono, hz'⟩ := hc
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m h_m_lt_z => ?_⟩
  · simp only [affine_cone_generator, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hB' m μ)
  · simp only [affine_cone_generator, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)) (h_finrank_mono m μ)
  · funext μ
    simp [affine_cone_generator, hz m h_m_lt_z, hz' m h_m_lt_z]

open Classical in
theorem main_inequality_bound_moment_inequality_stabilizer (S : zeta_measure_structure D) (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b β)) (hc : ∀ β, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ open_interval_one_to_p p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K modular_forms_units_bounds : 𝔅 → mono_data r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (remainder_containment : ∀ β i j μ, modular_forms_units_bounds β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (h_one_le_nu : ν (OnePoint.some 1) = 1) (h_nu_bound_2 : ν (OnePoint.some 2) = 2)
    (h_growth_bound_2 : ν (OnePoint.some 3) = 3) (s : ℤ) :
    norm_from_origin (fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
                     (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, norm_from_origin (cone_with_integer_shift S n ((3 * a) • modular_forms_units_bounds β) (fun ω => Z ω β) s) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) := {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} with hN
  have hcan : ∀ v : OnePoint (ZMod p), ∃ k : option_int_type, k.mk_word p = v := by
    intro v
    cases v with
    | infty => exact ⟨none, rfl⟩
    | coe x => exact ⟨some (x.val : ℤ), by simp [option_int_type.mk_word]⟩
  choose h_pow_ne_zero_6 nonneg_l using hcan
  let ℓ : OnePoint (ZMod p) → option_int_type := fun v => if v ∈ N then some (ν v) else h_pow_ne_zero_6 v
  have hℓ : ∀ v, (ℓ v).mk_word p = v := by
    intro v
    by_cases boolean_component_weight : v ∈ N
    · simp only [ℓ, if_pos boolean_component_weight]
      rw [hN] at boolean_component_weight
      simp only [Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
      rcases boolean_component_weight with rfl | rfl | rfl
      · simp [option_int_type.mk_word, h_one_le_nu]
      · simp [option_int_type.mk_word, h_nu_bound_2]
      · simp [option_int_type.mk_word, h_growth_bound_2]
    · simp only [ℓ, if_neg boolean_component_weight]
      exact nonneg_l v
  have h_analytic_action_5 : ∀ β, uniform_random_variable (fun ω => Z ω β) := ((indep_pi_iff (E := fun β ω => Z ω β)).mp one_point_weighted_sum_probabilistic_independence_bounds).1
  have scaled_cone_generator : ∀ β, a • K β = affine_cone_generator r (a • b β) (a • c β) := by
    intro β
    funext i j μ
    simp only [Pi.smul_apply, affine_cone_generator, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hK]
    ring
  have h_bound_product : ∀ β, all_satisfy_predicate n (a • K β) := fun β => by
    rw [scaled_cone_generator β]
    exact combination_preserves_property (scalar_multiple_preserves_property_moment_inequality_stabilizer (hb β) a) (scalar_multiple_preserves_property_moment_inequality_stabilizer (hc β) a)
  let approximation_step_frobenius_approximation_convergence : List 𝔅 → OnePoint (ZMod p) → W.M.F := fun l v =>
    (l.map fun β => cone_with_integer_shift S n (a • K β) (fun ω => Z ω β) (ν v)).foldr (· ⊞₂ ·) 0
  have hfix : ∀ (l : List 𝔅) {Y : Type} (Z' : product_finite_type → Y), (∀ β ∈ l, measurable_wrt (fun ω => Z ω β) Z') →
      ∀ v, stabilizer_of_coloring Z' (approximation_step_frobenius_approximation_convergence l v) := by
    intro l
    induction l with
    | nil => intro Y Z' _ v; exact zero_satisfies_stabilizer_of_coloring_moment_inequality_stabilizer Z'
    | cons β l ih =>
      intro Y Z' hf v
      show stabilizer_of_coloring Z' (cone_with_integer_shift S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ approximation_step_frobenius_approximation_convergence l v)
      exact weighted_triple_approximation.indep_add_mem ((cone_eval_is_nonneg S (h_bound_product β) (h_analytic_action_5 β) (some (ν v))).mono (hf β (by simp)))
        (ih Z' (fun β' hβ' => hf β' (by simp [hβ'])) v)
  have key : ∀ l : List 𝔅, l.Nodup → norm_from_origin (fibonacci_map_zmod_p p N (approximation_step_frobenius_approximation_convergence l) (OnePoint.some (s : ZMod p))) ^ 2 ≤
      (l.map fun β => norm_from_origin (cone_with_integer_shift S n ((3 * a) • modular_forms_units_bounds β) (fun ω => Z ω β) s) ^ 2).sum := by
    intro l hl
    induction l with
    | nil =>
      show norm_from_origin (fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ 0
      rw [lipschitz_homomorphism_fiber_function.vanishing_of_constant_function]
      simp
    | cons β l ih =>
      rw [List.nodup_cons] at hl
      have h_beta_ne_l : ∀ t : {x // x ∈ l}, t.1 ≠ β := fun t ht => hl.1 (ht ▸ t.2)
      have hind := uniform_random_variable.indep_element_vs_rest (E := fun β ω => Z ω β) one_point_weighted_sum_probabilistic_independence_bounds h_beta_ne_l
      have hy : ∀ v ∈ N, stabilizer_of_coloring (fun ω (t : {x // x ∈ l}) => Z ω t.1) (approximation_step_frobenius_approximation_convergence l v) :=
        fun v _ => hfix l _ (fun β' hβ' ω ω' h => congrFun h ⟨β', hβ'⟩) v
      have jacobian_eq : fibonacci_map_zmod_p p N (approximation_step_frobenius_approximation_convergence (β :: l)) (OnePoint.some (s : ZMod p)) =
          fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S n (affine_cone_generator r (a • b β) (a • c β)) (fun ω => Z ω β) (ℓ v) ⊞₂ approximation_step_frobenius_approximation_convergence l v)
            (OnePoint.some (s : ZMod p)) := by
        apply lipschitz_homomorphism_fiber_function.sum_congr_fun
        intro v boolean_component_weight
        simp only [ℓ, if_pos boolean_component_weight]
        show cone_with_integer_shift S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ approximation_step_frobenius_approximation_convergence l v =
          cone_with_integer_shift S n (affine_cone_generator r (a • b β) (a • c β)) (fun ω => Z ω β) (ν v) ⊞₂ approximation_step_frobenius_approximation_convergence l v
        rw [scaled_cone_generator β]
      have h3 := full_variance_bound S hW hn (h_analytic_action_5 β) hind N (fun _ => a • b β) (fun _ => a • c β)
        (fun _ => scalar_multiple_preserves_property_moment_inequality_stabilizer (hb β) a) (fun _ => scalar_multiple_preserves_property_moment_inequality_stabilizer (hc β) a) ℓ hℓ hy
        (OnePoint.some (s : ZMod p))
      have h4 := cone_weighted_sums.sieve_upper_bound_cone_weighted_sums S hp (h_analytic_action_5 β) ha (hb β) (hc β) (hb01 β) (hbs β) (modular_forms_units_bounds β)
        (remainder_containment β) s
      rw [← hN] at h4
      rw [jacobian_eq]
      simp only [List.map_cons, List.sum_cons]
      linarith [ih hl.2]
  have log_bound_8 := key Finset.univ.toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList] at log_bound_8
  exact log_bound_8

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.moment_inequality_stabilizer
