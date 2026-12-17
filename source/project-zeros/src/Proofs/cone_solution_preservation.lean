module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
import Proofs.cone_approximation_bounds_3
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
import Proofs.binomial_triangular_matrix
import Proofs.det_truncation_invariance
import Proofs.cone_inner_product_bound
import Proofs.orthogonal_lift_decomposition
import Proofs.sum_map_equivariance
import Proofs.monotone_frobenius_valuation
import Proofs.vojta_zmod_two_decomposition
import Proofs.approximation_independence
import Proofs.independent_rename_partition
import Proofs.convex_set_binary_op
import Proofs.lattice_eval_orthogonal


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution
open spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

section section_start
open entropy_decomposition_determinant.module_map_teichmuller

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
variable {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem measurable_bounded_is (hfm : Measurable f) (bilinear_form_neg_left : ∀ μ, f μ ≤ n) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (truncation_cone_approximation.of_submodule f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold truncation_cone_approximation.of_submodule
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold truncation_cone_approximation.of_submodule
    split_ifs <;> simp
  · unfold truncation_cone_approximation.of_submodule
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := bilinear_form_neg_left μ
    simp only [truncation_cone_approximation.of_submodule, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem scalar_mul_preserves_cone_construction_equidistribution {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem scalar_mul_coefficient_decomposition {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • truncation_cone_approximation.scaled_indicator_tuple c f) i = (t * (c i : ℝ≥0)) • truncation_cone_approximation.of_submodule f := by
  funext j μ
  simp [truncation_cone_approximation.scaled_indicator_tuple, nsmul_eq_mul, mul_assoc]

private theorem scaled_vector_measurable (hfm : Measurable f) (bilinear_form_neg_left : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    all_satisfy_predicate n (t • truncation_cone_approximation.scaled_indicator_tuple c f) := fun i => by
  rw [scalar_mul_coefficient_decomposition]
  exact scalar_mul_preserves_cone_construction_equidistribution (measurable_bounded_is hfm bilinear_form_neg_left) _

private theorem scaled_vector_component_bound {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • truncation_cone_approximation.scaled_indicator_tuple c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [scalar_mul_coefficient_decomposition]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold truncation_cone_approximation.of_submodule
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private def zmod_negation_equiv {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := binomial_power_matrix s x
  invFun x := binomial_power_matrix (-s) x
  left_inv x := by simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, neg_add_cancel, at_zero_is_one, Matrix.one_mulVec]
  right_inv x := by simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, add_neg_cancel, at_zero_is_one, Matrix.one_mulVec]

private theorem solution_preservation_under_Z {q : ℕ} {a : mono_data q} (ha : all_satisfy_predicate n a) {Z : product_finite_type → Fin (q + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (u : option_int_type) : stabilizer_of_coloring Z (cone_family_by_option_int S n a Z u) := by
  cases u with
  | none => exact additive_combinatorics_sieve.Cone.transform_output_property S (fun i => ha _) one_point_weighted_sum_probabilistic_independence_bounds
  | some w =>
    exact (additive_combinatorics_sieve.Cone.transform_output_property S ha (finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)).mono fun ω ω' h => by simp only [h]

private theorem solution_additive_invariance {q : ℕ} {a : mono_data q} (ha : all_satisfy_predicate n a) {ϱ : ℝ≥0} (h_kernel_cond : ∀ i, ∀ μ ∈ open_interval_one_to_p p, a i 0 μ ≤ ϱ)
    {E E' : product_finite_type → Fin (q + 1) → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E E')) (u : option_int_type) :
    cone_family_by_option_int S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • kernel_quotient_path_construction W E' = cone_family_by_option_int S n a E u ⊞₂ ϱ • kernel_quotient_path_construction W E' := by
  cases u with
  | none => exact additive_combinatorics_sieve.Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 S (fun i => ha _) (fun i μ hμ => h_kernel_cond _ μ hμ) E E' hE
  | some w =>
    have hU : uniform_random_variable (shifted_pair (fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E ω)) fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E' ω)) :=
      convex_finset_sum_and_digit_independence.approximation_mapsto_under_morphisms hE (equiv_is_valid (zmod_negation_equiv (q := q) (w : ZMod (p ^ n))))
        (equiv_is_valid (zmod_negation_equiv (q := q) (w : ZMod (p ^ n))))
    have hL := additive_combinatorics_sieve.Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 S ha h_kernel_cond _ _ hU
    have hF : kernel_quotient_path_construction W (fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E' ω)) = kernel_quotient_path_construction W E' :=
      W_eq_of_mutual_equiv (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (zmod_negation_equiv (q := q) (w : ZMod (p ^ n))).injective h
    have bound_add_diophantine_approximation_bounds_7 : (fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E ω) + binomial_power_matrix (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • kernel_quotient_path_construction W E' =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • kernel_quotient_path_construction W E'
    rw [bound_add_diophantine_approximation_bounds_7, ← hF]
    exact hL

private theorem sum_decomposition_independence {Γ Δ : Type} [Fintype Δ] {T : product_finite_type → Δ} (hT : uniform_random_variable T) {X : product_finite_type → Γ} (hi : Indep T X)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, stabilizer_of_coloring X (y v))
    (a : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => y v ⊞₂ a v • kernel_quotient_path_construction W T) s = fibonacci_map_zmod_p p N y s ⊞₂ (∑ v ∈ N, a v) • kernel_quotient_path_construction W T := by
  obtain ⟨B, hB, hoff⟩ := uniform_random_variable.indep_implies_exists_basis hT hi
  rw [← hB.top]
  have hk : ∀ v ∈ N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p), step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.tag_negate W) (y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) := by
    intro v boolean_component_weight
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective w]
    exact partition_block.separation_under_open_subset ((hy w hw).sqrt_2 hoff)
  have h := sum_add_smul_eq p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) (partition_block.top_relation B) hk
    (fun v => a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))
  have hsum : ∑ v ∈ N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p), a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) = ∑ v ∈ N, a v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ => by rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective w]
  rw [hsum] at h
  exact h

private theorem three_points_distinct : option_int_type.mk_word p (some (-1)) ≠ option_int_type.mk_word p (some (-2)) ∧
    option_int_type.mk_word p (some (-1)) ≠ option_int_type.mk_word p none ∧ option_int_type.mk_word p (some (-2)) ≠ option_int_type.mk_word p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem sum_over_three_points_cone_construction_equidistribution {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ truncation_cone_approximation.three_point_finset p, φ v = φ (option_int_type.mk_word p (some (-1))) + φ (option_int_type.mk_word p (some (-2))) + φ (option_int_type.mk_word p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := three_points_distinct (p := p)
  unfold truncation_cone_approximation.three_point_finset
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem triple_solution_preservation {q : ℕ} {t₁ t₂ t₃ : mono_data q} (h₁ : all_satisfy_predicate n t₁) (h₂ : all_satisfy_predicate n t₂) (h₃ : all_satisfy_predicate n t₃)
    {Z : product_finite_type → Fin (q + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : OnePoint (ZMod p)) :
    stabilizer_of_coloring Z (truncation_cone_approximation.three_branch_moment_function S n t₁ t₂ t₃ Z v) := by
  unfold truncation_cone_approximation.three_branch_moment_function
  split_ifs
  · exact solution_preservation_under_Z S h₃ one_point_weighted_sum_probabilistic_independence_bounds _
  · exact solution_preservation_under_Z S h₂ one_point_weighted_sum_probabilistic_independence_bounds _
  · exact solution_preservation_under_Z S h₁ one_point_weighted_sum_probabilistic_independence_bounds _

private theorem measurable_bound_with_scaling (hϖ : 0 < ϖ) (hfm : Measurable f) (bilinear_form_neg_left : ∀ μ, f μ ≤ n) (r : ℕ) :
    approx_pair_shift_probabilistic_independence_bounds_2 0 (truncation_cone_approximation.weighted_average_moment_function S n ϖ 0 r f) fun Z => ((4 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction W Z := by
  classical
  intro E E' hE
  have hT₁ := scaled_vector_measurable hfm bilinear_form_neg_left (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) ϖ
  have hT₃ := scaled_vector_measurable hfm bilinear_form_neg_left (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ open_interval_one_to_p p, (ϖ • truncation_cone_approximation.scaled_indicator_tuple (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((0 : ℕ) : ℝ≥0) := fun i μ _ => scaled_vector_component_bound _ _ (fun i => by omega) ϖ i μ
  have hd3 : ∀ i, ∀ μ ∈ open_interval_one_to_p p, (ϖ • truncation_cone_approximation.scaled_indicator_tuple (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => scaled_vector_component_bound _ _ (fun i => by omega) ϖ i μ
  have hS : uniform_random_variable (shifted_pair (fun ω => E ω + E' ω) E') := convex_finset_sum_and_digit_independence.pairwise_indep_sum hE
  have hT : uniform_random_variable E' := independent_family_measure.pair_independent_snd hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (sc_butterfly_convolution.joint_valid_implies_independent hS).symm
  have hi₀ : Indep E' E := (sc_butterfly_convolution.joint_valid_implies_independent hE).symm
  have hu₁ : uniform_random_variable fun ω => E ω + E' ω := independent_family_measure.indep_fst hS
  have h_u0_le_u : uniform_random_variable E := independent_family_measure.indep_fst hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := three_points_distinct (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = option_int_type.mk_word p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((0 : ℕ) : ℝ≥0)
  let L := truncation_cone_approximation.three_branch_moment_function S n (ϖ • truncation_cone_approximation.scaled_indicator_tuple (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • truncation_cone_approximation.scaled_indicator_tuple (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • truncation_cone_approximation.scaled_indicator_tuple (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f)
  have almost_every : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • kernel_quotient_path_construction W E' = L E v ⊞₂ c v • kernel_quotient_path_construction W E' := by
    intro v
    dsimp only [L, c]
    unfold truncation_cone_approximation.three_branch_moment_function
    split_ifs
    · exact solution_additive_invariance S hT₃ hd3 hE _
    · exact solution_additive_invariance S hT₁ hb₁ hE _
    · exact solution_additive_invariance S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ truncation_cone_approximation.three_point_finset p, c v = ϖ * ((4 * r : ℕ) : ℝ≥0) := by
    rw [sum_over_three_points_cone_construction_equidistribution]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := sum_decomposition_independence hT hi₁ (truncation_cone_approximation.three_point_finset p) (L fun ω => E ω + E' ω)
    (fun v _ => triple_solution_preservation S hT₁ hT₁ hT₃ hu₁ v) c (option_int_type.mk_word p (some 0))
  have k₀ := sum_decomposition_independence hT hi₀ (truncation_cone_approximation.three_point_finset p) (L E) (fun v _ => triple_solution_preservation S hT₁ hT₁ hT₃ h_u0_le_u v) c
    (option_int_type.mk_word p (some 0))
  rw [hsum] at k₁ k₀
  have key : fibonacci_map_zmod_p p (truncation_cone_approximation.three_point_finset p) (L fun ω => E ω + E' ω) (option_int_type.mk_word p (some 0)) ⊞₂
      (ϖ * ((4 * r : ℕ) : ℝ≥0)) • kernel_quotient_path_construction W E' =
      fibonacci_map_zmod_p p (truncation_cone_approximation.three_point_finset p) (L E) (option_int_type.mk_word p (some 0)) ⊞₂ (ϖ * ((4 * r : ℕ) : ℝ≥0)) • kernel_quotient_path_construction W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => fibonacci_map_zmod_p p (truncation_cone_approximation.three_point_finset p) z (option_int_type.mk_word p (some 0))) (funext almost_every)
  have hF : ((4 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction W E' = ϖ⁻¹ • ((ϖ * ((4 * r : ℕ) : ℝ≥0)) • kernel_quotient_path_construction W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • fibonacci_map_zmod_p p (truncation_cone_approximation.three_point_finset p) (L fun ω => E ω + E' ω) (option_int_type.mk_word p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction W E') (ϖ⁻¹ • fibonacci_map_zmod_p p (truncation_cone_approximation.three_point_finset p) (L E) (option_int_type.mk_word p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction W E') ≤ 0
  rw [hF, ← smul_dist_add, ← smul_dist_add, key, dist_self]

end section_start



theorem main_existence_bound_sieve_approximation : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ i₁ kl uniform_zero_bound : ℕ, sc.ω.weight_exception_sum_bound (zmod_equidistribution_main.sieve_decay_power sc 6) fun P =>
        approx_pair_shift_probabilistic_independence_bounds_2 (zmod_equidistribution_main.sieve_decay_power sc 6) (build_W_prime_M_F_from_E sc.n ϖ 0 r g f P) (build_cone_element_from (w := w) r 0 r sc.n g i₁ kl uniform_zero_bound P) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc g _ _ _ _ Θ r _ hrn _ _ _ _ _ _ ϖ i₀ _ hϖ f bilinear_form_neg_left hft i₁ kl uniform_zero_bound
  have v_positive : 0 < ϖ := by
    have h0 : (0 : ℝ) < ϖ := by
      rw [hϖ]
      have := g.beta_pos_x
      positivity
    exact_mod_cast h0
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.pairing_map i → μ ∈ g.pairing_map j → i = j := by
    intro i j μ hi hj
    by_contra kernel_nonzero_2
    rcases Nat.lt_or_gt_of_ne kernel_nonzero_2 with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.beta_pos_x.le
        · exact g.h_eta_pos_4.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.beta_pos_x.le
        · exact g.h_eta_pos_4.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  have h_deriv_ne : ∀ μ, weighted_sum_over_partition g f μ ≤ sc.n := by
    intro μ
    unfold weighted_sum_over_partition
    by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.pairing_map i
    · obtain ⟨i, h_dim_extension, hμ⟩ := hex
      rw [Finset.sum_eq_single_of_mem i h_dim_extension fun j _ hji => if_neg fun log_height_bound_2 => hji (hdisj j i μ log_height_bound_2 hμ)]
      rw [if_pos hμ]
      exact bilinear_form_neg_left i
    · push_neg at hex
      rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
      exact Nat.zero_le _
  have hfm : Measurable (weighted_sum_over_partition g f) := by
    unfold weighted_sum_over_partition
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _
  have key : ∀ P : Nat.Primes, approx_pair_shift_probabilistic_independence_bounds_2 (zmod_equidistribution_main.sieve_decay_power sc 6) (build_W_prime_M_F_from_E sc.n ϖ 0 r g f P) (build_cone_element_from (w := w) r 0 r sc.n g i₁ kl uniform_zero_bound P) := by
    intro P
    by_cases h : 7 ≤ (P : ℕ)
    · intro E E' hE
      let e : (Unit × Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
        Equiv.arrowCongr (Equiv.punitProd (Fin (0 + 1))) (Equiv.refl _)
      have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (shifted_pair (fun ω (i : Fin (0 + 1)) => E ω ((), i)) fun ω i => E' ω ((), i)) :=
        convex_finset_sum_and_digit_independence.approximation_mapsto_under_morphisms hE (equiv_is_valid e) (equiv_is_valid e)
      have hZ' : uniform_random_variable fun ω (i : Fin (0 + 1)) => E' ω ((), i) := independent_family_measure.pair_independent_snd one_point_weighted_sum_probabilistic_independence_bounds
      have h0 := measurable_bound_with_scaling (w.sys P h) v_positive hfm h_deriv_ne r _ _ one_point_weighted_sum_probabilistic_independence_bounds
      have hst : ∀ _ : Fin (0 + 1), additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n (additive_combinatorics_sieve.Cone.truncate_at_j sc.n (1 : ℝ → ℝ≥0)) := by
        intro _
        refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · unfold additive_combinatorics_sieve.Cone.truncate_at_j
          split_ifs
          · exact measurable_const
          · exact measurable_const
        · unfold additive_combinatorics_sieve.Cone.truncate_at_j
          split_ifs <;> simp
        · unfold additive_combinatorics_sieve.Cone.truncate_at_j
          split_ifs <;> simp <;> omega
        · unfold additive_combinatorics_sieve.Cone.truncate_at_j
          rw [if_neg (by omega)]
      have hb : ∀ F : product_finite_type → Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable F →
          additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h) sc.n (make_tuple r 0 r sc.n g i₁ kl uniform_zero_bound) F =
            ((4 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction (w.core P).W' F := by
        intro F hF
        have h_dim_bound : make_tuple r 0 r sc.n g i₁ kl uniform_zero_bound =
            ((4 * r : ℕ) : ℝ≥0) • fun _ : Fin (0 + 1) => additive_combinatorics_sieve.Cone.truncate_at_j sc.n (1 : ℝ → ℝ≥0) := by
          funext i j μ
          have root_decomposition_last : 5 * r - r = 4 * r := by omega
          simp only [make_tuple, additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply, smul_eq_mul, root_decomposition_last]
          split_ifs <;> simp
        have hF0 : uniform_random_variable fun ω => F ω 0 := ((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 0
        rw [h_dim_bound, additive_combinatorics_sieve.Cone.smul_rational_approximation_construction _ hst _ hF]
        congr 1
        have hu : (Finset.univ : Finset (Fin (0 + 1))) = {0} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.fin_one_eq_zero i
        simp only [additive_combinatorics_sieve.Cone.cone_module_from_family]
        rw [hu, finprod_singleton]
        rw [additive_combinatorics_sieve.Cone.cone_constant_one_identity _ w.rational_linear_map_integrality le_rfl hF0]
        refine W_eq_of_mutual_equiv (fun ω ω' hω => ?_) fun ω ω' hω => ?_
        · simp only [Function.comp, hω]
        · funext i
          have hi : i = 0 := Fin.fin_one_eq_zero i
          subst hi
          simpa [Function.comp, residual_map, ZMod.natCast_zmod_val] using hω
      simp only [build_W_prime_M_F_from_E, build_cone_element_from, h, ↓reduceDIte]
      rw [hb _ hZ']
      exact h0.trans h_sum_bound_3
    · intro E E' _
      simp only [build_W_prime_M_F_from_E, build_cone_element_from, h, ↓reduceDIte]
      rw [dist_self]
      exact h_sum_bound_3
  unfold prime_weight_structure.weight_exception_sum_bound
  rw [Finset.filter_false_of_mem fun P _ => not_not.2 (key P), Finset.sum_empty]
  exact h_sum_bound_3

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution
