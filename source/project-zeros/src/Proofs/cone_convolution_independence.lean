module
public import Proofs.cone_evaluation_bounds_2
public import Proofs.probabilistic_independence_bounds
public import Proofs.pair_cone_evaluation_properties
public import Proofs.convolution_shift_compat
public import Proofs.equidistribution_relabeling
public import Proofs.product_mmf_pairing
public import Proofs.finset_sum_pairing_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}
variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : product_finite_type → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem cone_expansion_nat_to_nnnnreal (a : ℕ → ℝ → ℝ≥0) (E : product_finite_type → ZMod (p ^ n)) :
    mollifier_function_construction S n a E = mollifier_function_construction S n (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m)) E := by
  have h : ∀ m, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - a (m + 1)) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m) - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a (m + 1))) := by
    intro m
    funext μ
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator, Pi.sub_apply]
    split_ifs <;> simp
  unfold mollifier_function_construction
  congr 1
  funext m
  rw [h m]

omit [Fact p.Prime] in
private theorem idempotent_davenport_sieve_inequalities (f : ℝ → ℝ≥0) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f := by
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator]
  split_ifs <;> rfl

private abbrev ne_pair_subtype (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

private theorem cone_decomposition_by_predicate (hA : ∀ β, decreasing_truncated_sequence_prop n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : product_finite_type → σ → ZMod (p ^ n)}
    (hG : uniform_random_variable G) :
    cone_module_from_family S n A G = (mollifier_function_construction S n (A α) (fun ω => G ω α) ⊞₂ mollifier_function_construction S n (A γ) (fun ω => G ω γ)) ⊞₂
      cone_module_from_family S n (fun β : ne_pair_subtype α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun β ω => G ω β) hG
  have hu : ∀ β, mollifier_function_construction S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (cone_construction_forms_cone S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : ne_pair_subtype α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have h_nonneg_16 : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : ne_pair_subtype α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : ne_pair_subtype α γ ↪ σ)) := by
    simp [hαγ]
  simp only [cone_module_from_family]
  rw [huniv, independent_sum_insert convex_set_exists hnα (fun i _ => hu i), independent_sum_insert convex_set_exists h_nonneg_16 (fun i _ => hu i),
    convex_set_exists.sum_embedding_map _ (fun i _ => hu _), ← convex_set_exists.associativity_x (hu α) (hu γ) (convex_set_exists.finsum_mem_cone fun i _ => hu _)]
  rfl

omit [W.IsDense] in
private theorem split_preserves_property (hF : uniform_random_variable F) {α γ : σ} (hαγ : α ≠ γ) :
    uniform_random_variable (shifted_pair (fun ω (β : ne_pair_subtype α γ) => F ω β) (shifted_pair (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (ne_pair_subtype α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
    { toFun := fun g => (fun β => g β, (g α, g γ)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : Function.Surjective f := by
    rintro ⟨r, x, y⟩
    refine ⟨fun β => if h : β = α then x else if h' : β = γ then y else r ⟨β, h, h'⟩, ?_⟩
    refine Prod.ext (funext fun β => ?_) (Prod.ext ?_ ?_)
    · simp [f, β.2.1, β.2.2]
    · simp [f]
    · simp [f, hαγ.symm]
  exact hF.comp (surjective_add_hom_is_measurable f hs)

omit [W.IsDense] in
private theorem cone_update_preserves_independence (hF : uniform_random_variable F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
    uniform_random_variable fun ω => Function.update (F ω) α (F ω α + c * F ω γ) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h] }
  exact independent_family_measure.indep_equiv_map hF e

omit [W.IsDense] in
private theorem cone_indep_pair_vs_rest {Δ : Type} {Z : product_finite_type → Δ} (hF : uniform_random_variable F) (one_point_weighted_sum_probabilistic_independence_bounds : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (shifted_pair (fun ω => F ω α) (fun ω => F ω γ)) (shifted_pair Z (fun ω (β : ne_pair_subtype α γ) => F ω β)) := by
  have h' := (indep_pair_iff_probabilistic_independence_bounds_3.1 (split_preserves_property hF hαγ)).2.2
  have h : Indep Z (shifted_pair (fun ω (β : ne_pair_subtype α γ) => F ω β) (shifted_pair (fun ω => F ω α) (fun ω => F ω γ))) :=
    one_point_weighted_sum_probabilistic_independence_bounds.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [shifted_pair, e])
  exact (Indep.associativity_x h h').1.symm

private theorem cone_convolution_update_decomposition {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, decreasing_truncated_sequence_prop n (B β)) (hF : uniform_random_variable F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    cone_module_from_family S n B (fun ω => Function.update (F ω) α
      (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      cone_construction_cone_evaluation_decomposition_2 S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        cone_module_from_family S n (fun β : ne_pair_subtype α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [cone_decomposition_by_predicate S hB hαγ (cone_update_preserves_independence hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : ne_pair_subtype α γ) => Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : ne_pair_subtype α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

omit [W.IsDense] in
theorem cone_update_commutes {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : product_finite_type → σ → ZMod (p ^ n)) :
    cone_module_from_family S n (Function.update (Function.update A α a') γ c') G =
      cone_module_from_family S n (Function.update (Function.update A α (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' m))) γ
        (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c' m))) G := by
  unfold cone_module_from_family
  congr 1
  funext β
  rw [cone_expansion_nat_to_nnnnreal S, cone_expansion_nat_to_nnnnreal S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [idempotent_davenport_sieve_inequalities]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, idempotent_davenport_sieve_inequalities]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

omit [Fact p.Prime] [Fintype σ] in
theorem cone_truncated_update_cone_condition (hA : ∀ β, decreasing_truncated_sequence_prop n (A β)) {α γ : σ} (hαγ : α ≠ γ) {a' c' : ℕ → ℝ → ℝ≥0}
    (ha' : decreasing_truncated_sequence_prop n fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' m)) (hc' : decreasing_truncated_sequence_prop n fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c' m)) (β : σ) :
    decreasing_truncated_sequence_prop n (Function.update (Function.update A α (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' m))) γ
      (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c' m)) β) := by
  by_cases h2 : β = γ
  · rw [h2]
    simpa using hc'
  by_cases h1 : β = α
  · rw [h1]
    simpa [Function.update_of_ne hαγ] using ha'
  · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β

omit [Fact p.Prime] [Fintype σ] in
private theorem cone_doubly_updated_eq {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (β : σ) (i : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (Function.update (Function.update A α (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' m))) γ
      (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c' m)) β i) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (Function.update (Function.update A α a') γ c' β i) := by
  by_cases h2 : β = γ
  · rw [h2]
    simp [idempotent_davenport_sieve_inequalities]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, idempotent_davenport_sieve_inequalities]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem cone_projective_convolution_identity {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (h : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a (m + 1) μ ≤ c m μ) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (v : ℤ) :
    cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ (canonical_submodule_pair.slope_at_prime p v) =
      mollifier_function_construction S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ mollifier_function_construction S n c E₂ := by
  rw [cone_image_modular_invariance S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem cone_update_projective_eq_onepoint {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, decreasing_truncated_sequence_prop n (B β)) (hF : uniform_random_variable F) {α γ : σ}
    (hαγ : α ≠ γ) (h : ∀ m, ∀ μ ∈ open_interval_one_to_p p, B α (m + 1) μ ≤ B γ m μ) (v : ℤ) :
    cone_module_from_family S n B (fun ω => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ)) =
      cone_module_from_family S n B (fun ω => Function.update (F ω) α
        (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) (canonical_submodule_pair.slope_at_prime p v) ω)) := by
  have hE : uniform_random_variable (shifted_pair (fun ω => F ω α) (fun ω => F ω γ)) := independent_family_measure.pair_independent_snd (split_preserves_property hF hαγ)
  rw [cone_convolution_update_decomposition S hB hF hαγ, cone_decomposition_by_predicate S hB hαγ (cone_update_preserves_independence hF hαγ _),
    cone_projective_convolution_identity S (hB α) (hB γ) h hE v]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : ne_pair_subtype α γ) => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : ne_pair_subtype α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]

theorem cone_main_convolution_average_identity (hW : prime_interval_and_condition_prop) (hA : ∀ β, decreasing_truncated_sequence_prop n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : uniform_random_variable F) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) (s : ZMod p) :
    fibonacci_map_zmod_p p N (fun v => cone_module_from_family S n A (fun ω => Function.update (F ω) α (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s =
      (N.card : ℝ≥0) • cone_module_from_family S n (Function.update (Function.update A α (A α - cone_correction_term N.card (A α) (A γ))) γ (A γ + cone_correction_term N.card (A α) (A γ))) (fun ω => Function.update (F ω) α (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) ⊞₂ fibonacci_map_zmod_p p N y s := by
  have hu := split_preserves_property hF hαγ
  have hE : uniform_random_variable (shifted_pair (fun ω => F ω α) (fun ω => F ω γ)) := independent_family_measure.pair_independent_snd hu
  have h_extra_hypothesis_4 : uniform_random_variable fun ω (β : ne_pair_subtype α γ) => F ω β := independent_family_measure.indep_fst hu
  have hind := cone_indep_pair_vs_rest hF one_point_weighted_sum_probabilistic_independence_bounds hαγ
  have h_lin_indep_3 : Indep (fun ω (β : ne_pair_subtype α γ) => F ω β) Z :=
    one_point_weighted_sum_probabilistic_independence_bounds.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have h_twenty_over_r_lt_a : ∀ β : ne_pair_subtype α γ, decreasing_truncated_sequence_prop n (A β) := fun β => hA β
  have h_s_eq : is_nonpositive_on_special_set (cone_module_from_family S n (fun β : ne_pair_subtype α γ => A β) fun ω β => F ω β) := (transform_preserves_validity S h_twenty_over_r_lt_a).apply_satisfies _ h_extra_hypothesis_4
  have h_mem_span_4 : stabilizer_of_coloring (fun ω (β : ne_pair_subtype α γ) => F ω β) (cone_module_from_family S n (fun β : ne_pair_subtype α γ => A β) fun ω β => F ω β) :=
    transform_output_property S h_twenty_over_r_lt_a h_extra_hypothesis_4
  have h_mono_projection := h_mem_span_4.mono (independent_family_measure.indep_right Z (fun ω (β : ne_pair_subtype α γ) => F ω β))
  have hyf : ∀ v ∈ N, stabilizer_of_coloring (shifted_pair Z fun ω (β : ne_pair_subtype α γ) => F ω β) (y v) :=
    fun v boolean_component_weight => (hy v boolean_component_weight).mono (independent_family_measure.indep_left _ _)
  obtain ⟨ha', hc', -⟩ := cone_symmetric_reduction_cone hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, cone_module_from_family S n A (fun ω => Function.update (F ω) α
      (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      cone_construction_cone_evaluation_decomposition_2 S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((cone_module_from_family S n (fun β : ne_pair_subtype α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v boolean_component_weight
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ boolean_component_weight)
    | coe v =>
      rw [cone_convolution_update_decomposition S hA hF hαγ v]
      obtain ⟨h_exp_decay_bound, h_last_mul_zero⟩ := step_function_structure_matrix_step_filtration_foundations.cone_eval_properties S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (dist_add_indep_eq hind h_exp_decay_bound h_last_mul_zero h_mono_projection (hyf _ boolean_component_weight)).2.symm
  have hc := cone_averaging_identity S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (cone_module_from_family S n (fun β : ne_pair_subtype α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v boolean_component_weight => iterated_step.indep_add_mem h_mono_projection (hyf v boolean_component_weight)) (s : OnePoint (ZMod p))
  rw [lipschitz_homomorphism_fiber_function.sum_congr_fun N _ hL, hc, cone_independent_translation_average N h_lin_indep_3 h_s_eq h_mem_span_4 hy]
  have hX' : cone_construction_cone_evaluation_decomposition_2 S n (A α - cone_correction_term N.card (A α) (A γ)) (A γ + cone_correction_term N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) =
      cone_construction_cone_evaluation_decomposition_2 S n (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A α m - cone_correction_term N.card (A α) (A γ) m))
        (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A γ m + cone_correction_term N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) := by
    unfold cone_construction_cone_evaluation_decomposition_2 approximation_step_frobenius_approximation_convergence
    rw [cone_expansion_nat_to_nnnnreal S (A α - _), cone_expansion_nat_to_nnnnreal S (A γ + _)]
    rfl
  obtain ⟨x_upper_bound, h_cone_eval⟩ := step_function_structure_matrix_step_filtration_foundations.cone_eval_properties S ha' hc' hE (s : OnePoint (ZMod p))
  rw [hX', (dist_add_indep_eq hind (x_upper_bound.smul _) (iterated_step.scalar_mul_preserves_vanishing h_cone_eval _) (iterated_step.scalar_mul_preserves_vanishing h_mono_projection _)
    (product_mmf_pairing.construction_preserves_property_product_mmf_pairing hyf _)).2, ← smul_dist_add, cone_update_commutes S hαγ]
  have hB : ∀ β, decreasing_truncated_sequence_prop n (Function.update (Function.update A α
      (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((A α - cone_correction_term N.card (A α) (A γ)) m))) γ
      (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((A γ + cone_correction_term N.card (A α) (A γ)) m)) β) := by
    intro β
    by_cases h2 : β = γ
    · rw [h2]
      simpa using hc'
    by_cases h1 : β = α
    · rw [h1]
      simpa [Function.update_of_ne hαγ] using ha'
    · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β
  rw [cone_convolution_update_decomposition S hB hF hαγ s]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

theorem cone_main_convolution_second_moment (hW : prime_interval_and_condition_prop) (hA : ∀ β, decreasing_truncated_sequence_prop n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : uniform_random_variable F) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) (s : ZMod p) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_module_from_family S n A (fun ω => Function.update (F ω) α (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * ∑ β, cross_sum_p_adic p n ((Function.update (Function.update A α (A α - cone_correction_term N.card (A α) (A γ))) γ (A γ + cone_correction_term N.card (A α) (A γ))) β) ((Function.update (Function.update A α (A α - cone_correction_term N.card (A α) (A γ))) γ (A γ + cone_correction_term N.card (A α) (A γ))) β) + norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 := by
  obtain ⟨ha', hc', -⟩ := cone_symmetric_reduction_cone hW (hA α) (hA γ) hac hk hd
  have hB := cone_truncated_update_cone_condition (a' := A α - cone_correction_term N.card (A α) (A γ))
    (c' := A γ + cone_correction_term N.card (A α) (A γ)) hA hαγ ha' hc'
  have hU : uniform_random_variable fun ω => Function.update (F ω) α
      (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω) :=
    cone_update_preserves_independence hF hαγ ((s.val : ℕ) : ZMod (p ^ n))
  have hi : Indep (fun ω => Function.update (F ω) α
      (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) Z :=
    one_point_weighted_sum_probabilistic_independence_bounds.mono (fun ω ω' e => by simp only [one_point_linear_combo, e]) (fun _ _ e => e)
  rw [cone_main_convolution_average_identity S hW hA hαγ hac hk hd hN hF one_point_weighted_sum_probabilistic_independence_bounds hy s, cone_update_commutes S hαγ]
  have h0 := inner_indep_families_zero hi (((transform_preserves_validity S hB).apply_satisfies _ hU).smul (N.card : ℝ≥0)) (iterated_step.scalar_mul_preserves_vanishing (transform_output_property S hB hU) _)
    (product_mmf_pairing.construction_preserves_property_product_mmf_pairing hy (s : OnePoint (ZMod p)))
  rw [norm_sq_expansion, h0, norm_smul_nnreal, mul_pow, ← step_function_structure_matrix_step_filtration_foundations.self_inner_product, transform_inner_product_formula S hB hB hU]
  simp only [cross_sum_p_adic, cone_doubly_updated_eq hαγ, NNReal.coe_natCast]
  ring

end additive_combinatorics_sieve.Cone
