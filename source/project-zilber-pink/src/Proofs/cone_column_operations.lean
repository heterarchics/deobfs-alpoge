module
public import Proofs.cone_evaluation_bounds
public import Proofs.probabilistic_independence_4
import Proofs.cone_pair_construction
import Proofs.convolution_shift_compat_2
import Proofs.equidistribution_relabeling
import Proofs.pair_construction_order
import Proofs.finset_sum_pairing_identities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_column_entropy
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : saturation_set → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem rewrite_via (a : ℕ → ℝ → ℝ≥0) (E : saturation_set → ZMod (p ^ n)) :
    mollifier_function_construction S n a E = mollifier_function_construction S n (fun m => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m)) E := by
  have h : ∀ m, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m - a (m + 1)) = additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m) - additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1))) := by
    intro m
    funext μ
    simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator, Pi.sub_apply]
    split_ifs <;> simp
  unfold mollifier_function_construction
  congr 1
  funext m
  rw [h m]

omit [Fact p.Prime] in
theorem idempotent_cone_column_entropy (f : ℝ → ℝ≥0) : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) = additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f := by
  funext μ
  simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator]
  split_ifs <;> rfl

abbrev ne_two_subtype (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

theorem split_two_plus_rest (hA : ∀ β, decreasing_truncated_sequence_prop n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : saturation_set → σ → ZMod (p ^ n)}
    (hG : proper_analytic_action_data G) :
    cone_module_from_family S n A G = (mollifier_function_construction S n (A α) (fun ω => G ω α) ⊞₂ mollifier_function_construction S n (A γ) (fun ω => G ω γ)) ⊞₂
      cone_module_from_family S n (fun β : ne_two_subtype α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun β ω => G ω β) hG
  have hu : ∀ β, mollifier_function_construction S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (cone_construction_forms_cone S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : ne_two_subtype α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have h_nonneg_7 : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : ne_two_subtype α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : ne_two_subtype α γ ↪ σ)) := by
    simp [hαγ]
  simp only [cone_module_from_family]
  rw [huniv, weighted_avg_insert_decompose convex_set_exists hnα (fun i _ => hu i), weighted_avg_insert_decompose convex_set_exists h_nonneg_7 (fun i _ => hu i),
    convex_set_exists.sum_embedding_map _ (fun i _ => hu _), ← convex_set_exists.shift_associativity (hu α) (hu γ) (convex_set_exists.finsum_mem_cone fun i _ => hu _)]
  rfl

omit [W.IsDense] in
theorem nested (hF : proper_analytic_action_data F) {α γ : σ} (hαγ : α ≠ γ) :
    proper_analytic_action_data (pair_height_add (fun ω (β : ne_two_subtype α γ) => F ω β) (pair_height_add (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (ne_two_subtype α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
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
theorem cone_update_column_preserves_property (hF : proper_analytic_action_data F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
    proper_analytic_action_data fun ω => Function.update (F ω) α (F ω α + c * F ω γ) := by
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
  exact independent_family_measure.equiv_preserves_valid_config hF e

omit [W.IsDense] in
theorem cone_swap_columns_preserves_property (hF : proper_analytic_action_data F) (α γ : σ) : proper_analytic_action_data fun ω β => F ω (Equiv.swap α γ β) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g β => g (Equiv.swap α γ β)
      invFun := fun g β => g (Equiv.swap α γ β)
      left_inv := fun g => by funext β; simp
      right_inv := fun g => by funext β; simp }
  exact independent_family_measure.equiv_preserves_valid_config hF e

omit [W.IsDense] in
theorem cone_indep_preserved_under_column_split {Δ : Type} {Z : saturation_set → Δ} (hF : proper_analytic_action_data F) (one_point_weighted_sum_probabilistic_independence_bounds : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (pair_height_add (fun ω => F ω α) (fun ω => F ω γ)) (pair_height_add Z (fun ω (β : ne_two_subtype α γ) => F ω β)) := by
  have h' := (indep_pair_iff_probabilistic_independence_bounds_3.1 (nested hF hαγ)).2.2
  have h : Indep Z (pair_height_add (fun ω (β : ne_two_subtype α γ) => F ω β) (pair_height_add (fun ω => F ω α) (fun ω => F ω γ))) :=
    one_point_weighted_sum_probabilistic_independence_bounds.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [pair_height_add, e])
  exact (Indep.shift_associativity h h').1.symm

theorem cone_update_column_entropy_decomposition {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, decreasing_truncated_sequence_prop n (B β)) (hF : proper_analytic_action_data F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    cone_module_from_family S n B (fun ω => Function.update (F ω) α
      (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      cone_construction_cone_evaluation_decomposition_2 S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        cone_module_from_family S n (fun β : ne_two_subtype α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [split_two_plus_rest S hB hαγ (cone_update_column_preserves_property hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : ne_two_subtype α γ) =>
      Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : ne_two_subtype α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

theorem cone_swap_columns_entropy_decomposition {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, decreasing_truncated_sequence_prop n (B β)) (hF : proper_analytic_action_data F) {α γ : σ}
    (hαγ : α ≠ γ) :
    cone_module_from_family S n B (fun ω β => F ω (Equiv.swap α γ β)) =
      cone_construction_cone_evaluation_decomposition_2 S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty ⊞₂
        cone_module_from_family S n (fun β : ne_two_subtype α γ => B β) fun ω β => F ω β := by
  rw [split_two_plus_rest S hB hαγ (cone_swap_columns_preserves_property hF α γ)]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hr : (fun ω (β : ne_two_subtype α γ) => F ω (Equiv.swap α γ β)) = fun ω (β : ne_two_subtype α γ) => F ω β := by
    funext ω β
    rw [Equiv.swap_apply_of_ne_of_ne β.2.1 β.2.2]
  rw [hr]
  rfl

omit [W.IsDense] in
theorem cone_update_column_reduction_mod_p {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : saturation_set → σ → ZMod (p ^ n)) :
    cone_module_from_family S n (Function.update (Function.update A α a') γ c') G =
      cone_module_from_family S n (Function.update (Function.update A α (fun m => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a' m))) γ
        (fun m => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c' m))) G := by
  unfold cone_module_from_family
  congr 1
  funext β
  rw [rewrite_via S, rewrite_via S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [idempotent_cone_column_entropy]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, idempotent_cone_column_entropy]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem cone_main_entropy_identity (hW : prime_interval_and_condition_prop) (hA : ∀ β, decreasing_truncated_sequence_prop n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ support_interval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ support_interval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : proper_analytic_action_data F) {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) :
    fibonacci_map_zmod_p p N (fun v => cone_module_from_family S n A (fun ω => Function.update (F ω) α
        (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) OnePoint.infty =
      (N.card : ℝ≥0) • cone_module_from_family S n (Function.update (Function.update A α (A α - cone_correction_term N.card (A α) (A γ))) γ
        (A γ + cone_correction_term N.card (A α) (A γ))) (fun ω β => F ω (Equiv.swap α γ β)) ⊞₂
        fibonacci_map_zmod_p p N y OnePoint.infty := by
  have hu := nested hF hαγ
  have hE : proper_analytic_action_data (pair_height_add (fun ω => F ω α) (fun ω => F ω γ)) := independent_family_measure.pairwise_indep_proj_right hu
  have h_extra_hypothesis_5 : proper_analytic_action_data fun ω (β : ne_two_subtype α γ) => F ω β := independent_family_measure.joint_valid_implies_component_valid hu
  have hind := cone_indep_preserved_under_column_split hF one_point_weighted_sum_probabilistic_independence_bounds hαγ
  have h_lin_indep_6 : Indep (fun ω (β : ne_two_subtype α γ) => F ω β) Z :=
    one_point_weighted_sum_probabilistic_independence_bounds.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have h_twenty_over_r_lt_a : ∀ β : ne_two_subtype α γ, decreasing_truncated_sequence_prop n (A β) := fun β => hA β
  have h_s_eq_2 : is_nonpositive_on_special_set (cone_module_from_family S n (fun β : ne_two_subtype α γ => A β) fun ω β => F ω β) := (transform_preserves_validity S h_twenty_over_r_lt_a).valid_implies_well_formed _ h_extra_hypothesis_5
  have h_mem_span_4 : stabilizer_of_coloring (fun ω (β : ne_two_subtype α γ) => F ω β) (cone_module_from_family S n (fun β : ne_two_subtype α γ => A β) fun ω β => F ω β) :=
    transform_output_property S h_twenty_over_r_lt_a h_extra_hypothesis_5
  have h_mono_projection := h_mem_span_4.mono (independent_family_measure.Z_satisfies_property_with_shift Z (fun ω (β : ne_two_subtype α γ) => F ω β))
  have hyf : ∀ v ∈ N, stabilizer_of_coloring (pair_height_add Z fun ω (β : ne_two_subtype α γ) => F ω β) (y v) :=
    fun v boolean_component_weight => (hy v boolean_component_weight).mono (independent_family_measure.array_satisfies_property_with_shift _ _)
  obtain ⟨ha', hc', -⟩ := cone_symmetric_reduction_cone hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, cone_module_from_family S n A (fun ω => Function.update (F ω) α
      (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      cone_construction_cone_evaluation_decomposition_2 S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((cone_module_from_family S n (fun β : ne_two_subtype α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v boolean_component_weight
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ boolean_component_weight)
    | coe v =>
      rw [cone_update_column_entropy_decomposition S hA hF hαγ v]
      obtain ⟨h_exp_decay_bound, h_last_mul_zero⟩ := cone_eval_properties S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (dist_add_indep_eq hind h_exp_decay_bound h_last_mul_zero h_mono_projection (hyf _ boolean_component_weight)).2.symm
  have hc := cone_averaging_identity S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (cone_module_from_family S n (fun β : ne_two_subtype α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v boolean_component_weight => weight_data_structure_analytic_structural_axioms.predicate_closed_under_addition_sieve_projection_bounds h_mono_projection (hyf v boolean_component_weight)) OnePoint.infty
  rw [lipschitz_homomorphism_fiber_function.sum_map_congruence N _ hL, hc, cone_independent_translation_average N h_lin_indep_6 h_s_eq_2 h_mem_span_4 hy]
  have hX' : cone_construction_cone_evaluation_decomposition_2 S n (A α - cone_correction_term N.card (A α) (A γ)) (A γ + cone_correction_term N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty =
      cone_construction_cone_evaluation_decomposition_2 S n (fun m => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α m - cone_correction_term N.card (A α) (A γ) m))
        (fun m => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A γ m + cone_correction_term N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty := by
    unfold cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
    rw [rewrite_via S (A α - _), rewrite_via S (A γ + _)]
    rfl
  obtain ⟨x_upper_bound, h_cone_eval⟩ := cone_eval_properties S ha' hc' hE OnePoint.infty
  rw [hX', (dist_add_indep_eq hind (x_upper_bound.smul _) (weight_data_structure_analytic_structural_axioms.measurable_smul_closed h_cone_eval _) (weight_data_structure_analytic_structural_axioms.measurable_smul_closed h_mono_projection _)
    (product_mmf_pairing.construction_preserves_property_product_mmf_pairing hyf _)).2, ← box_equivariant, cone_update_column_reduction_mod_p S hαγ]
  have hB : ∀ β, decreasing_truncated_sequence_prop n (Function.update (Function.update A α
      (fun m => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A α - cone_correction_term N.card (A α) (A γ)) m))) γ
      (fun m => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((A γ + cone_correction_term N.card (A α) (A γ)) m)) β) := by
    intro β
    by_cases h2 : β = γ
    · rw [h2]
      simpa using hc'
    by_cases h1 : β = α
    · rw [h1]
      simpa [Function.update_of_ne hαγ] using ha'
    · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β
  rw [cone_swap_columns_entropy_decomposition S hB hF hαγ]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

end additive_combinatorics_sieve.Cone.cone_column_entropy
