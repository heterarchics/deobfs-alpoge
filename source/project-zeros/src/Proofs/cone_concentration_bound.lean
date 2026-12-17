module

public import Proofs.p_adic_cone_construction
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
import Proofs.inner_product_normed_cone
import Proofs.coboundary_measure_algebra
import Proofs.normed_cone_structure
import Proofs.inner_product_boxplus_ops
import Proofs.probabilistic_independence_bounds_4
import Proofs.group_action_independence
import Proofs.finset_sum_pair_ops
import Proofs.kernel_equivariance_local
import Proofs.independent_rename_partition
import Proofs.independent_family_props
import Proofs.vojta_zmod_two_decomposition
import Proofs.convex_cone_partial_sums
import Proofs.scalar_mult_order_preserving
import Proofs.pointwise_limit_ordering
import Proofs.scaled_sum_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem cone_concentration_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a α))
    (hb : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b α)) (hab : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, a α i μ ≤ b α i μ)
    {h : (product_finite_type → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ e : ℝ} (hδ : 0 ≤ δ)
    (h_bounded_poly : approx_pair_shift_probabilistic_independence_bounds_2 δ h (additive_combinatorics_sieve.Cone.cone_module_from_family S n b))
    (he : ∀ E : product_finite_type → σ → ZMod (p ^ n), uniform_random_variable E →
      inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E) (additive_combinatorics_sieve.Cone.cone_module_from_family S n a E) - inner_product_form (h E) (additive_combinatorics_sieve.Cone.cone_module_from_family S n a E) ≤ e) :
    approx_pair_shift_probabilistic_independence_bounds_2 (√(2 * e + 4 * δ * √(∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a α) (a α)))) (additive_combinatorics_sieve.Cone.cone_module_from_family S n a) h := by
  classical
  set P := additive_combinatorics_sieve.Cone.cone_module_from_family S n a
  set M := additive_combinatorics_sieve.Cone.cone_module_from_family S n b
  set N := √(∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a α) (a α)) with card_def_x
  have prime_count_in_interval : eqv_and_measurable_structure P := additive_combinatorics_sieve.Cone.transform_preserves_validity S ha
  have valuation_of_prime_power_times_element : eqv_and_measurable_structure M := additive_combinatorics_sieve.Cone.transform_preserves_validity S hb
  have h_closed_ball_prop : Le P P := additive_combinatorics_sieve.Cone.cone_monotone_in_A S ha ha fun _ _ _ _ => le_rfl
  have eq_inv_right : Le P M := additive_combinatorics_sieve.Cone.cone_monotone_in_A S ha hb hab
  have valuation_bound_submodule_2 : 0 ≤ N := Real.sqrt_nonneg _
  have norm_as_mv_polynomial : ∀ F : product_finite_type → σ → ZMod (p ^ n), uniform_random_variable F → norm_from_origin (P F) = N := by
    intro F hF
    have h2 : norm_from_origin (P F) ^ 2 = ∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a α) (a α) := by
      rw [← normed_smul_metric_space.norm_sq_eq_sq_norm]; exact additive_combinatorics_sieve.Cone.transform_inner_product_formula S ha ha hF
    rw [card_def_x, ← h2, Real.sqrt_sq (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)]
  have hba : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n ((b + a) α) := fun α => by
    obtain ⟨m1, ⟨sl2_triple_module_conversion, h1⟩, d1, derivation_pair_in_closure⟩ := hb α
    obtain ⟨double_poly_map, ⟨etale_lifting, h2⟩, d2, total_scale⟩ := ha α
    refine ⟨fun m => (m1 m).add (double_poly_map m), ⟨sl2_triple_module_conversion + etale_lifting, fun m μ => add_le_add (h1 m μ) (h2 m μ)⟩,
      fun m μ => add_le_add (d1 m μ) (d2 m μ), fun m hm => ?_⟩
    simp only [Pi.add_apply, derivation_pair_in_closure m hm, total_scale m hm, add_zero]
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ α, ∀ μ ∈ open_interval_one_to_p p, a α 0 μ ≤ K := by
    choose c hc using fun α => (ha α).2.1
    exact ⟨∑ α, c α, fun α μ _ =>
      (hc α 0 μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  have h_intro_var_26 : Le P fun F => K • kernel_quotient_path_construction W F := additive_combinatorics_sieve.Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 S ha hK
  have h_finite_place_log : eqv_and_measurable_structure fun F : product_finite_type → σ → ZMod (p ^ n) => K • kernel_quotient_path_construction W F := entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing.scalar_mult_preserves_equidistribution constant_map_is_equimeasurable K
  have h_reindex_eq_4 : ∀ {Γ₁ : Type} (Z : product_finite_type → Γ₁), probabilistic_independence_bounds.stabilizer_of_coloring Z (0 : W.M.F) := by
    intro Γ₁ Z g _
    calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
      _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
      _ = 0 := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
  have h_nonpositive_10 : probabilistic_independence_bounds.is_nonpositive_on_special_set (0 : W.M.F) := by
    intro q _
    exact (normed_smul_metric_space.zero_cone_shift_subtraction_properties q).le
  have box_projection_property : ∀ {Γ₁ Γ₂ : Type} (X : product_finite_type → Γ₁) (f : Γ₁ → Γ₂), measurable_wrt (fun ω => f (X ω)) X := by
    intro Γ₁ Γ₂ X f ω ω' hω
    exact congrArg f hω
  have m_theorem : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : product_finite_type → Γ₁} {Z' : product_finite_type → Γ₂}, Indep Z Z' →
      ∀ {x x' y : W.M.F}, probabilistic_independence_bounds.is_nonpositive_on_special_set x → probabilistic_independence_bounds.is_nonpositive_on_special_set x' → probabilistic_independence_bounds.is_nonpositive_on_special_set (x ⊞₂ x') →
      probabilistic_independence_bounds.stabilizer_of_coloring Z x → probabilistic_independence_bounds.stabilizer_of_coloring Z x' → probabilistic_independence_bounds.stabilizer_of_coloring Z' y → (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x x' y hx hx' hxx fx fx' successor_x
    have := (pythagorean_indep_families hi hx hx' hxx fx fx' successor_x (h_reindex_eq_4 Z')).2.2
    simpa only [normed_smul_metric_space.op_zero_right] using this
  have indep_product_fintype : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : product_finite_type → Γ₁} {Z' : product_finite_type → Γ₂}, Indep Z Z' →
      ∀ {x y y' : W.M.F}, probabilistic_independence_bounds.is_nonpositive_on_special_set x → probabilistic_independence_bounds.stabilizer_of_coloring Z x → probabilistic_independence_bounds.stabilizer_of_coloring Z' y →
      probabilistic_independence_bounds.stabilizer_of_coloring Z' y' → (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x y y' hx fx successor_x h_exists_5
    have hx0 : probabilistic_independence_bounds.is_nonpositive_on_special_set (x ⊞₂ 0) := by rwa [normed_smul_metric_space.op_zero_right x]
    have := (pythagorean_indep_families hi hx h_nonpositive_10 hx0 fx (h_reindex_eq_4 Z) successor_x h_exists_5).2.2
    simpa only [normed_smul_metric_space.op_zero_right, normed_smul_metric_space.midpoint_zero_left] using this
  rw [delta_approx_iff_pointwise]
  intro T hT
  obtain ⟨G, hG, subordinate_pair⟩ := exists_independent_rename ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) hT.1
  have descent_approximation_framework : uniform_random_variable (shifted_pair G T) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hG, hT, subordinate_pair⟩
  have mk : ∀ {Δ : Type} [Fintype Δ] [AddCommGroup Δ]
      (f : ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) × (σ → ZMod (p ^ n)) → Δ),
      (∀ x y, f (x + y) = f x + f y) → Function.Surjective f → uniform_random_variable fun ω => f (G ω, T ω) :=
    fun f hf hs => entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence.indep_map_bijective descent_approximation_framework f hf hs
  set B : product_finite_type → σ → ZMod (p ^ n) := fun ω => (G ω).1
  set R : product_finite_type → σ → ZMod (p ^ n) := fun ω => (G ω).2
  set B₀ : product_finite_type → σ → ZMod (p ^ n) := fun ω => B ω - R ω
  set T₀ : product_finite_type → σ → ZMod (p ^ n) := fun ω => R ω + T ω
  set B' : product_finite_type → σ → ZMod (p ^ n) := fun ω => B ω + T ω
  have shifted_action_data_3 : uniform_random_variable (shifted_pair B T) := mk (fun q => (q.1.1, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have shifted_action_data_2 : uniform_random_variable (shifted_pair T R) := mk (fun q => (q.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.2), y.1), by ext <;> simp⟩
  have h_shifted_pair_action : uniform_random_variable (shifted_pair R T) := mk (fun q => (q.1.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1), y.2), by ext <;> simp⟩
  have shifted_pair_action_data : uniform_random_variable (shifted_pair T₀ T) := mk (fun q => (q.1.2 + q.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1 - y.2), y.2), by ext <;> simp⟩
  have h_proper_analytic_8 : uniform_random_variable (shifted_pair B₀ R) := mk (fun q => (q.1.1 - q.1.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1 + y.2, y.2), 0), by ext <;> simp⟩
  have h_proper_action_23 : uniform_random_variable (shifted_pair B₀ T₀) := mk (fun q => (q.1.1 - q.1.2, q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have shifted_pair_action : uniform_random_variable (shifted_pair R (shifted_pair B₀ T₀)) := mk (fun q => (q.1.2, (q.1.1 - q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1 + y.1, y.1), y.2.2 - y.1), by ext <;> simp⟩
  have proper_analytic_data_13 : uniform_random_variable (shifted_pair (shifted_pair B₀ R) T₀) := mk (fun q => ((q.1.1 - q.1.2, q.1.2), q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1 + y.1.2, y.1.2), y.2 - y.1.2), by ext <;> simp⟩
  have shifted_action : uniform_random_variable (shifted_pair B (shifted_pair R T₀)) := mk (fun q => (q.1.1, (q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2 - y.2.1), by ext <;> simp⟩
  have shifted_pair_proper : uniform_random_variable (shifted_pair B (shifted_pair R T)) := mk (fun q => (q.1.1, (q.1.2, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2), by ext <;> simp⟩
  have proper_analytic_data_5 : uniform_random_variable (shifted_pair (shifted_pair T R) B') := mk (fun q => ((q.2, q.1.2), q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1.1, y.1.2), y.1.1), by ext <;> simp⟩
  have shifted_action_2 : uniform_random_variable (shifted_pair T B') := mk (fun q => (q.2, q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1, 0), y.1), by ext <;> simp⟩
  have h_proper_analytic_49 : uniform_random_variable (shifted_pair R (shifted_pair B T)) := mk (fun q => (q.1.2, (q.1.1, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1, y.1), y.2.2), by ext <;> simp⟩
  have h_shifted_pair_data : uniform_random_variable (shifted_pair (shifted_pair B T) R) := mk (fun q => ((q.1.1, q.2), q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1, y.2), y.1.2), by ext <;> simp⟩
  have proper_analytic_action_30 : uniform_random_variable (shifted_pair (shifted_pair B R) T) := descent_approximation_framework
  have hB : uniform_random_variable B := (indep_pair_iff_probabilistic_independence_bounds_3.mp shifted_action_data_3).1
  have h_indep_b_t : Indep B T := (indep_pair_iff_probabilistic_independence_bounds_3.mp shifted_action_data_3).2.2
  have hR : uniform_random_variable R := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_shifted_pair_action).1
  have indep_from_prob_bounds : Indep R T := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_shifted_pair_action).2.2
  have hB₀ : uniform_random_variable B₀ := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_proper_analytic_8).1
  have hT₀ : uniform_random_variable T₀ := (indep_pair_iff_probabilistic_independence_bounds_3.mp shifted_pair_action_data).1
  have hB' : uniform_random_variable B' := (indep_pair_iff_probabilistic_independence_bounds_3.mp shifted_action_2).2.1
  have h_indep_pair_2 : Indep T B' := (indep_pair_iff_probabilistic_independence_bounds_3.mp shifted_action_2).2.2
  have prob_independence_2 := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_proper_action_23).2.2
  have h_indep_bound_9 := (indep_pair_iff_probabilistic_independence_bounds_3.mp shifted_pair_action).2.2
  have h_prob_indep_3 := (indep_pair_iff_probabilistic_independence_bounds_3.mp proper_analytic_data_13).2.2
  have prob_indep_bound_5 := (indep_pair_iff_probabilistic_independence_bounds_3.mp shifted_action).2.2
  have h_indep_pair_bound_2 := (indep_pair_iff_probabilistic_independence_bounds_3.mp shifted_pair_proper).2.2
  have h_prob_indep_16 := (indep_pair_iff_probabilistic_independence_bounds_3.mp proper_analytic_action_30).2.2
  have h_prob_indep_bound_2 := (indep_pair_iff_probabilistic_independence_bounds_3.mp proper_analytic_data_5).2.2
  have h_indep_prob := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_proper_analytic_49).2.2
  have prob_indep_bound := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_shifted_pair_data).2.2
  have polynomial_expression_quadratic_form_packing_bounds : ∀ F : product_finite_type → σ → ZMod (p ^ n), uniform_random_variable F → probabilistic_independence_bounds.stabilizer_of_coloring F (P F) := fun F hF => prime_count_in_interval.eqv.span_implies hF
  have quadratic_form_expr : ∀ F : product_finite_type → σ → ZMod (p ^ n), uniform_random_variable F → probabilistic_independence_bounds.stabilizer_of_coloring F (M F) := fun F hF => valuation_of_prime_power_times_element.eqv.span_implies hF
  have main_upper_bound_expression : ∀ F : product_finite_type → σ → ZMod (p ^ n), uniform_random_variable F → probabilistic_independence_bounds.stabilizer_of_coloring F (K • kernel_quotient_path_construction W F) :=
    fun F hF => h_finite_place_log.eqv.span_implies hF
  have fintype_instance : ∀ F : product_finite_type → σ → ZMod (p ^ n), uniform_random_variable F → probabilistic_independence_bounds.is_nonpositive_on_special_set (P F) := fun F hF => prime_count_in_interval.apply_satisfies F hF
  have iM : ∀ F : product_finite_type → σ → ZMod (p ^ n), uniform_random_variable F → probabilistic_independence_bounds.is_nonpositive_on_special_set (M F) := fun F hF => valuation_of_prime_power_times_element.apply_satisfies F hF
  have residue_field_alg_inst : ∀ F : product_finite_type → σ → ZMod (p ^ n), uniform_random_variable F → probabilistic_independence_bounds.is_nonpositive_on_special_set (K • kernel_quotient_path_construction W F) :=
    fun F hF => h_finite_place_log.apply_satisfies F hF
  have vanishing_condition_set : probabilistic_independence_bounds.stabilizer_of_coloring T (h T) := hh.span_implies hT
  have h_stabilizer_fixed_pt_18 : probabilistic_independence_bounds.stabilizer_of_coloring T₀ (h T₀) := hh.span_implies hT₀
  have hA : N ^ 2 + ∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (b α) (a α) - e ≤
      inner_product_form ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) := by
    have h_stabilizer_fixed_pt_12 : probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair B₀ T₀) (P B₀) := (polynomial_expression_quadratic_form_packing_bounds B₀ hB₀).mono (box_projection_property (shifted_pair B₀ T₀) Prod.fst)
    have stabilizer_of_fixed_pt : probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair B₀ T₀) (P T₀) := (polynomial_expression_quadratic_form_packing_bounds T₀ hT₀).mono (box_projection_property (shifted_pair B₀ T₀) Prod.snd)
    have stabilizer_fixed_pt_3 : probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair B₀ T₀) (h T₀) := h_stabilizer_fixed_pt_18.mono (box_projection_property (shifted_pair B₀ T₀) Prod.snd)
    have e1 : inner_product_form ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) = inner_product_form (P B₀ ⊞₂ h T₀) (P B₀ ⊞₂ P T₀) := by
      rw [normed_smul_metric_space.op_commutativity (P B₀ ⊞₂ h T₀) (M R)]
      exact modular_pair_constructions.indep_add_left_cancels h_indep_bound_9 (iM R hR) (quadratic_form_expr R hR) (weighted_triple_approximation.indep_add_mem h_stabilizer_fixed_pt_12 stabilizer_fixed_pt_3)
        (weighted_triple_approximation.indep_add_mem h_stabilizer_fixed_pt_12 stabilizer_of_fixed_pt)
    have e2 : inner_product_form (P B₀) (h T₀) = 0 := by
      have := modular_pair_constructions.indep_add_left_cancels prob_independence_2 (fintype_instance B₀ hB₀) (polynomial_expression_quadratic_form_packing_bounds B₀ hB₀) (h_reindex_eq_4 T₀) h_stabilizer_fixed_pt_18
      rwa [normed_smul_metric_space.op_zero_right (P B₀), normed_smul_metric_space.zero_cone_shift_subtraction_properties] at this
    have eval_rename_sum_inr_eq_aeval_map : inner_product_form (P B₀ ⊞₂ h T₀) (P B₀) = N ^ 2 := by
      rw [normed_smul_metric_space.inner_symm_normed_cone_structure, normed_smul_metric_space.inner_product_identities.inner_op_left, e2, norm_as_mv_polynomial B₀ hB₀, add_zero]
    have bounded_rational_projection_from_linear_map : inner_product_form (P B₀ ⊞₂ h T₀) (P T₀) = inner_product_form (h T₀) (P T₀) :=
      modular_pair_constructions.indep_add_left_cancels prob_independence_2 (fintype_instance B₀ hB₀) (polynomial_expression_quadratic_form_packing_bounds B₀ hB₀) h_stabilizer_fixed_pt_18 (polynomial_expression_quadratic_form_packing_bounds T₀ hT₀)
    have bounded_height_and_index_main_implication := he T₀ hT₀
    have nonzero_weight_existence_main_implication_chains_2 : inner_product_form (M T₀) (P T₀) = ∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (b α) (a α) := additive_combinatorics_sieve.Cone.transform_inner_product_formula S hb ha hT₀
    have h_weight := normed_smul_metric_space.additive_pairing (P B₀ ⊞₂ h T₀) (P B₀) (P T₀)
    linarith
  have bilinear_axioms : dist ((P B₀ ⊞₂ h T₀) ⊞₂ M R) ((P B ⊞₂ h T) ⊞₂ M R) ≤ δ := by
    have eB : (fun ω => B₀ ω + R ω) = B :=
      funext fun ω => show B ω - R ω + R ω = B ω from sub_add_cancel _ _
    have eT : (fun ω => T ω + R ω) = T₀ :=
      funext fun ω => show T ω + R ω = R ω + T ω from add_comm _ _
    have hle : P B ⊞₂ M R = P B₀ ⊞₂ M R := by rw [← eB]; exact eq_inv_right B₀ R h_proper_analytic_8
    have alg_hom_result : dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) ≤ δ := by rw [← eT]; exact h_bounded_poly T R shifted_action_data_2
    have r1 : (P B₀ ⊞₂ h T₀) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T₀) := by
      rw [m_theorem h_prob_indep_3 (fintype_instance B₀ hB₀) (iM R hR) (entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing.sum_of_eqv_elements_is_eqv prime_count_in_interval valuation_of_prime_power_times_element h_proper_analytic_8)
        ((polynomial_expression_quadratic_form_packing_bounds B₀ hB₀).mono (box_projection_property (shifted_pair B₀ R) Prod.fst)) ((quadratic_form_expr R hR).mono (box_projection_property (shifted_pair B₀ R) Prod.snd)) h_stabilizer_fixed_pt_18, ← hle]
      exact indep_product_fintype prob_indep_bound_5 (fintype_instance B hB) (polynomial_expression_quadratic_form_packing_bounds B hB) ((quadratic_form_expr R hR).mono (box_projection_property (shifted_pair R T₀) Prod.fst))
        (h_stabilizer_fixed_pt_18.mono (box_projection_property (shifted_pair R T₀) Prod.snd))
    have r2 : (P B ⊞₂ h T) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T) := by
      rw [m_theorem h_prob_indep_16 (fintype_instance B hB) (iM R hR) (entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing.sum_of_eqv_elements_is_eqv prime_count_in_interval valuation_of_prime_power_times_element (indep_pair_iff_probabilistic_independence_bounds_3.mp proper_analytic_action_30).1)
        ((polynomial_expression_quadratic_form_packing_bounds B hB).mono (box_projection_property (shifted_pair B R) Prod.fst)) ((quadratic_form_expr R hR).mono (box_projection_property (shifted_pair B R) Prod.snd)) vanishing_condition_set]
      exact indep_product_fintype h_indep_pair_bound_2 (fintype_instance B hB) (polynomial_expression_quadratic_form_packing_bounds B hB) ((quadratic_form_expr R hR).mono (box_projection_property (shifted_pair R T) Prod.fst))
        (vanishing_condition_set.mono (box_projection_property (shifted_pair R T) Prod.snd))
    rw [r1, r2]
    calc dist (P B ⊞₂ (M R ⊞₂ h T₀)) (P B ⊞₂ (M R ⊞₂ h T))
        ≤ dist (P B) (P B) + dist (M R ⊞₂ h T₀) (M R ⊞₂ h T) := normed_smul_metric_space.op_lipschitz _ _ _ _
      _ = dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) := by
          rw [dist_self, zero_add, normed_smul_metric_space.op_commutativity (M R) (h T₀), normed_smul_metric_space.op_commutativity (M R) (h T)]
      _ ≤ δ := alg_hom_result
  have h_intro_23 : P B₀ ⊞₂ P T₀ = P T₀ ⊞₂ P B' := by
    have lin_comb_identity : (fun ω => B₀ ω + T₀ ω) = B' :=
      funext fun ω => show B ω - R ω + (R ω + T ω) = B ω + T ω by abel
    rw [normed_smul_metric_space.op_commutativity (P T₀) (P B'), ← lin_comb_identity]
    exact (h_closed_ball_prop B₀ T₀ h_proper_action_23).symm
  have h_intro_var_4 : (P T₀ ⊞₂ P B') ⊞₂ K • kernel_quotient_path_construction W (shifted_pair B T) = (P R ⊞₂ P B') ⊞₂ K • kernel_quotient_path_construction W (shifted_pair B T) := by
    have existence_of_differentiable_determinant_function : Setoid.ker (shifted_pair B T) = Setoid.ker (shifted_pair T B') := by
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def]
      constructor
      · intro h1
        have h2 : B ω = B ω' ∧ T ω = T ω' := Prod.mk.inj h1
        show (T ω, B ω + T ω) = (T ω', B ω' + T ω')
        rw [h2.1, h2.2]
      · intro h1
        have h2 : T ω = T ω' ∧ B ω + T ω = B ω' + T ω' := Prod.mk.inj h1
        have h3 := h2.2
        rw [← h2.1] at h3
        show (B ω, T ω) = (B ω', T ω')
        rw [add_right_cancel h3, h2.1]
    have hF : kernel_quotient_path_construction W (shifted_pair B T) = kernel_quotient_path_construction W (shifted_pair T B') := by unfold kernel_quotient_path_construction; rw [existence_of_differentiable_determinant_function]
    have h_kernel_bound_2 : kernel_quotient_path_construction W (shifted_pair T B') = kernel_quotient_path_construction W T ⊞₂ kernel_quotient_path_construction W B' := (indep_pair_map_add_and_orthogonal h_indep_pair_2).1
    have lie_algebra_padic : probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair T R) (K • kernel_quotient_path_construction W T) := (main_upper_bound_expression T hT).mono (box_projection_property (shifted_pair T R) Prod.fst)
    have n1 := pythagorean_indep_families h_prob_indep_bound_2 (fintype_instance T₀ hT₀) (residue_field_alg_inst T hT) (entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing.sum_of_eqv_elements_is_eqv prime_count_in_interval h_finite_place_log shifted_pair_action_data)
      ((polynomial_expression_quadratic_form_packing_bounds T₀ hT₀).mono (box_projection_property (shifted_pair T R) fun q => q.2 + q.1)) lie_algebra_padic (polynomial_expression_quadratic_form_packing_bounds B' hB') (main_upper_bound_expression B' hB')
    have composite_ceil := pythagorean_indep_families h_prob_indep_bound_2 (fintype_instance R hR) (residue_field_alg_inst T hT) (entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing.sum_of_eqv_elements_is_eqv prime_count_in_interval h_finite_place_log h_shifted_pair_action)
      ((polynomial_expression_quadratic_form_packing_bounds R hR).mono (box_projection_property (shifted_pair T R) Prod.snd)) lie_algebra_padic (polynomial_expression_quadratic_form_packing_bounds B' hB') (main_upper_bound_expression B' hB')
    have h_approx_cond_14 : P T₀ ⊞₂ K • kernel_quotient_path_construction W T = P R ⊞₂ K • kernel_quotient_path_construction W T := le_implies_shift_invariance prime_count_in_interval.eqv h_intro_var_26 hR indep_from_prob_bounds id
    rw [hF, h_kernel_bound_2, normed_smul_metric_space.smul_dist_add, n1.2.2, composite_ceil.2.2, h_approx_cond_14]
  obtain ⟨matrix_block_diagonal_support, hb_cast_k, eval_linear_fiber_at_infinity⟩ := uniform_random_variable.indep_implies_exists_basis shifted_action_data_3 prob_indep_bound
  have h_aeval_zero_2 : Loc (shifted_pair B T) := shifted_action_data_3.1
  have h_sym_transfer := coboundary_measure_closed_under_box_sum hb_cast_k h_aeval_zero_2
    (coboundary_measure_closed_under_box_sum hb_cast_k h_aeval_zero_2 (coboundary_measure_membership hb_cast_k ((polynomial_expression_quadratic_form_packing_bounds B hB).mono (box_projection_property (shifted_pair B T) Prod.fst)))
      (coboundary_measure_membership hb_cast_k (vanishing_condition_set.mono (box_projection_property (shifted_pair B T) Prod.snd))))
    (coboundary_measure_membership_alt hb_cast_k ((quadratic_form_expr R hR).sqrt_2 eval_linear_fiber_at_infinity))
  have bilinear_subadditivity_2 := coboundary_measure_closed_under_box_sum hb_cast_k h_aeval_zero_2 (coboundary_measure_membership_alt hb_cast_k ((polynomial_expression_quadratic_form_packing_bounds R hR).sqrt_2 eval_linear_fiber_at_infinity))
    (coboundary_measure_membership hb_cast_k ((polynomial_expression_quadratic_form_packing_bounds B' hB').mono (box_projection_property (shifted_pair B T) fun q => q.1 + q.2)))
  have h_intro_var_9 := coboundary_measure_linearity hb_cast_k h_aeval_zero_2 h_sym_transfer bilinear_subadditivity_2 K
  have hβ : inner_product_form ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') ≤ inner_product_form ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') := by
    have i_two_ge_one := normed_smul_metric_space.additive_pairing ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') (K • kernel_quotient_path_construction W (shifted_pair B T))
    rw [h_intro_var_4, h_intro_var_9, normed_smul_metric_space.inner_smul_right_normed_cone_structure] at i_two_ge_one
    linarith
  have h_intro_var_2 : inner_product_form ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') =
      inner_product_form (P B ⊞₂ h T) (P B') + ∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (b α) (a α) := by
    have h_independence_bound : probabilistic_independence_bounds.is_nonpositive_on_special_set (M R ⊞₂ P R) := by
      have := (additive_combinatorics_sieve.Cone.transform_preserves_validity S hba).apply_satisfies R hR
      rwa [additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S hb ha hR] at this
    have degree_triple := pythagorean_indep_families h_indep_prob (iM R hR) (fintype_instance R hR) h_independence_bound (quadratic_form_expr R hR) (polynomial_expression_quadratic_form_packing_bounds R hR)
      (weighted_triple_approximation.indep_add_mem ((polynomial_expression_quadratic_form_packing_bounds B hB).mono (box_projection_property (shifted_pair B T) Prod.fst)) (vanishing_condition_set.mono (box_projection_property (shifted_pair B T) Prod.snd)))
      ((polynomial_expression_quadratic_form_packing_bounds B' hB').mono (box_projection_property (shifted_pair B T) fun q => q.1 + q.2))
    have nonzero_weight_existence_main_implication_chains_2 : inner_product_form (M R) (P R) = ∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (b α) (a α) := additive_combinatorics_sieve.Cone.transform_inner_product_formula S hb ha hR
    rw [normed_smul_metric_space.op_commutativity (P B ⊞₂ h T) (M R), degree_triple.2.1, nonzero_weight_existence_main_implication_chains_2]
    ring
  have derivation_pair_in_closure : inner_product_form (P B) (h T) = 0 := by
    have := modular_pair_constructions.indep_add_left_cancels h_indep_b_t (fintype_instance B hB) (polynomial_expression_quadratic_form_packing_bounds B hB) (h_reindex_eq_4 T) vanishing_condition_set
    rwa [normed_smul_metric_space.op_zero_right (P B), normed_smul_metric_space.zero_cone_shift_subtraction_properties] at this
  have total_scale : inner_product_form (P B') (h T) = 0 := by
    have := modular_pair_constructions.indep_add_left_cancels h_indep_pair_2.symm (fintype_instance B' hB') (polynomial_expression_quadratic_form_packing_bounds B' hB') (h_reindex_eq_4 T) vanishing_condition_set
    rwa [normed_smul_metric_space.op_zero_right (P B'), normed_smul_metric_space.zero_cone_shift_subtraction_properties] at this
  have h_log_height_2 : inner_product_form (P B ⊞₂ h T) (h T) = norm_from_origin (h T) ^ 2 := by
    rw [modular_pair_constructions.indep_add_left_cancels h_indep_b_t (fintype_instance B hB) (polynomial_expression_quadratic_form_packing_bounds B hB) vanishing_condition_set vanishing_condition_set, normed_smul_metric_space.norm_sq_eq_sq_norm]
  have param_b_n_k_product : norm_from_origin (P B ⊞₂ h T) ^ 2 = N ^ 2 + norm_from_origin (h T) ^ 2 := by
    rw [normed_smul_metric_space.norm_sq_expansion, derivation_pair_in_closure, norm_as_mv_polynomial B hB]; ring
  have parameter_phi_prime : norm_from_origin (P B' ⊞₂ h T) ^ 2 = N ^ 2 + norm_from_origin (h T) ^ 2 := by
    rw [normed_smul_metric_space.norm_sq_expansion, total_scale, norm_as_mv_polynomial B' hB']; ring
  have hS0 : norm_from_origin (P B₀ ⊞₂ P T₀) ≤ 2 * N := by
    have h0 := normed_smul_metric_space.op_lipschitz (P B₀) (P T₀) 0 0
    rw [normed_smul_metric_space.op_zero_right (0 : W.M.F)] at h0
    have e1 : dist (P B₀) 0 = N := norm_as_mv_polynomial B₀ hB₀
    have e2 : dist (P T₀) 0 = N := norm_as_mv_polynomial T₀ hT₀
    have eval_rename_sum_inr_eq_aeval_map : norm_from_origin (P B₀ ⊞₂ P T₀) = dist (P B₀ ⊞₂ P T₀) 0 := rfl
    linarith
  have hCS : inner_product_form (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R) - inner_product_form (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) ≤
      2 * N * δ :=
    (normed_smul_metric_space.inner_lipschitz_in_second_arg _ _ _).trans (mul_le_mul hS0 bilinear_axioms dist_nonneg (by linarith))
  have c1 := normed_smul_metric_space.inner_symm_normed_cone_structure (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R)
  have c2 : inner_product_form (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) = inner_product_form ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') := by
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure, h_intro_23]
  have h_le_y_prime := normed_smul_metric_space.additive_pairing (P B ⊞₂ h T) (P B') (h T)
  have hd : dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2 ≤ 2 * e + 4 * δ * N := by
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, param_b_n_k_product, parameter_phi_prime, normed_smul_metric_space.inner_symm_normed_cone_structure]
    linarith
  refine delta_approx_from_dist_bound prime_count_in_interval.eqv vanishing_condition_set hB h_indep_b_t ?_
  show dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ≤ √(2 * e + 4 * δ * N)
  calc dist (P B' ⊞₂ h T) (P B ⊞₂ h T) = √(dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(2 * e + 4 * δ * N) := Real.sqrt_le_sqrt hd

end spectral_character_approximation.truncation_cone_approximation
