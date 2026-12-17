module
public import Proofs.coprime_shift_decomposition
public import Proofs.separated_section
import Proofs.one_point_coprime_lift

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem preserves_property_R_under_unit_action (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) {x : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations x R) : is_step_function_matrix_step_filtration_foundations (unit_action_on_F u x) R := by
  obtain ⟨hint, htop, hbot⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [equiv_step_commutes, equiv_step_commutes, hint a]
  · rw [equiv_step_commutes, htop]
    exact finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 le_top (unit_action_preserves_card u _).ge
  · rw [equiv_step_commutes, hbot, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot]

theorem scaled_element_satisfies_relation {S : sl2f_structure M} {m : ℕ} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m) (n : ℕ) (l : OnePoint K) :
    is_step_function_matrix_step_filtration_foundations (((2 * n : ℕ) : ℝ≥0) • S.sl2f_apply_one_point l) (2 * n * m) := by
  rw [sl2f_structure.sl2f_apply_one_point, ← equiv_smul_compat]
  exact preserves_property_R_under_unit_action _ (hS.eval_point_bounded_by_kR n)

theorem eval_of_scaled_equals_eval_of_original (S : sl2f_structure M) (l : OnePoint K) : p_adic_norm_formula (S.sl2f_apply_one_point l) = p_adic_norm_formula S.toorthogonal_decomposition_probabilistic_independence_bounds.p_in_weight_set := by
  have h := equiv_preserves_metric (S.ρ (sl2f_of_one_point l)) S.toorthogonal_decomposition_probabilistic_independence_bounds.p_in_weight_set S.toorthogonal_decomposition_probabilistic_independence_bounds.p_in_weight_set
  rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at h
  exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem sum_equals_diagonal_eval [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = proportional_entries_from p v) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M)
    (D : matrix_step_function_data_structure M C.card) (hg : ∀ v, D.g v = one_point_matrix_matrix_step_filtration_foundations (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (proportional_entries_from p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p (C.map (proportional_entries_from p)) z (proportional_entries_from p s) = D.prime_power_vanishing.box_sum_over_finite_set (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • proportional_entries_from (K := K) p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  have key := sum_gl_invariant (p := p) (N := (C.map (proportional_entries_from p)).image (γ⁻¹ • ·)) (z := fun v => z (γ • v))
    (s := ((b s : K) : OnePoint K)) γ
  simp only [Finset.image_image, Function.comp_def, smul_inv_smul, Finset.image_id', hb] at key
  rw [key, zeta_equals_divisor_eval_general (p := p) (D := D) (nd := fun v => (b (C.equivFin.symm v) : OnePoint K))]
  · rfl
  · intro w
    simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨v, boolean_component_weight, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨v, boolean_component_weight⟩, by simp [back]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm i).2, rfl⟩, back _⟩
  · intro v
    simp [matrix_step_function_data_structure.linear_combination_of_evaluations, hg, one_point_matrix_matrix_step_filtration_foundations, scaled_y0]
  · intro v
    simp [hz, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem diagram_data_existence (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) (hz : ∀ v ∈ C, ∃ R, is_step_function_matrix_step_filtration_foundations (z (proportional_entries_from p v)) R) : ∃ D : matrix_step_function_data_structure M C.card,
      (∀ v, D.g v = one_point_matrix_matrix_step_filtration_foundations (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (proportional_entries_from p (C.equivFin.symm v)) := by
  choose! R hR using hz
  refine ⟨⟨fun v => one_point_matrix_matrix_step_filtration_foundations (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w hvw => ?_,
    fun v => z (proportional_entries_from p (C.equivFin.symm v)), fun v => R (C.equivFin.symm v),
    fun v => hR _ (C.equivFin.symm v).2⟩, fun _ => rfl, fun _ => rfl⟩
  · simp [one_point_matrix_matrix_step_filtration_foundations, Matrix.det_fin_two]
  · intro h
    apply hb.ne fun e => hvw (C.equivFin.symm.injective (Subtype.ext e))
    simpa [one_point_matrix_matrix_step_filtration_foundations] using h.symm

theorem scalar_shift_of_aggregated_point {S : sl2f_structure M} {m : ℕ} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (exists_integral_point_in_submodule : optimal_coprime_pair (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → filtration_structure_filtration_weight_decomposition M} (int : ∀ v ∈ C, ∃ R, is_step_function_matrix_step_filtration_foundations (z (proportional_entries_from p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.filter_structure_shift_lift_convexity ((z (proportional_entries_from p v)).step a))
    (hz : ∀ v ∈ C, z' (proportional_entries_from p v) = ((2 * n v : ℕ) : ℝ≥0) • S.sl2f_apply_one_point (proportional_entries_from p v) ⊞₂ z (proportional_entries_from p v)) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p (C.map (proportional_entries_from p)) z' (proportional_entries_from p s) = ((global_weighted_sum (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.sl2f_apply_one_point (proportional_entries_from p (reduce_modulo_place f g s)) ⊞₂ limit_of_frobenius_twists p (C.map (proportional_entries_from p)) z (proportional_entries_from p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := gl_action_realizes_map (algebraMap (ZMod p) K)
  have hb' : ∀ v, γ • (b v : OnePoint K) = proportional_entries_from p v := hb
  have h_injective_27 : Function.Injective b := fun v w h => (proportional_entries_from p).injective (by rw [← hb', ← hb', h])
  have pair_snd_has_int_bound : ∀ v ∈ C, ∃ R, is_step_function_matrix_step_filtration_foundations (z' (proportional_entries_from p v)) R := fun v boolean_component_weight => by
    obtain ⟨R, hR⟩ := int v boolean_component_weight
    rw [hz v boolean_component_weight]
    exact ⟨_, (scaled_element_satisfies_relation hS (n v) _).box hR⟩
  obtain ⟨D, hg, h_fixed_point⟩ := diagram_data_existence p C h_injective_27 z int
  obtain ⟨D', hg', d_prime_z_eq_truncate⟩ := diagram_data_existence p C h_injective_27 z' pair_snd_has_int_bound
  obtain ⟨F, G, hFG, sieve_nonzero_cond, complex_sign_to_zmod2, h_w_lt_one⟩ :=
    ultraproduct_twisted_action_limit (algebraMap (ZMod p) K) exists_integral_point_in_submodule γ (fun v => (b v : OnePoint K)) hb
  have log_height_rational_bound : ∀ v, proportional_entries_from (K := K) p v = v.map (algebraMap (ZMod p) K) := fun _ => rfl
  have reindex_hom_x := fun F' G' : K[X] => one_point_sum_reindexing (fun v => 2 * n v) C (fun v => (b v : OnePoint K))
      (fun v => v.map (algebraMap (ZMod p) K)) F' G'
  have key := sl2f_structure.eq_matrix_block_congruence S hS D D' (fun v => b (C.equivFin.symm v))
    (fun v => (C.equivFin.symm v : OnePoint (ZMod p)).map (algebraMap (ZMod p) K))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v a => by rw [h_fixed_point]; exact hy _ (C.equivFin.symm v).2 a)
    (fun v => by rw [d_prime_z_eq_truncate, h_fixed_point, ← log_height_rational_bound]; exact hz _ (C.equivFin.symm v).2) hFG
    (fun f' g' h => by rw [reindex_hom_x, reindex_hom_x, sieve_nonzero_cond]; exact h_w_lt_one f' g' h) (b s)
  rw [sum_equals_diagonal_eval p C hb' z' D' hg' d_prime_z_eq_truncate s, sum_equals_diagonal_eval p C hb' z D hg h_fixed_point s, key, reindex_hom_x, sieve_nonzero_cond, complex_sign_to_zmod2, log_height_rational_bound]

end entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
