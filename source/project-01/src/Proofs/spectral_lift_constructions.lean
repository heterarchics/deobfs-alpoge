module

public import Proofs.probabilistic_independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}

theorem proper_analytic_action_data.lifted_pair_construction_probabilistic_independence_bounds {n : ℕ} {L L' : product_finite_type → ZMod (p ^ n)} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    proper_analytic_action_data fun ω (a : Fin 2 × Fin n) => (zmod_digit_extraction p a.2 ∘ ![L, L'] a.1) ω := by
  have bij : Function.Bijective fun (x : Fin 2 → ZMod (p ^ n)) (a : Fin 2 × Fin n) => zmod_digit_extraction p a.2 (x a.1) :=
    (Equiv.curry _ _ _).symm.bijective.comp (digit_decomposition_bijective n).comp_left
  exact h.indep_pair_vec_cons.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.ofBijective _ bij))
theorem digit_extraction_teichmuller_units.linear_combination_expansion_probabilistic_independence_bounds {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : product_finite_type → R) :
    linear_map_preserves_reduction a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [linear_map_preserves_reduction]

namespace valuation_lift_structure
open scaled_grid_lattice digit_extraction_teichmuller_units
variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : sieve_parameter_conditions p η l) (hG : good_basis_data D η l j G)
  {ϱ bound_3 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : reduction_structure_residue_map_module_structure W (j + 1)}
include h hG
private theorem Lift.half_module (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') (g : transfer_structure_congruence p j) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (bound_3 : ℝ)) (q (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) ⊞₂ q' (lift_to_zmod_p_pow (adjugate_matrix_from_b g 1))) ∧
    O.subring_of_pairs (q (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) ⊞₂ q' (lift_to_zmod_p_pow (adjugate_matrix_from_b g 1))) =
      O.subring_of_pairs (ϱ • G.up (j + 1) (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) ⊞₂ bound_3 • G.up (j + 1) (lift_to_zmod_p_pow (adjugate_matrix_from_b g 1))) ⊞₂
        (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g 0)) ⊞₂ O.Z.F γ' (reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g 1))) := by
  have mem : ∀ (c : ℝ≥0) i, c • G.up (j + 1) (lift_to_zmod_p_pow (adjugate_matrix_from_b g i)) ∈ closure_approximable_set G g := fun c i => ((single_i_maps_to_up_lift h hG g i).smul h hG c).mem_2
  refine ⟨(hq.lift_finsupp_single h hG g 0).box h hG (hq'.lift_finsupp_single h hG g 1), ?_⟩
  rw [O.map_respects_addition h hG (hq.lift_finsupp_single h hG g 0).mem_2 (hq'.lift_finsupp_single h hG g 1).mem_2, hq.lift_eval_nonzero h hG (eval_coeff_nonzero g 0),
    hq'.lift_eval_nonzero h hG (eval_coeff_nonzero g 1), O.map_respects_addition h hG (mem ϱ 0) (mem bound_3 1), O.limit_map_preserves_smul, O.limit_map_preserves_smul,
    O.cross_index_scaled_element_additivity h hG (O.g_maps_to_scaled_zf_gamma_d h hG g hq.invariant_extends_to_all_levels (eval_coeff_nonzero g 0)) (O.g_maps_to_scaled_zf_gamma_d h hG g hq'.invariant_extends_to_all_levels (eval_coeff_nonzero g 1))]
private theorem Lift.shear_map (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') (h_kernel_cond : ϱ ≤ bound_3) (m : ℕ)
    (filtration_yields_object : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1)) {L L'} (hL : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have h₀ := zmod_pair_indep (1 : transfer_structure_congruence p j)
  obtain ⟨σ, rfl, rfl⟩ := h₀.congruence_pair_local hL
  rw [← hq.Z_equiv.eqv σ _ h₀.computable_fst_computable_function_closure_5, ← hq'.Z_equiv.eqv σ _ h₀.snd, ← smul_add_2]
  refine (congrArg (· ⊞₂ _) (hq.Z_equiv.eqv σ _ (h₀.indep_pair_add_translation (m • ·)).computable_fst_computable_function_closure_5).symm).trans
    ((smul_add_2 _ _ _).symm.trans (congrArg (σ • ·) ?_))
  have d_minus : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds 0 + (m : ZMod (p ^ (j + 1))) • single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p j) =
      Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1 := by
    rw [coeff_additive_scaled_grid_lattice, coeff_smul_compat, single_image, single_image, zmod_cast_hom_zero_exp, map_natCast]
  obtain ⟨g, g₀, g₁⟩ := linear_independent_pair_extension (a := single_finsupp_probabilistic_independence_bounds 0 + (m : ZMod (p ^ (j + 1))) • single_finsupp_probabilistic_independence_bounds 1) (b := (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p j))
    (by rw [d_minus, single_image]; exact single_zero_one_plus_c_linear_independent _)
  have h_lift_additive : lift_to_zmod_p_pow (adjugate_matrix_from_b g 0) = fun ω => lift_to_zmod_p_pow (adjugate_matrix_from_b 1 0) ω + m • lift_to_zmod_p_pow (adjugate_matrix_from_b 1 1) ω := by
    simp only [g₀, lift_to_zmod_p_pow, form_translation_formula, vandermonde_smul_C, nsmul_eq_mul]
    rfl
  have h_lift_eq : lift_to_zmod_p_pow (adjugate_matrix_from_b g 1) = lift_to_zmod_p_pow (adjugate_matrix_from_b 1 1) := congrArg lift_to_zmod_p_pow g₁
  have flat : ∀ {x : reduction_structure_residue_map_module_structure W (j + 1)}, Eqv x → Le x x →
      ϱ • x (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) ⊞₂ bound_3 • x (lift_to_zmod_p_pow (adjugate_matrix_from_b g 1)) = ϱ • x (lift_to_zmod_p_pow (adjugate_matrix_from_b 1 0)) ⊞₂ bound_3 • x (lift_to_zmod_p_pow (adjugate_matrix_from_b 1 1)) := fun hx le => by
    rw [h_lift_additive, h_lift_eq]
    exact (le.submodule_smul_le_self h_kernel_cond).approx_nsmul (hx.smul ϱ) (hx.smul bound_3) m h₀
  obtain ⟨lift_finsupp_single, subring_of_pairs⟩ := hq.half_module h hG hq' g
  obtain ⟨pair_exists, h_pair_construct⟩ := hq.half_module h hG hq' 1
  have up := hG.G_up_n_properties h j.le_succ
  rw [flat up.1.eqv up.2.1, g₀, g₁, d_minus, single_image, filtration_yields_object, ← single_image (j := j), ← single_image (j := j), ← g₀] at subring_of_pairs
  rw [← h_lift_additive]
  rw [g₁] at lift_finsupp_single
  exact O.map_injective_spectral_lift_constructions h hG (lift_finsupp_single.congr h hG (by rw [decomposition_single_support, decomposition_single_support, flat gaussian_measure_finite_type_equivalence le_const_map])).mem_2 pair_exists.mem_2
    (subring_of_pairs.trans h_pair_construct.symm)
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') (h_kernel_cond : ϱ ≤ bound_3)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun _ _ hE => by
  simpa using hq.shear_map h hG hq' h_kernel_cond 1 (by simpa using O.Z.f_monotone_collapse hq.invariant_extends_to_all_levels hq'.invariant_extends_to_all_levels hγ) hE
theorem lift_at_zero (O : valuation_lift_structure D η l G) (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_one_zero_succ h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (h_kernel_cond : ϱ ≤ bound_3) {L L'} (hL : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ bound_3 • G.up (j + 1) L' = q L ⊞₂ bound_3 • G.up (j + 1) L' := by
  simpa using hq.shear_map h hG (O.lift_at_zero h hG bound_3) h_kernel_cond p (by simp) hL
private theorem Lift.lift_unit_matrix_lower_triangular (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (hs : zmod_digit_extraction p 0 (g 0 1) = 0) :
    q (linear_map_preserves_reduction (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (linear_map_preserves_reduction (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  have hy := O.lift_at_zero h hG ϱ
  have le : Le (fun E => ϱ • G.up (j + 1) E) q := hy.mono h hG hq le_rfl fun _ _ => zero_le
  have smul : ∀ (c : ZMod (p ^ (j + 1))) a, linear_map_preserves_reduction (c • a) ![E₁, E₂] = fun ω => c * linear_map_preserves_reduction a ![E₁, E₂] ω := fun c a => by
    simp [linear_combination_expansion_probabilistic_independence_bounds, mul_add, mul_assoc]
  have add : ∀ a b, linear_map_preserves_reduction (a + b) ![E₁, E₂] = fun ω => linear_map_preserves_reduction a ![E₁, E₂] ω + linear_map_preserves_reduction b ![E₁, E₂] ω := fun a b => by
    funext ω
    simp only [linear_combination_expansion_probabilistic_independence_bounds, Pi.add_apply]
    ring
  refine (unit_matrix_property_propagation {0} (fun g => proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (linear_map_preserves_reduction (g 0) ![E₁, E₂]) (linear_map_preserves_reduction (g 1) ![E₁, E₂])) ∧
    q (linear_map_preserves_reduction (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (linear_map_preserves_reduction (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂)
    ?_ ?_ ?_ ?_ g hg (by simpa [Fin.forall_fin_two] using hs)).2
  · simpa [linear_combination_expansion_probabilistic_independence_bounds] using hE
  · simp only [Fin.forall_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one,
      Matrix.updateRow_ne one_ne_zero, smul]
    refine fun g => ⟨fun β ⟨u, e⟩ => ⟨u.shear_map fun _ => β.mulLeft, ?_⟩,
      fun β ⟨u, e⟩ => ⟨(u.swap.shear_map fun _ => β.mulLeft).swap, ?_⟩⟩
    · rw [hq.mem_and_inv_mem_implies_reduction_nonzero h hG β u.computable_fst_computable_function_closure_5, e]
    · rw [← e]
      exact congrArg _ (hy.mem_and_inv_mem_implies_reduction_nonzero h hG β u.snd)
  · rintro g l l' ne mem ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ : l = 1 ∧ l' = 0 := by revert l l'; decide
    rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add]
    refine ⟨(u.swap.indep_pair_add_translation id).swap, ?_⟩
    rw [← e, add2_comm, add2_comm (q _)]
    exact le _ _ u.swap
  · rintro g l l' ne ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0 := by revert l l'; decide
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne one_ne_zero, add, smul]
      exact ⟨u.indep_pair_add_translation (p * ·), (hq.shift h hG le_rfl u).trans e⟩
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add, smul]
      refine ⟨(u.swap.indep_pair_add_translation (p * ·)).swap, ?_⟩
      rw [← e, add2_comm, add2_comm (q _)]
      simpa using le.approx_nsmul hy.Z_equiv.eqv hq.Z_equiv.eqv p u.swap
theorem Lift.lift_mobius_action (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => zmod_digit_extraction p 0 (g 0 0) = 0
      | (s : ZMod p) => zmod_digit_extraction p 0 (g 0 1) = s * zmod_digit_extraction p 0 (g 0 0)) :
    q (linear_map_preserves_reduction (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (linear_map_preserves_reduction (g 1) ![E₁, E₂]) =
      approximation_step_frobenius_approximation_convergence q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  suffices key : ∃ g' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))), IsUnit g'.det ∧ zmod_digit_extraction p 0 (g' 0 1) = 0 ∧
      ∀ i, linear_map_preserves_reduction (g i) ![E₁, E₂] = linear_map_preserves_reduction (g' i) ![one_point_linear_combination E₁ E₂ s, one_point_swap_projection E₁ E₂ s] by
    obtain ⟨g', unit, line, e⟩ := key
    rw [e, e]
    exact hq.lift_unit_matrix_lower_triangular h hG (single_row_update_preserves_independence hE s).1 g' ((Matrix.isUnit_iff_isUnit_det _).2 unit) line
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hg
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨Matrix.of fun i => ![g i 1, g i 0], ?_, hs, fun i => ?_⟩
    · convert hg.neg using 1
      simp [Matrix.det_fin_two]
    · simp [linear_combination_expansion_probabilistic_independence_bounds, one_point_linear_combination, one_point_swap_projection, add_comm]
  | coe s =>
    refine ⟨Matrix.of fun i => ![g i 0, g i 1 - s.val * g i 0], ?_, ?_, fun i => ?_⟩
    · convert hg using 1
      simp [Matrix.det_fin_two]
      ring
    · change zmod_digit_extraction p 0 (g 0 1 - (s.val : ZMod (p ^ (j + 1))) * g 0 0) = 0
      simp only [zmod_cast_hom_zero_exp] at hs ⊢
      rw [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, hs, sub_self]
    · funext ω
      simp [linear_combination_expansion_probabilistic_independence_bounds, one_point_linear_combination, one_point_swap_projection]
      ring
set_option linter.unusedSectionVars false in
theorem Lift.lift_output_integrality (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') {L L'} (hL : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    moment_bound_double_factorial (q L) ∧ moment_bound_double_factorial (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.prime_bound; omega
  refine ⟨(witt_congruence_pair.zmod_digit_extraction hL.computable_fst_computable_function_closure_5 hp (trunc_preserves_property_p hq.invariant_extends_to_all_levels) (hq.of_target L hL.computable_fst_computable_function_closure_5)).2, ?_⟩
  have one : ∀ α, linear_map_preserves_reduction ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] = ![L, L'] α := by
    simp [Fin.forall_fin_two, linear_combination_expansion_probabilistic_independence_bounds]
  have digit : ∀ α i, mod_p_truncated_combination i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      zmod_digit_extraction p i ∘ ![L, L'] α := by
    simp [Fin.forall_fin_two, mod_p_truncated_combination, linear_map_preserves_reduction, zmod_cast_hom_zero_exp, funext_iff]
  set c : Fin 2 → ℕ → ℝ → ℝ≥0 := ![piecewise_gamma_weight η l j ϱ γ, piecewise_gamma_weight η l j bound_3 γ']
  have invariant_extends_to_all_levels : ∀ α i, measurable_bdd_above_condition p (c α i) := Fin.forall_fin_two.2 ⟨trunc_preserves_property_p hq.invariant_extends_to_all_levels, trunc_preserves_property_p hq'.invariant_extends_to_all_levels⟩
  have of_target := fin2_decompose (D := D) hL.indep_pair_vec_cons 1 isUnit_one c invariant_extends_to_all_levels ![q L, q' L']
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.Z_equiv.eqv.holds_operator_norm_indicator_properties hL.computable_fst_computable_function_closure_5, hq'.Z_equiv.eqv.holds_operator_norm_indicator_properties hL.snd⟩)
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.of_target L hL.computable_fst_computable_function_closure_5, hq'.of_target L' hL.snd⟩) hp
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat hL.lifted_pair_construction_probabilistic_independence_bounds
  have tail := D.lift_output_integrality hp hL.lifted_pair_construction_probabilistic_independence_bounds (fun a => c a.1 a.2) fun a => invariant_extends_to_all_levels a.1 a.2
  rw [flat.finsum_fintype_prod fun a => mem _ a (invariant_extends_to_all_levels _ _)] at tail
  rw [finset_sum_two_element zero_ne_one (u := ![q L, q' L']) (by decide) (by simp)] at of_target
  simp only [digit, fun α => flat.finsum_range_eq_fin_univ (w := fun i => D.convolution_identity_D (c α i) (zmod_digit_extraction p i ∘ ![L, L'] α))
    fun i hi => mem _ (α, ⟨i, hi⟩) (invariant_extends_to_all_levels α i)] at of_target
  obtain ⟨law, norm, -⟩ := of_target.ad_equiv_t_scalar_action
  change moment_bound_double_factorial (![q L, q' L'] 0 ⊞₂ ![q L, q' L'] 1)
  rw [moment_bound_double_factorial, law, norm]
  exact tail
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
