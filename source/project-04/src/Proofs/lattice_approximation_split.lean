import Proofs.lattice_approximation_construction_2
import Proofs.lift_convex_combination_bound
import Proofs.convolution_shift_compat
import Proofs.lift_scaling_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace split_component_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {η l : ℝ}

omit [W.IsDense] in
theorem G_le_W (L : step_finite_decomposition D η l) (j : ℕ) : Le (L.G j) (kernel_quotient_path_construction W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem leq_linear_bound (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    eqv_and_measurable_structure (closed_under W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (closed_under W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.lift_scaling_bound_probabilistic_independence_bounds_2 h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := lift_reduction_interpolation.existence_measurable_support h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.Z_equiv, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ shift_join η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : teichmuller_product η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.bounds_and_support μ).2.1 e))
    simp [this]


omit [NeZero p] [W.IsDense] in
private theorem eval_add_shift_formula {j : ℕ} (x y : reduction_structure_residue_map_module_structure W (j + 1)) (A₁ A₂ : product_finite_type → ZMod (p ^ (j + 1))) {s : ℕ} (hs : s < p) :
    approximation_step_frobenius_approximation_convergence x y A₁ A₂ (approximation_data_height_comparison_framework.pair_index_to_nat p s) = x (span_scaled_element A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [approximation_step_frobenius_approximation_convergence, approximation_data_height_comparison_framework.pair_index_to_nat, Int.cast_natCast]
  have hl : span_scaled_element A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by simp [span_scaled_element]
  simp only [one_point_linear_combination, one_point_swap_projection, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem log2_le_level {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def pair_from_finset (L : step_finite_decomposition D η l) (j : ℕ) (A₁ A₂ : product_finite_type → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • lift_one_plus (L.G j) (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (epsilon_bound_probabilistic_independence_bounds η l : ℝ) ≤ 2 * l) {Δ : Type} (A₁ A₂ : product_finite_type → ZMod (p ^ (j + 1)))
    (Z : product_finite_type → Δ) (c : Fin 3 → W.M.F) (hE : uniform_random_variable (shifted_pair A₁ A₂)) (hi : Indep (shifted_pair A₁ A₂) Z) (hc : ∀ v, stabilizer_of_fixed_point Z (c v)) :
    dist (weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η l) fun v => pair_from_finset L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (span_scaled_element A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η l • (L.G j).up (j + 1) A₂) ⊞₂ weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η l) c) ^ 2 ≤
        20 * l * t * norm_from_origin (proj_onto_special_set (weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.q_times_H1_times_exp_le_H1_pi]
  obtain ⟨S, hS, hA, hx⟩ := lift_reduction_interpolation.existence_measurable_support h hG hG' (x := lift_one_plus (L.G j)) (Or.inl rfl)
  obtain ⟨phi_satisfies_property, eval_identity⟩ := lift_reduction_interpolation.lift_evaluation_identity_lift_interpolation_and_zmod_reduction h hG hq hS hA hx hE
  set x := pair_from_finset L j A₁ A₂ with h_x_def
  set X := approximation_step_frobenius_approximation_convergence (fun E => l.toNNReal • lift_one_plus (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, degree_triple v < p := fun v => by fin_cases v <;> simp [degree_triple] <;> omega
  have h_embedding_eq_2 : ∀ v : Fin 3, X (approximation_data_height_comparison_framework.pair_index_to_nat p (degree_triple v)) = x v := fun v => by
    exact eval_add_shift_formula (fun E => l.toNNReal • lift_one_plus (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => approximation_data_height_comparison_framework.pair_index_to_nat p (degree_triple v)) c fun _ => 0
  have ext : ∀ v, c' (approximation_data_height_comparison_framework.pair_index_to_nat p (degree_triple v)) = c v :=
    (approximation_data_height_comparison_framework.pair_index_injective (approximation_data_height_comparison_framework.injective_nat_to_zmod_p hp)).extend_apply c _
  have base_case_implies_step : approximation_data_height_comparison_framework.pair_index_to_nat p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [approximation_data_height_comparison_framework.pair_index_to_nat]
  have hx₁ : morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) x 6 = map_fiber_function p (small_primes_finset p) X (6 : ZMod p) := by
    rw [approximation_data_height_comparison_framework.sum_eval_eq_integral_eval h_embedding_eq_2, approximation_data_height_comparison_framework.image_finset_eq_univ, base_case_implies_step]
  have hc₁ : morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) c 6 = map_fiber_function p (small_primes_finset p) c' (6 : ZMod p) := by
    rw [approximation_data_height_comparison_framework.sum_eval_eq_integral_eval ext, approximation_data_height_comparison_framework.image_finset_eq_univ, base_case_implies_step]
  have hy : ∀ v ∈ small_primes_finset p, stabilizer_of_fixed_point Z (c' v) := fun v fatou_component => by
    rw [← approximation_data_height_comparison_framework.image_finset_eq_univ] at fatou_component
    obtain ⟨i, rfl⟩ : ∃ i, approximation_data_height_comparison_framework.pair_index_to_nat p (degree_triple i) = v := by simpa [approximation_data_height_comparison_framework.sl3_generators] using fatou_component
    exact (ext i).symm ▸ hc i
  have box := hx.lift_additivity_over_finset h hG hE (small_primes_finset p) hi c' hy (6 : ZMod p)
  have hsum : morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) x 6 ⊞₂ morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, approximation_data_height_comparison_framework.sum_eval_eq_integral_eval (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [h_embedding_eq_2, ext]),
      approximation_data_height_comparison_framework.image_finset_eq_univ, base_case_implies_step]
  set u₁ := morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) x 6
  set sum_problem_instance_parameters := morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) c 6
  have h_indep_pair_bound := (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1
  have constraint_function : stabilizer_of_fixed_point A₂ ((L.G j).up (j + 1) A₂) := (O.lift_one_zero_succ h hG).Z_equiv.eqv.holds_operator_norm_indicator_properties h_indep_pair_bound
  have fx : ∀ v, stabilizer_of_fixed_point (shifted_pair A₁ A₂) (x v) := fun v => weighted_triple_approximation.cond_set_closed_add
    (weighted_triple_approximation.cond_set_closed_smul (((O.lift_one_one_map h hG).Z_equiv.eqv.holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE _)).1).mono
      (shift_preserves_condition_weighted_triple_approximation (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (weighted_triple_approximation.cond_set_closed_smul (constraint_function.mono fun _ _ e => congrArg Prod.snd e) _)
  have h_step_indicator_eq_2 : step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η l) u₁ = L.q j (span_scaled_element A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine eval_identity.trans ?_
    have e := eval_add_shift_formula (L.q j) (fun E => residue_field_of_W η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← base_case_implies_step]
    exact e
  obtain ⟨h_basis_ext_3, -, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE 6)
  have h_nonpos_on_set : is_nonpositive_on_special_set u₁ := by rw [hx₁]; exact phi_satisfies_property
  have h_nonpositive_on_set : is_nonpositive_on_special_set (step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η l) u₁) := by
    rw [h_step_indicator_eq_2]
    exact (norm_and_null_independent_shift iL (hq.Z_equiv.phi_satisfies_property _ h_basis_ext_3) (hq.Z_equiv.eqv.holds_operator_norm_indicator_properties h_basis_ext_3) (weighted_triple_approximation.cond_set_closed_smul constraint_function _)).2
      (((O.lift_one_zero_succ h hG).Z_equiv.phi_satisfies_property _ h_indep_pair_bound).smul _)
  have key := flow_shift_bound_independent_case hE hi (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) fx 6) (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) hc 6) (epsilon_bound_probabilistic_independence_bounds η l) h_nonpos_on_set h_nonpositive_on_set
  rw [h_step_indicator_eq_2] at key
  have nonvanishing_log_representation := log2_le_level (by omega) hj hn
  have h_finite_place_log : ∀ {y : reduction_structure_residue_map_module_structure W (j + 1)}, eqv_and_measurable_structure y → Le y (kernel_quotient_path_construction W) → ∀ E, uniform_random_variable E → norm_from_origin (y E) ≤ t := fun hy hle E h_k_exists_2 =>
    (equiv_map_norm_bound hy hle h_k_exists_2).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt nonvanishing_log_representation).trans (Real.sqrt_sq ht).le)
  have iterate_99 : ∀ v, norm_from_origin (x v) ≤ 2 * l * t := fun v => by
    refine (weighted_triple_approximation.norm_subadditive_sieve_projection_bounds _ _).trans ?_
    rw [gauss_valuation_smul, gauss_valuation_smul, Real.coe_toNNReal _ hl]
    have a := h_finite_place_log (O.lift_one_one_map h hG).Z_equiv (by simpa using (O.lift_one_one_map h hG).le) _ (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE (degree_triple v))).1
    have b := h_finite_place_log (O.lift_one_zero_succ h hG).Z_equiv (by simpa using (O.lift_one_zero_succ h hG).le) _ h_indep_pair_bound
    nlinarith
  have hu₁ : norm_from_origin u₁ ≤ 6 * l * t := (eval_weight_bound_by_sum p (nat_injective_into_algebraic_closure hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [iterate_99 0, iterate_99 1, iterate_99 2])
  have hH : √(H (shifted_pair A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have epsilon_bound : (epsilon_bound_probabilistic_independence_bounds η l : ℝ) * √(H (shifted_pair A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η l) (morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg_normed_cone_structure_2 _))
  nlinarith [mul_nonneg hl ht]

end split_component_bounds
theorem main_result_instance_lattice_approximation_construction : split_component_bounds := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, linear_bound⟩ := split_component_bounds.leq_linear_bound h L j hρ
  rw [hl] at nm linear_bound
  refine ⟨⟨⟨(O.lift_one_one_map h hG).Z_equiv, hG.Z_equiv, hq.Z_equiv⟩, ⟨by simpa using (O.lift_one_one_map h hG).le, split_component_bounds.G_le_W L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, linear_bound⟩
  have e := split_component_bounds.split h L hN.valuation_bound_abs_norm_power hj hN.entropy_entropy_decomposition_determinant.1 (by linarith [hN.entropy_entropy_decomposition_determinant.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [split_component_bounds.pair_from_finset, hl] using e

end bounded_height_framework.E.lattice_approximation_construction
