import Proofs.lattice_approximation_ladder
import Proofs.lift_convex_combination_bound
import Proofs.convolution_shift_compat
import Proofs.lift_scaling_approximation

section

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
private theorem equiv_step_add_eqv_add {j : ℕ} (x y : modular_function_space W (j + 1)) (A₁ A₂ : product_finite_type → ZMod (p ^ (j + 1))) {s : ℕ}
    (hs : s < p) :
    approximation_step_frobenius_approximation_convergence x y A₁ A₂ (canonical_submodule_pair.pair_index_to_nat p s) = x (span_scaled_element A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [approximation_step_frobenius_approximation_convergence, canonical_submodule_pair.pair_index_to_nat, Int.cast_natCast]
  have hl : span_scaled_element A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by
    simp [span_scaled_element]
  simp only [one_point_linear_combination, one_point_swap_projection, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem log2_le_level {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def pair_from_finset (L : step_finite_decomposition D η l) (j : ℕ) (A₁ A₂ : product_finite_type → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • lift_one_plus (L.G j) (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) {j n : ℕ} (hp : 7 ≤ p)
    (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (epsilon_bound_probabilistic_independence_bounds η l : ℝ) ≤ 2 * l) {Δ : Type}
    (A₁ A₂ : product_finite_type → ZMod (p ^ (j + 1)))
    (Z : product_finite_type → Δ) (c : Fin 3 → W.M.F) (hE : uniform_random_variable (shifted_pair A₁ A₂)) (hi : Indep (shifted_pair A₁ A₂) Z)
    (hc : ∀ v, stabilizer_of_fixed_point Z (c v)) :
    dist (weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η l) fun v => pair_from_finset L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (span_scaled_element A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η l • (L.G j).up (j + 1) A₂) ⊞₂ weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η l) c) ^ 2 ≤
        20 * l * t * norm_from_origin (proj_onto_special_set (weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.q_times_H1_times_exp_le_H1_pi]
  obtain ⟨S, hS, hA, hx⟩ := lift_reduction_interpolation.existence_measurable_support h hG hG' (x := lift_one_plus (L.G j)) (Or.inl rfl)
  obtain ⟨top_and_satisfy, eval_identity⟩ := lift_reduction_interpolation.lift_evaluation_identity_lift_interpolation_and_zmod_reduction h hG hq hS hA hx hE
  set x := pair_from_finset L j A₁ A₂ with h_x_def
  set X := approximation_step_frobenius_approximation_convergence (fun E => l.toNNReal • lift_one_plus (L.G j) E)
      (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, degree_triple v < p := fun v => by fin_cases v <;> simp [degree_triple] <;> omega
  have h_embedding_eq : ∀ v : Fin 3, X (canonical_submodule_pair.pair_index_to_nat p (degree_triple v)) = x v := fun v => by
    exact equiv_step_add_eqv_add (fun E => l.toNNReal • lift_one_plus (L.G j) E)
        (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => canonical_submodule_pair.pair_index_to_nat p (degree_triple v)) c fun _ => 0
  have ext : ∀ v, c' (canonical_submodule_pair.pair_index_to_nat p (degree_triple v)) = c v :=
    (canonical_submodule_pair.pair_index_injective (canonical_submodule_pair.injective_nat_to_zmod_p hp)).extend_apply c _
  have base_case_implies_step : canonical_submodule_pair.pair_index_to_nat p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [canonical_submodule_pair.pair_index_to_nat]
  have hx₁ : morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) x 6 = map_fiber_function p (small_primes_finset p) X (6 : ZMod p) := by
    rw [canonical_submodule_pair.sum_eval_eq_integral_eval h_embedding_eq, canonical_submodule_pair.image_finset_eq_univ, base_case_implies_step]
  have hc₁ : morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) c 6 = map_fiber_function p (small_primes_finset p) c' (6 : ZMod p) := by
    rw [canonical_submodule_pair.sum_eval_eq_integral_eval ext, canonical_submodule_pair.image_finset_eq_univ, base_case_implies_step]
  have hy : ∀ v ∈ small_primes_finset p, stabilizer_of_fixed_point Z (c' v) := fun v boolean_component_weight => by
    rw [← canonical_submodule_pair.image_finset_eq_univ] at boolean_component_weight
    obtain ⟨i, rfl⟩ : ∃ i, canonical_submodule_pair.pair_index_to_nat p (degree_triple i) = v := by simpa [canonical_submodule_pair.sl3_generators] using boolean_component_weight
    exact (ext i).symm ▸ hc i
  have box := hx.lift_additivity_over_finset h hG hE (small_primes_finset p) hi c' hy (6 : ZMod p)
  have hsum : morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) x 6 ⊞₂ morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, canonical_submodule_pair.sum_eval_eq_integral_eval (w := fun s => X s ⊞₂ c' s)
        (fun v => by simp only [h_embedding_eq, ext]),
      canonical_submodule_pair.image_finset_eq_univ, base_case_implies_step]
  set u₁ := morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) x 6
  set sum_problem_instance_parameters := morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) c 6
  have h_indep_pair_bound := (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1
  have constraint_function : stabilizer_of_fixed_point A₂ ((L.G j).up (j + 1) A₂) := (O.lift_one_zero_succ h hG).Z_equiv.eqv.flat_implies h_indep_pair_bound
  have fx : ∀ v, stabilizer_of_fixed_point (shifted_pair A₁ A₂) (x v) := fun v => weighted_triple_approximation.cond_set_closed_add
    (weighted_triple_approximation.cond_set_closed_smul (((O.lift_one_one_map h hG).Z_equiv.eqv.flat_implies (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE _)).1).mono
      (shift_preserves_condition_weighted_triple_approximation (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _)
          (weighted_triple_approximation.cond_set_closed_smul (constraint_function.mono fun _ _ e => congrArg Prod.snd e) _)
  have h_step_indicator_eq_2 : step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η l) u₁ = L.q j (span_scaled_element A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine eval_identity.trans ?_
    have e := equiv_step_add_eqv_add (L.q j) (fun E => upper_endpoint_nnreal η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← base_case_implies_step]
    exact e
  obtain ⟨h_basis_ext_2, -, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE 6)
  have h_nonpos_on_set : is_nonpositive_on_special_set u₁ := by rw [hx₁]; exact top_and_satisfy
  have h_nonpositive_on_set : is_nonpositive_on_special_set (step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η l) u₁) := by
    rw [h_step_indicator_eq_2]
    exact (norm_and_null_independent_shift iL (hq.Z_equiv.top_and_satisfy _ h_basis_ext_2) (hq.Z_equiv.eqv.flat_implies h_basis_ext_2) (weighted_triple_approximation.cond_set_closed_smul constraint_function _)).2
      (((O.lift_one_zero_succ h hG).Z_equiv.top_and_satisfy _ h_indep_pair_bound).smul _)
  have key := flow_shift_bound_independent_case hE hi (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) fx 6) (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) hc 6) (epsilon_bound_probabilistic_independence_bounds η l) h_nonpos_on_set h_nonpositive_on_set
  rw [h_step_indicator_eq_2] at key
  have nonvanishing_log_representation := log2_le_level (by omega) hj hn
  have h_finite_place_log : ∀ {y : modular_function_space W (j + 1)}, eqv_and_measurable_structure y → Le y (kernel_quotient_path_construction W) → ∀ E, uniform_random_variable E → norm_from_origin (y E) ≤ t :=
      fun hy hle E h_k_exists =>
    (equiv_map_norm_bound hy hle h_k_exists).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt nonvanishing_log_representation).trans (Real.sqrt_sq ht).le)
  have iterate_99 : ∀ v, norm_from_origin (x v) ≤ 2 * l * t := fun v => by
    refine (weighted_triple_approximation.norm_subadditive_sieve_projection_bounds _ _).trans ?_
    rw [norm_smul_normed_cone_structure, norm_smul_normed_cone_structure, Real.coe_toNNReal _ hl]
    have a := h_finite_place_log (O.lift_one_one_map h hG).Z_equiv (by simpa using (O.lift_one_one_map h hG).le) _
        (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE (degree_triple v))).1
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
theorem inductive_step_bound_trivial : split_component_bounds := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, linear_bound_2⟩ := split_component_bounds.leq_linear_bound h L j hρ
  rw [hl] at nm linear_bound_2
  refine ⟨⟨⟨(O.lift_one_one_map h hG).Z_equiv, hG.Z_equiv, hq.Z_equiv⟩,
      ⟨by simpa using (O.lift_one_one_map h hG).le, split_component_bounds.G_le_W L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, linear_bound_2⟩
  have e := split_component_bounds.split h L hN.valuation_bound_abs_norm_power hj hN.entropy_entropy_decomposition_determinant.1 (by linarith [hN.entropy_entropy_decomposition_determinant.2.1])
      (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [split_component_bounds.pair_from_finset, hl] using e

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace equivariant_lift_commutes

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem equiv_addition_lift {y : modular_function_space W (j + 1)} {y' : modular_function_space W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (shifted_pair E E₂)) (v : Fin 3) :
    stabilizer_of_fixed_point (shifted_pair E E₂) (y (span_scaled_element E E₂ ((degree_triple v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  cond_set_closed_add ((hy.flat_implies (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE _)).1).mono
      (shift_preserves_condition_weighted_triple_approximation (independent_family_measure.relation_left_projection _ _) (independent_family_measure.relation_right_projection _ _) _))
    (((hy'.comp (lift_map_is_injective (Nat.le_succ j))).flat_implies (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1).mono
      (independent_family_measure.relation_right_projection _ _))

theorem group_action_commutes_with_lift (hp : 7 ≤ p) (θ : ℝ≥0) {y : modular_function_space W (j + 1)} {y' : modular_function_space W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (shifted_pair E E₂)) (g : equiv_relabeling_as_monodromy_matrix) :
    g • theta_weighted_combination θ y y' E E₂ = theta_weighted_combination θ y y' (loc_rename g E) (loc_rename g E₂) := by
  unfold theta_weighted_combination
  rw [weighted_triple_equivariance hp hE.1 (equiv_addition_lift hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_add_2, hy g _ (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE _)).1, shift_commutes_with_action,
    (hy'.comp (lift_map_is_injective (Nat.le_succ j))) g _ (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1]

end equivariant_lift_commutes

open equivariant_lift_commutes in
theorem trivial_prop_wrapper_equivalence : equivariant_lift_commutes := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := exists_independent_surjective (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : product_finite_type => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : uniform_random_variable (shifted_pair A₁ A₂) := hA
  have u₁ := (indep_pair_iff_probabilistic_independence_bounds_2.1 hA).1
  obtain ⟨eqv, -⟩ := equiv_and_proj_fixed_point u₁ (projection_is_fixed_point A₁ (theta_weighted_combination θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : loc_rename g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : loc_rename g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, satisfies_eval_eq_smul (projection_is_fixed_point _ _), barycenter_equivariance_probabilistic_independence_bounds_2, group_action_commutes_with_lift hp θ hy hy' hA, g₂]

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace distance_bound_close_functions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem distance_bound_from_agreement_frequency {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : parameter_constraints_structure_lattice_approximation_construction p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : product_finite_type → ZMod Q} (hA : uniform_random_variable A) (hB : uniform_random_variable B)
    (hAB : probability_x (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • kernel_quotient_path_construction W A) (l • kernel_quotient_path_construction W B) ≤ 1 := by
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith [hN.entropy_entropy_decomposition_determinant.2.1, hN.entropy_entropy_decomposition_determinant.2.2]
  have modular_estimates : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) left_kernel_of_one_minus_eps 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have g_nonzero_tau : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := equiv_dist_upper_bound (x := fun E : product_finite_type → ZMod Q => l • kernel_quotient_path_construction W E) (equivalence_preserved_under_scaling gaussian_measure_finite_type_equivalence l)
      (correlated_preserves_order.1 (le_const_map.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.entropy_bound_expression, mul_le_mul_of_nonneg_left hs hl]

end distance_bound_close_functions

open distance_bound_close_functions in
theorem approximation_error_bound_from_local_factorization (h_indep_transform_2 : indep_local_factorization) : distance_bound_close_functions := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V W_to_V_ring_hom hV E sub_zero_one hat
  obtain ⟨g, g_in_v, t_injective⟩ := h_indep_transform_2 W_to_V_ring_hom sub_zero_one.1
  have h_indep_surj : uniform_random_variable (loc_rename g E) := sub_zero_one.loc_rename g
  have h_prob_bound : probability_x (fun ω => loc_rename g E ω ≠ int_to_zmod_reduction _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ int_to_zmod_reduction (p ^ j) V ω := (sub_zero_one.1.shifted_pair W_to_V_ring_hom.1).pair_is_dependent (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
    rw [← g_in_v]
    exact (measure_invariant_under_reindexing g loc).trans_le hat
  have red : dist (construct_equivariant_map Z x a l V) (Y E) = dist (construct_equivariant_map Z x a l V) (Y (loc_rename g E)) := by
    have quadratic_form_expr : g • construct_equivariant_map Z x a l V = construct_equivariant_map Z x a l V := projection_is_fixed_point V _ g g_in_v
    rw [← hY.1 g E sub_zero_one, ← _root_.dist_smul g, quadratic_form_expr]
  rw [red, hY.2 _ h_indep_surj (sieve_projection_bounds.indep_trans_left t_injective (sieve_projection_bounds.relation_left_projection _ _))]
  clear red hat
  generalize loc_rename g E = E' at h_indep_surj h_prob_bound t_injective
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 =
      (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = int_to_zmod_reduction _ V ω → S (shifted_pair E' V ω) = V ω - zmod_to_int_lift E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, h_approx_cond_2⟩, ha⟩ := hP (shifted_pair E' V) S t_injective fun ω => by
    have hm := hS.size.1
    have boolean_component_weight := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = int_to_zmod_reduction _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [zmod_to_int_lift]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - zmod_to_int_lift E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, sieve_projection_bounds.int_lift_rounds_back_mod_q, e, int_to_zmod_reduction, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (shifted_pair E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith
                  [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have h_k_exists : loc_rename h E' = E' := stabilizer_preserves_dependent hT (sieve_projection_bounds.relation_left_projection _ _)
  have iX : Indep (x ∘ Z) (shifted_pair E' V) := sieve_projection_bounds.indep_trans_left t_injective.symm fun _ _ e => congrArg x e
  obtain ⟨pi_pow_mem_A, -⟩ := sieve_projection_bounds.mod_shift_preserves_independence (V := zmod_to_int_lift E') hS.bool_generator iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨h_prob_indep_4, -⟩ := sieve_projection_bounds.mod_shift_preserves_independence (V := V) hS.bool_generator iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have homogeneous_component_preserved_under_move : loc_rename h (shift_label (x ∘ Z) (zmod_to_int_lift E')) = shift_label (loc_rename h (x ∘ Z)) (zmod_to_int_lift E') := by
    conv_rhs => rw [← h_k_exists]
    rfl
  have tail_span : probability_x (fun ω => shift_label (loc_rename h (x ∘ Z)) (zmod_to_int_lift E') ω ≠ shift_label (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have left_kernel_of_one_minus_eps : 1 ≤ J := by nlinarith [hN.entropy_entropy_decomposition_determinant.2.1, hN.entropy_entropy_decomposition_determinant.2.2]
    have h_t_pow : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps)
        (by norm_num)
    refine (sieve_projection_bounds.prob_union_bound_modular_update_probability_2 h_approx_cond_2 h_prob_bound fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [shift_label] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E')))) (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) V)) ≤
      d + 1 := by
    rw [smul_add_2, smul_comm h l, gaussian_measure_finite_type_equivalence h _ pi_pow_mem_A, homogeneous_component_preserved_under_move]
    exact (shift_isometry _ _ _ _).trans (add_le_add ha
      (distance_bound_from_agreement_frequency hN hS.size.2.2 (homogeneous_component_preserved_under_move ▸ pi_pow_mem_A.loc_rename h) h_prob_indep_4 tail_span))
  have f₁ : stabilizer_of_fixed_point (shifted_pair Z E') (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E'))) :=
    cond_set_closed_add (hS.fix.mono (sieve_projection_bounds.relation_left_projection _ _))
        (cond_set_closed_smul ((gaussian_measure_finite_type_equivalence.flat_implies pi_pow_mem_A).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) l)
  have f₂ : stabilizer_of_fixed_point (shifted_pair Z V) (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) V)) :=
    cond_set_closed_add (hS.fix.mono (sieve_projection_bounds.relation_left_projection _ _))
        (cond_set_closed_smul ((gaussian_measure_finite_type_equivalence.flat_implies h_prob_indep_4).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) l)
  have p₁ := proj_eq_when_indep t_injective.symm (sieve_projection_bounds.relation_left_projection _ _) f₁
  rw [barycenter_well_defined (sieve_projection_bounds.measurable_wrt_mod_reduction E') (by main_implication_chain_3_holds_equivalence_block_matrix_properti)] at p₁
  have p₂ := proj_eq_when_indep t_injective.symm (sieve_projection_bounds.relation_right_projection _ _) f₂
  have p₃ := barycenter_equivariance_probabilistic_independence_bounds_2 h (shifted_pair E' V) (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E')))
  rw [hT, projection_is_fixed_point _ _ h hT] at p₃
  unfold construct_equivariant_map
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (projection_lipschitz_sieve_projection_bounds _ _ _).trans hu

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds normed_smul_metric_space

namespace dense_step_one_cover

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Q : ℕ} [NeZero Q]
  {Δ Γ Θ : Type}

omit [NeZero p] in
theorem distributivity_of_scaled_construction {D : product_finite_type → Γ} {T : product_finite_type → Θ} {V : product_finite_type → Δ} (h : Indep D T) (hV : measurable_wrt V T) {a : W.M.F}
    (ha : probabilistic_independence_bounds.stabilizer_of_fixed_point T a) (l : ℝ≥0) : l • kernel_quotient_path_construction W D ⊞₂ (a ⊞₂ l • kernel_quotient_path_construction W V) =
        a ⊞₂ l • kernel_quotient_path_construction W (shifted_pair D V) := by
  have polynomial_seventh_power_bound := (loc_implies_of_map (W := W) h.1).smul l
  have linear_combination_derivatives_root_height_bounds_3 : probabilistic_independence_bounds.stabilizer_of_fixed_point D (l • kernel_quotient_path_construction W D) := cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 h.1) l
  have perm_invariant_family_pointwise : probabilistic_independence_bounds.stabilizer_of_fixed_point T (l • kernel_quotient_path_construction W V) := (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 (h.2.1.pair_is_dependent hV)) l).mono hV
  rw [(independent_gaussian_additivity (indep_trans_right h hV)).1, smul_sup_2, add2_comm a, (isometry_and_assoc_independent h polynomial_seventh_power_bound linear_combination_derivatives_root_height_bounds_3 perm_invariant_family_pointwise ha).2]
  exact add2_comm _ _

omit [NeZero Q] in
theorem scaled_construction_decomposition {j : ℕ} {Z : product_finite_type → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : modular_function_space W j}
    (hY : equivalence_with_prescribed_form Z x a l Y) (ha : probabilistic_independence_bounds.stabilizer_of_fixed_point Z a) {D E : product_finite_type → ZMod (p ^ j)}
    (hu : uniform_random_variable (shifted_pair D E))
    (hi : Indep (shifted_pair D E) Z) :
    l • kernel_quotient_path_construction W D ⊞₂ Y E = proj_onto_config_range (shifted_pair D E) (a ⊞₂ l • kernel_quotient_path_construction W (shifted_pair D (shift_label (x ∘ Z) (zmod_to_int_lift E)))) := by
  obtain ⟨-, sub_zero_one, probabilistic_indep_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hu
  have total_index_bound : Indep D (shifted_pair Z E) := indep_trans_right (indep_swap_pair probabilistic_indep_bounds hi)
      (indep_pair_projection (relation_right_projection _ _) (relation_left_projection _ _))
  have perm_invariant_family_pointwise : measurable_wrt (shift_label (x ∘ Z) (zmod_to_int_lift E)) (shifted_pair Z E) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have triple_y_one_one_y_inv : probabilistic_independence_bounds.stabilizer_of_fixed_point (shifted_pair Z E) (a ⊞₂ l • kernel_quotient_path_construction W (shift_label (x ∘ Z) (zmod_to_int_lift E))) :=
    cond_set_closed_add (ha.mono (relation_left_projection _ _)) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 ((total_index_bound.2.1).pair_is_dependent perm_invariant_family_pointwise)) l |>.mono perm_invariant_family_pointwise)
  rw [hY.2 E sub_zero_one (indep_trans_left hi (relation_right_projection _ _)), construct_equivariant_map, barycenter_well_defined (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (measurable_wrt_mod_reduction E),
    ← proj_add_independent_left total_index_bound (relation_right_projection _ _) ((loc_implies_of_map (W := W) total_index_bound.1).smul l)
        (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 total_index_bound.1) l) triple_y_one_one_y_inv,
    distributivity_of_scaled_construction total_index_bound perm_invariant_family_pointwise (ha.mono (relation_left_projection _ _))]

theorem entropy_and_inverse_cubic_bounds {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : parameter_constraints_structure_lattice_approximation_construction p n l θ R t J) (hj : j ≤ n)
    (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
          (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.entropy_entropy_decomposition_determinant
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have h_intro_24 : 0 < J⁻¹ ^ 3 := by positivity
  have sc_inv_lam_pow_le_one : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_intro_24.le, by linarith⟩ ⟨by linarith, sc_inv_lam_pow_le_one⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.entropy_bound_expression
  have relative_measure_of_cell_submodule : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root relative_measure_of_cell_submodule]⟩

end dense_step_one_cover

open dense_step_one_cover in
theorem dense_step_one_cover_trivial : dense_step_one_cover := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, sub_zero_one, residue_field_alg_instance⟩ := exists_independent_surjective (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, total_index_bound⟩ := exists_independent_surjective (ZMod (p ^ j)) (sub_zero_one.1.shifted_pair hs.loc)
  have probabilistic_indep_bounds : Indep D E := indep_trans_right total_index_bound (relation_left_projection _ _)
  have t_injective : Indep (shifted_pair D E) Z := (indep_join_swap total_index_bound residue_field_alg_instance).symm
  set E' : product_finite_type → ZMod (p ^ j) := fun ω => E ω + D ω with h_k_exists
  have h_finitely_generated_2 : measurable_wrt E' (shifted_pair D E) := by rw [h_k_exists]; main_implication_chain_3_holds_equivalence_block_matrix_properti
  obtain ⟨h_indep_surj, shift_result⟩ := shift sub_zero_one probabilistic_indep_bounds.symm (measurable_self D)
  have part : measurable_wrt (shifted_pair D E) (shifted_pair D E') := fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq, h_k_exists] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have h_indep_shifted_pair : Indep (shifted_pair D E') Z := indep_trans_left t_injective (indep_pair_projection (relation_left_projection _ _) h_finitely_generated_2)
  refine approx_dist_criterion hY.1 (equivalence_preserved_under_scaling gaussian_measure_finite_type_equivalence l) (indep_pair_join_finite sub_zero_one uD probabilistic_indep_bounds.symm) ?_
  rw [add2_comm (Y _), add2_comm (Y E), scaled_construction_decomposition hY hs.fix (indep_pair_join_finite uD h_indep_surj shift_result.symm) h_indep_shifted_pair,
    scaled_construction_decomposition hY hs.fix (indep_pair_join_finite uD sub_zero_one probabilistic_indep_bounds) t_injective, barycenter_well_defined (indep_pair_projection (relation_left_projection _ _) h_finitely_generated_2) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ :=
      fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (shifted_pair D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (shifted_pair D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ :=
          ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, shifted_pair]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, shifted_pair]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨seq_q_param_toM, variable_inl⟩, ga⟩ := hP (shifted_pair D E) S t_injective size
  have diff_times_count : loc_rename g D = D := stabilizer_preserves_dependent seq_q_param_toM (relation_left_projection _ _)
  have reindexed_eq_2 : loc_rename g E' = E' := stabilizer_preserves_dependent seq_q_param_toM h_finitely_generated_2
  set V := shifted_pair D (shift_label (x ∘ Z) (zmod_to_int_lift E')) with hV
  have perm_invariant_family_pointwise : measurable_wrt V (shifted_pair Z (shifted_pair D E)) := by rw [hV, h_k_exists]; main_implication_chain_3_holds_equivalence_block_matrix_properti
  have pairwise_condition_2 : Loc V := (hs.loc.shifted_pair t_injective.1).pair_is_dependent perm_invariant_family_pointwise
  rw [← projection_is_fixed_point (shifted_pair D E) _ g seq_q_param_toM, barycenter_equivariance_probabilistic_independence_bounds_2, seq_q_param_toM]
  refine (projection_lipschitz_sieve_projection_bounds _ _ _).trans ?_
  have g_in_v : loc_rename g V = shifted_pair D (shift_label (loc_rename g (x ∘ Z)) (zmod_to_int_lift E')) := by
    show shifted_pair (loc_rename g D) (shift_label (loc_rename g (x ∘ Z)) (zmod_to_int_lift (loc_rename g E'))) = _
    rw [diff_times_count, reindexed_eq_2]
  rw [smul_add_2, smul_comm, group_action_on g pairwise_condition_2, g_in_v]
  refine (shift_isometry _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (shifted_pair D E) := indep_trans_left t_injective.symm fun ω ω' e => by
    simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := mod_shift_preserves_independence (V := zmod_to_int_lift E') hs.bool_generator iX (by rw [h_k_exists]; main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨sum_problem_instance_parameters, i₂⟩ := mod_shift_preserves_independence (V := zmod_to_int_lift E) hs.bool_generator iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨u₃, i₃⟩ := mod_shift_preserves_independence (V := zmod_to_int_lift D) sum_problem_instance_parameters i₂ (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_scaled_construction : uniform_random_variable V := indep_pair_join_finite uD u₁ (indep_trans_right i₁ (relation_left_projection _ _)).symm
  have h_reindexed := h_scaled_construction.loc_rename g
  rw [g_in_v] at h_reindexed
  have h_val_eq_one := indep_pair_join_finite uD u₃ (indep_trans_right i₃ (relation_left_projection _ _)).symm
  have T_r_determine_point : kernel_quotient_path_construction W (shifted_pair D (shift_label (x ∘ Z) (zmod_to_int_lift E))) =
      kernel_quotient_path_construction W (shifted_pair D (shift_label (shift_label (x ∘ Z) (zmod_to_int_lift E)) (zmod_to_int_lift D))) := by
    refine invariant_under_mutual_refinement (fun ω ω' e => ?_) fun ω ω' e =>
        ?_ <;> simp only [shifted_pair, shift_label, zmod_to_int_lift, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : probability_x (fun ω => shifted_pair D (shift_label (loc_rename g (x ∘ Z)) (zmod_to_int_lift E')) ω ≠ shifted_pair D
      (shift_label (shift_label (x ∘ Z) (zmod_to_int_lift E)) (zmod_to_int_lift D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (prob_mono_modular_update_probability fun ω kernel_nonzero => ?_).trans variable_inl
    intro heq
    apply kernel_nonzero
    simp only [shifted_pair, shift_label, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [shift_label, hS, zmod_to_int_lift, h_k_exists, shifted_pair, Function.comp]
    push_cast
    ring
  obtain ⟨sup_icIci_family, total_cost_group_permutation_cost_bounds⟩ := entropy_and_inverse_cubic_bounds hN hj hs.size.2.2
  have of_target := equiv_dist_upper_bound (equivalence_preserved_under_scaling (gaussian_measure_finite_type_equivalence (W := W)) l)
      (correlated_preserves_order.1 ((le_const_map (W := W)).smul l)) h_reindexed h_val_eq_one hpr sup_icIci_family
  rw [T_r_determine_point]
  linarith

end bounded_height_framework.E.lattice_approximation_construction

end

end
