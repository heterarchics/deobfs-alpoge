import Proofs.lattice_approximation_construction_2
import Proofs.lift_interpolation_bounds
import Proofs.convolution_shift_compat
import Proofs.lift_approximation_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace split_component_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {η l : ℝ}

omit [W.IsDense] in
theorem eval_le_constant_bound (L : iterative_sequence_structure D η l) (j : ℕ) : Le (L.G j) (gamma_condition W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem scaled_q_and_g_bound (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (L : iterative_sequence_structure D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    eqv_and_measurable_structure (meet_ladder W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (meet_ladder W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.lift_with_scaled_bound h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := lift_reduction_interpolation.exists_indicator_lift h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.Z_is_equivalence, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ holds_for_small_eta η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : min_gap_nnreal η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.le_smul_product_mmf_pairing μ).2.1 e))
    simp [this]


omit [NeZero p] [W.IsDense] in
private theorem filtration_step_shift_convolution_identity {j : ℕ} (x y : divisibility_structure W (j + 1)) (A₁ A₂ : saturation_set → ZMod (p ^ (j + 1))) {s : ℕ} (hs : s < p) :
    scaled_ker_projection x y A₁ A₂ (canonical_submodule_pair.negated_fin_embedding p s) = x (height_inv_real_le_two A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [scaled_ker_projection, canonical_submodule_pair.negated_fin_embedding, Int.cast_natCast]
  have hl : height_inv_real_le_two A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by simp [height_inv_real_le_two]
  simp only [one_point_linear_combo, one_point_swap_combo, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem log_bound_by_c {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def select_by_onepoint (L : iterative_sequence_structure D η l) (j : ℕ) (A₁ A₂ : saturation_set → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • lift_one_plus (L.G j) (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (L : iterative_sequence_structure D η l) {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (epsilon_bound_probabilistic_independence_bounds η l : ℝ) ≤ 2 * l) {Δ : Type} (A₁ A₂ : saturation_set → ZMod (p ^ (j + 1)))
    (Z : saturation_set → Δ) (c : Fin 3 → W.M.F) (hE : proper_analytic_action_data (pair_height_add A₁ A₂)) (hi : Indep (pair_height_add A₁ A₂) Z) (hc : ∀ v, stabilizer_of_coloring Z (c v)) :
    dist (weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η l) fun v => select_by_onepoint L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (height_inv_real_le_two A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η l • (L.G j).up (j + 1) A₂) ⊞₂ weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η l) c) ^ 2 ≤
        20 * l * t * p_adic_norm_formula (proj_onto_set (weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.choice_q_H_pi_bound]
  obtain ⟨S, hS, hA, hx⟩ := lift_reduction_interpolation.exists_indicator_lift h hG hG' (x := lift_one_plus (L.G j)) (Or.inl rfl)
  obtain ⟨valid_implies_well_formed, eval_identity⟩ := lift_reduction_interpolation.lift_indicator_equality h hG hq hS hA hx hE
  set x := select_by_onepoint L j A₁ A₂ with h_x_def
  set X := scaled_ker_projection (fun E => l.toNNReal • lift_one_plus (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, degree_triple v < p := fun v => by fin_cases v <;> simp [degree_triple] <;> omega
  have h_embedding_eq : ∀ v : Fin 3, X (canonical_submodule_pair.negated_fin_embedding p (degree_triple v)) = x v := fun v => by
    exact filtration_step_shift_convolution_identity (fun E => l.toNNReal • lift_one_plus (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => canonical_submodule_pair.negated_fin_embedding p (degree_triple v)) c fun _ => 0
  have ext : ∀ v, c' (canonical_submodule_pair.negated_fin_embedding p (degree_triple v)) = c v :=
    (canonical_submodule_pair.onepoint_image_injective (canonical_submodule_pair.nat_to_zmod_injective_p_ge_7 hp)).extend_apply c _
  have scaled_matrix_entry_expansion : canonical_submodule_pair.negated_fin_embedding p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [canonical_submodule_pair.negated_fin_embedding]
  have hx₁ : one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) x 6 = fibonacci_map_zmod_p p (small_primes_finset p) X (6 : ZMod p) := by
    rw [canonical_submodule_pair.one_point_weighted_sum_evaluation_identity h_embedding_eq, canonical_submodule_pair.coefficient_map_equals_small_primes_finset, scaled_matrix_entry_expansion]
  have hc₁ : one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) c 6 = fibonacci_map_zmod_p p (small_primes_finset p) c' (6 : ZMod p) := by
    rw [canonical_submodule_pair.one_point_weighted_sum_evaluation_identity ext, canonical_submodule_pair.coefficient_map_equals_small_primes_finset, scaled_matrix_entry_expansion]
  have hy : ∀ v ∈ small_primes_finset p, stabilizer_of_coloring Z (c' v) := fun v boolean_component_weight => by
    rw [← canonical_submodule_pair.coefficient_map_equals_small_primes_finset] at boolean_component_weight
    obtain ⟨i, rfl⟩ : ∃ i, canonical_submodule_pair.negated_fin_embedding p (degree_triple i) = v := by simpa [canonical_submodule_pair.onepoint_image_finset_probabilistic_independence_bounds] using boolean_component_weight
    exact (ext i).symm ▸ hc i
  have box := hx.lift_independent_sum_split h hG hE (small_primes_finset p) hi c' hy (6 : ZMod p)
  have hsum : one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) x 6 ⊞₂ one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, canonical_submodule_pair.one_point_weighted_sum_evaluation_identity (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [h_embedding_eq, ext]),
      canonical_submodule_pair.coefficient_map_equals_small_primes_finset, scaled_matrix_entry_expansion]
  set u₁ := one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) x 6
  set sum_problem_instance_parameters := one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) c 6
  have h_indep_pair_bound_3 := (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1
  have constraint_function : stabilizer_of_coloring A₂ ((L.G j).up (j + 1) A₂) := (O.lift_one_zero_up_succ h hG).Z_is_equivalence.eqv.span_implies h_indep_pair_bound_3
  have fx : ∀ v, stabilizer_of_coloring (pair_height_add A₁ A₂) (x v) := fun v => weighted_triple_approximation.predicate_closed_under_addition_sieve_projection_bounds
    (weighted_triple_approximation.measurable_smul_closed (((O.lift_one_one h hG).Z_is_equivalence.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE _)).1).mono
      (scaled_difference_preserves_property (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (weighted_triple_approximation.measurable_smul_closed (constraint_function.mono fun _ _ e => congrArg Prod.snd e) _)
  have h_step_indicator_eq_2 : predicate_monotone_in_radius_v2 W (epsilon_bound_probabilistic_independence_bounds η l) u₁ = L.q j (height_inv_real_le_two A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine eval_identity.trans ?_
    have e := filtration_step_shift_convolution_identity (L.q j) (fun E => eigendecomposition_data η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← scaled_matrix_entry_expansion]
    exact e
  obtain ⟨h_basis_ext_2, -, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE 6)
  have h_nonpos_on_set : is_nonpositive_on_special_set u₁ := by rw [hx₁]; exact valid_implies_well_formed
  have h_nonpositive_on_set : is_nonpositive_on_special_set (predicate_monotone_in_radius_v2 W (epsilon_bound_probabilistic_independence_bounds η l) u₁) := by
    rw [h_step_indicator_eq_2]
    exact (indep_box_projection_eq iL (hq.Z_is_equivalence.valid_implies_well_formed _ h_basis_ext_2) (hq.Z_is_equivalence.eqv.span_implies h_basis_ext_2) (weighted_triple_approximation.measurable_smul_closed constraint_function _)).2
      (((O.lift_one_zero_up_succ h hG).Z_is_equivalence.valid_implies_well_formed _ h_indep_pair_bound_3).smul _)
  have key := flow_near_additivity_bound hE hi (weighted_sum_preserves_independence (coefficients_injective_mod_p hp) fx 6) (weighted_sum_preserves_independence (coefficients_injective_mod_p hp) hc 6) (epsilon_bound_probabilistic_independence_bounds η l) h_nonpos_on_set h_nonpositive_on_set
  rw [h_step_indicator_eq_2] at key
  have nonvanishing_log_representation := log_bound_by_c (by omega) hj hn
  have h_finite_place_log : ∀ {y : divisibility_structure W (j + 1)}, eqv_and_measurable_structure y → Le y (gamma_condition W) → ∀ E, proper_analytic_action_data E → p_adic_norm_formula (y E) ≤ t := fun hy hle E h_k_exists_3 =>
    (le_variance_entropy_bound hy hle h_k_exists_3).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt nonvanishing_log_representation).trans (Real.sqrt_sq ht).le)
  have iterate_99 : ∀ v, p_adic_norm_formula (x v) ≤ 2 * l * t := fun v => by
    refine (weighted_triple_approximation.add_subadditive_norm _ _).trans ?_
    rw [norm_smul_nnreal, norm_smul_nnreal, Real.coe_toNNReal _ hl]
    have a := h_finite_place_log (O.lift_one_one h hG).Z_is_equivalence (by simpa using (O.lift_one_one h hG).le) _ (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE (degree_triple v))).1
    have b := h_finite_place_log (O.lift_one_zero_up_succ h hG).Z_is_equivalence (by simpa using (O.lift_one_zero_up_succ h hG).le) _ h_indep_pair_bound_3
    nlinarith
  have hu₁ : p_adic_norm_formula u₁ ≤ 6 * l * t := (bound_probabilistic_independence_bounds p (coefficients_injective_mod_p hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [iterate_99 0, iterate_99 1, iterate_99 2])
  have hH : √(H (pair_height_add A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have epsilon_bound_2 : (epsilon_bound_probabilistic_independence_bounds η l : ℝ) * √(H (pair_height_add A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (predicate_monotone_in_radius_v2 W (epsilon_bound_probabilistic_independence_bounds η l) (one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg_normed_cone_structure_3 _))
  nlinarith [mul_nonneg hl ht]

end split_component_bounds
theorem main_result_instance_lattice_approximation_construction : split_component_bounds := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, linear_bound_2⟩ := split_component_bounds.scaled_q_and_g_bound h L j hρ
  rw [hl] at nm linear_bound_2
  refine ⟨⟨⟨(O.lift_one_one h hG).Z_is_equivalence, hG.Z_is_equivalence, hq.Z_is_equivalence⟩, ⟨by simpa using (O.lift_one_one h hG).le, split_component_bounds.eval_le_constant_bound L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, linear_bound_2⟩
  have e := split_component_bounds.split h L hN.valuation_bound_abs_norm_power hj hN.matrix_eq_entrywise.1 (by linarith [hN.matrix_eq_entrywise.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [split_component_bounds.select_by_onepoint, hl] using e

end bounded_height_framework.E.lattice_approximation_construction
