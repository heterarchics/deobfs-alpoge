module

public import Proofs.cone_construction_error_bound
public import Proofs.energy_decomposition_bound
public import Proofs.entropy_triple_independence
public import Proofs.entropy_independent_families
public import Proofs.row_update_equidistribution
public import Proofs.independence_factorization
public import Proofs.integral_inequality_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T poly_bounded_at lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem polynomial_inequality_bound_additive_combinatorics_sieve_5 {k poly_bounded_at T φ schmidt_subspace_conditions sc_reaches_class nu power_equivalence_condition lo : ℝ} (hk : 3 ≤ k) (b_le_approximation : 0 ≤ poly_bounded_at) (hT : 1 ≤ T) (hφ : 0 ≤ φ)
    (h_analytic_4 : schmidt_subspace_conditions ≤ 4 * poly_bounded_at * T * φ) (abs_norm_ne_zero : 0 ≤ sc_reaches_class) (h_sc_reaches : sc_reaches_class ≤ poly_bounded_at * T) (h_v_nonneg : 0 ≤ nu)
    (norm_sq_eq_4 : nu ≤ 2 * poly_bounded_at * T) (h_lo_nonneg_2 : 0 ≤ lo) (hlo : lo ≤ poly_bounded_at) (h_alg_indep_apply : 0 ≤ power_equivalence_condition) (hH : power_equivalence_condition ≤ T ^ 2) :
    (k * schmidt_subspace_conditions) * (k * (2 * sc_reaches_class)) + ((k + 1) * schmidt_subspace_conditions) * ((k + 1) * (2 * (sc_reaches_class + nu))) + lo ^ 2 * power_equivalence_condition + 20 * poly_bounded_at ^ 2 * T ≤
      10 ^ 4 * poly_bounded_at ^ 2 * T ^ 4 * (1 + k ^ 2 * φ) := by
  have transition_matrix_existence : 0 ≤ k := by linarith
  have valuation_subring_integral : 0 ≤ T := by linarith
  have iterated_tower_bounds_3 : T ≤ T ^ 2 := by nlinarith
  have h_t24_ge_14 : T ^ 2 ≤ T ^ 4 := by nlinarith
  have e1 : (k * schmidt_subspace_conditions) * (k * (2 * sc_reaches_class)) ≤ (k * (4 * poly_bounded_at * T * φ)) * (k * (2 * (poly_bounded_at * T))) := by gcongr
  have e2 : ((k + 1) * schmidt_subspace_conditions) * ((k + 1) * (2 * (sc_reaches_class + nu))) ≤
      ((k + 1) * (4 * poly_bounded_at * T * φ)) * ((k + 1) * (2 * (poly_bounded_at * T + 2 * poly_bounded_at * T))) := by gcongr
  have g_inverse_lipschitz : lo ^ 2 * power_equivalence_condition ≤ poly_bounded_at ^ 2 * T ^ 2 := by gcongr
  have from_membership : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hB : 0 ≤ poly_bounded_at ^ 2 * T ^ 2 * φ := by positivity
  have eventually_property_c_at_top : ((k + 1) * (4 * poly_bounded_at * T * φ)) * ((k + 1) * (2 * (poly_bounded_at * T + 2 * poly_bounded_at * T))) =
      24 * (k + 1) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) := by ring
  have bounded_height_and_index_main_implication : (k * (4 * poly_bounded_at * T * φ)) * (k * (2 * (poly_bounded_at * T))) = 8 * k ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) := by ring
  have nonzero_weight_existence_main_implication_chains_2 : 24 * (k + 1) ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) ≤ 96 * k ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) := by nlinarith
  have h_weight_2 : poly_bounded_at ^ 2 * T ^ 2 * φ ≤ poly_bounded_at ^ 2 * T ^ 4 * φ := by
    have : poly_bounded_at ^ 2 * φ * T ^ 2 ≤ poly_bounded_at ^ 2 * φ * T ^ 4 := mul_le_mul_of_nonneg_left h_t24_ge_14 (by positivity)
    linarith
  have opaque_ten_hypothesis_implication_chain : poly_bounded_at ^ 2 * T ≤ poly_bounded_at ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left (iterated_tower_bounds_3.trans h_t24_ge_14) (by positivity)
  have bilinear_vanishing_main_implication : poly_bounded_at ^ 2 * T ^ 2 ≤ poly_bounded_at ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left h_t24_ge_14 (by positivity)
  have transfer_prop_a : 0 ≤ k ^ 2 := by positivity
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : k ^ 2 * (poly_bounded_at ^ 2 * T ^ 2 * φ) ≤ k ^ 2 * (poly_bounded_at ^ 2 * T ^ 4 * φ) := mul_le_mul_of_nonneg_left h_weight_2 transfer_prop_a
  nlinarith

private theorem log_Y_M_sq_le_two_log_YM {p n M c₀ q : ℕ} [Fact p.Prime] [NeZero M] {T : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (hc₀ : (c₀ : ℝ) ≤ T) (hM : (M : ℝ) ≤ Real.exp T) (hq : (q : ℝ) ≤ Real.exp T) :
    Real.log ((p ^ n * (M * ((p ^ n) ^ c₀ * q)) : ℕ) : ℝ) ≤ (2 * T) ^ 2 := by
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_log_finrank_le : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact valuation_subring_integral
    · exact (Real.log_le_iff_le_exp h0).2 h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have w_bound := h_log_finrank_le M omega1_relation.le hM
  have hlq := h_log_finrank_le _ (Nat.cast_nonneg _) hq
  have h_log_le_pj : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have log_height_bound_13 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) h_log_le_pj
  have iterated_tower_bounds_3 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
  have hc : (c₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hc₀ hn log_height_bound_13 valuation_subring_integral
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; simp only [mul_zero, Nat.cast_zero, Real.log_zero]; positivity
  · have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hp0     _).ne' (mul_pos omega1_relation (mul_pos (pow_pos (pow_pos hp0 _) _) zero_character_bounded_denominator)).ne',
      Real.log_mul omega1_relation.ne' (mul_pos (pow_pos (pow_pos hp0 _) _) zero_character_bounded_denominator).ne',
      Real.log_mul (pow_pos (pow_pos  hp0 _) _).ne' zero_character_bounded_denominator.ne']
    simp only [Real.log_pow]
    linarith only [hc, w_bound, hlq, hn, iterated_tower_bounds_3, hT]

open Classical in
theorem main_theorem_additive_combinatorics_sieve (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ poly_bounded_at)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_scaling_factor : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp] (X : saturation_set → ZMod M) (T₀ : saturation_set → witt_vector_root_data) (T₁ : saturation_set → hp_decomp)
    (h_norm_le_t : proper_analytic_action_data fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_diff_in_ideal : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp T) (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ) (hV : V none = inv_apply_2 X)
    (v_bound : ∀ a, Loc (V (some (.inl a))) ∧ measurable_wrt (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ measurable_wrt (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n)) (hE : valid_modular_assignment τ E V)
    (v' : ℤ) (hv' : ((v' : ZMod p) : OnePoint (ZMod p)) ∉ N)
    (h_discrepancy_bound : probability_x (fun ω => inv_apply_2 (coprimality_of_Z_up X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ inv_apply_2 X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    let x := cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j))
    ∀ r, p_adic_norm_formula (fibonacci_map_zmod_p p N (one_point_elim_weight x) r) ^ 2 + 2 * N.card * lo * (Cone.lift_sum_formula p n (b none) +
        cone_sum_additive_combinatorics_sieve_3 p n (fun a : σ₀ => b (some (.inl a)))) - error_term_bound_additive_combinatorics_sieve poly_bounded_at T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      p_adic_norm_formula (fibonacci_map_zmod_p p (insert ((v' : ZMod p) : OnePoint (ZMod p)) N)
        (Function.update (one_point_elim_weight x) ((v' : ZMod p) : OnePoint (ZMod p))
          (lo.toNNReal • gamma_condition W fun ω => (coprimality_of_Z_up X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 := by
  intro x r
  classical
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, h_galois_scaling, h_ev_eq_2, proper_analytic_action_8, h_growth_conditions_2, homogeneous_component_preserved_under_move, -, -, hf1, hf2⟩ :=
    entropy_triple_existence_with_independence j X T₀ T₁ h_norm_le_t V hV v_bound hV₁ E hE v' h_discrepancy_bound
  set v : OnePoint (ZMod p) := ((v' : ZMod p) : OnePoint (ZMod p)) with v_def_2
  set L : saturation_set → ZMod (p ^ n) := fun ω => E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω with hL
  set Z' := fun ω => (Z₂ ω, (fun a => E'' (some (.inl a)) ω), Z₀ ω) with hZ'
  have kernel_nonzero : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  have h_weight_cond_3 : v ∉ N := hv'
  have hF : additive_combinatorics_sieve.Cone.cone_relation (E'' none) (E'' (some (.inr j))) v L (E'' (some (.inr j))) := by
    refine ⟨!![1, (v' : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two, L]
    · funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Subsingleton.elim (L ω) (one_point_linear_combo (E'' none) (E'' (some (.inr j))) v ω), Units.val_one, one_mul]
      · rw [teichmuller_zero_is_cast, teichmuller_zero_is_cast, Units.val_one, one_mul]
        simp [L, one_point_linear_combo, v, map_add, map_mul, map_intCast, ZMod.natCast_val]
  have h_indep_28 : Indep L Z' := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × witt_vector_root_data) × ((σ₁ → ZMod (p ^ n)) × hp_decomp)) ≃
        (ZMod (p ^ n) × ((ZMod M × (σ₀ → ZMod (p ^ n)) × witt_vector_root_data) × (σ₁ → ZMod (p ^ n)) × hp_decomp)) :=
      { toFun := fun w => (w.1.1, (w.1.2, w.2.1.1, w.2.1.2), w.2.2.1, w.2.2.2)
        invFun := fun w => ((w.1, w.2.1.1), (w.2.1.2.1, w.2.1.2.2), (w.2.2.1, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := independent_family_measure.equiv_preserves_valid_config h_growth_conditions_2 e
    have h2 : proper_analytic_action_data (pair_height_add L fun ω => (Z' ω, (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
    exact (indep_pair_iff_probabilistic_independence_bounds_3.1 h2).2.2.mono (independent_family_measure.Z_independent_of_itself _) fun ω ω' h => congrArg Prod.fst h
  have hA : ∀ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))),
      ∃ (Δ : Type) (h_indep_product : saturation_set → Δ), Indep (E'' α) h_indep_product ∧ measurable_wrt (pair_height_add L Z') (pair_height_add (E'' α) h_indep_product) ∧
        measurable_wrt (pair_height_add (E'' α) h_indep_product) (pair_height_add L Z') := by
    intro α hα
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hα
    let sp := Equiv.piSplitAt a fun _ : σ₀ => ZMod (p ^ n)
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × witt_vector_root_data) × ((σ₁ → ZMod (p ^ n)) × hp_decomp)) ≃
        (ZMod (p ^ n) × (ZMod (p ^ n) × ZMod M × witt_vector_root_data × ({a' // a' ≠ a} → ZMod (p ^ n))) ×
          ((σ₁ → ZMod (p ^ n)) × hp_decomp)) :=
      { toFun := fun w => ((sp w.2.1.1).1, (w.1.1, w.1.2, w.2.1.2, (sp w.2.1.1).2), w.2.2)
        invFun := fun y => ((y.2.1.1, y.2.1.2.1), (sp.symm (y.1, y.2.1.2.2.2), y.2.1.2.2.1), y.2.2)
        left_inv := fun w => by simp
        right_inv := fun y => by simp }
    have h1 := independent_family_measure.equiv_preserves_valid_config h_growth_conditions_2 e
    refine ⟨_, fun ω => (L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω), ?_, ?_, ?_⟩
    · have h2 : proper_analytic_action_data (pair_height_add (E'' (some (.inl a))) fun ω =>
          ((L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω),
            (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
      exact (indep_pair_iff_probabilistic_independence_bounds_3.1 h2).2.2.mono (independent_family_measure.Z_independent_of_itself _) fun ω ω' h => congrArg Prod.fst h
    · intro ω ω' h
      have h0 : E'' (some (.inl a)) ω = E'' (some (.inl a)) ω' := congrArg Prod.fst h
      have hL' : L ω = L ω' := congrArg (fun q => q.2.1) h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.2.1) h
      have norm_nonneg_z : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2.1) h
      have h4 : (fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω) = fun a' => E'' (some (.inl a'.1)) ω' :=
        congrArg (fun q => q.2.2.2.2) h
      refine Prod.ext hL' (Prod.ext hz2 (Prod.ext (funext fun a' => ?_) norm_nonneg_z))
      by_cases ha : a' = a
      · subst ha; exact h0
      · exact congrFun h4 ⟨a', ha⟩
    · intro ω ω' h
      have hL' : L ω = L ω' := congrArg Prod.fst h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.1) h
      have h_e_eq_zero : (fun a => E'' (some (.inl a)) ω) = fun a => E'' (some (.inl a)) ω' :=
        congrArg (fun q => q.2.2.1) h
      have norm_nonneg_z : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2) h
      exact Prod.ext (congrFun h_e_eq_zero a) (Prod.ext hL' (Prod.ext hz2 (Prod.ext norm_nonneg_z (funext fun a' => congrFun h_e_eq_zero a'.1))))
  have h_flatness := energy_bound_with_update S none (some (.inr j)) b N hW kernel_nonzero hb
    (fun m μ _ => hint m μ) (fun m μ _ => by
      by_cases hd : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
      · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 hd))
      · exact Or.inr (sieve_nonzero_cond m μ hd).2) infty_not_in_good_set hk E'' proper_analytic_action_8 h_weight_cond_3 hF h_indep_28
    (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))) (by simp) (by simp) hA lo.toNNReal r
  set c : ℕ := Fintype.card (Option (σ₀ ⊕ σ₁)) with hc
  set x'' := cone_construction_additive_combinatorics_sieve S n b E'' none (some (.inr j)) with hx''
  have h_approx_nonneg : 0 ≤ poly_bounded_at := le_trans (NNReal.coe_nonneg _) (b_le_approximation none 0 0)
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_log_le_pj : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have log_height_bound_13 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) h_log_le_pj
  have to_nnreal_coe : ((poly_bounded_at.toNNReal : ℝ≥0) : ℝ) = poly_bounded_at := Real.coe_toNNReal _ h_approx_nonneg
  have h_kernel_cond : ∀ α, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, b α 0 μ ≤ poly_bounded_at.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, to_nnreal_coe]; exact b_le_approximation α 0 μ
  have hε0 : (0 : ℝ) ≤ 8 * c * τ := by positivity
  set schmidt_subspace_conditions : ℝ := 4 * (poly_bounded_at.toNNReal : ℝ) * (√(c : ℝ) * mutual_info_fano_fintype (8 * c * τ) (n * Real.log p)) with h_analytic_4
  set sc_reaches_class : ℝ := (poly_bounded_at.toNNReal : ℝ) * √((c : ℝ) * n * Real.log p) with h_sc_reaches
  have h_nonneg_expr : 0 ≤ schmidt_subspace_conditions := by rw [h_analytic_4, mutual_info_fano_fintype]; positivity
  have abs_norm_ne_zero : 0 ≤ sc_reaches_class := by rw [h_sc_reaches]; positivity
  have hdist : ∀ w, dist (one_point_elim_weight x w) (one_point_elim_weight x'' w) ≤ schmidt_subspace_conditions := by
    intro w
    rcases w with _ | s
    · show dist (0 : W.M.F) 0 ≤ schmidt_subspace_conditions
      simpa using h_nonneg_expr
    · exact distance_bound_independent_families S b hb h_kernel_cond kernel_nonzero hE.1 proper_analytic_action_8 hε0 h_scaling_factor homogeneous_component_preserved_under_move (s.val : ℤ)
  have h_red : ∀ {F : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n)}, (proper_analytic_action_data fun ω α => F α ω) →
      ∀ w, p_adic_norm_formula (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b F none (some (.inr j))) w) ≤ sc_reaches_class := by
    intro F hF w
    rcases w with _ | s
    · show p_adic_norm_formula (0 : W.M.F) ≤ sc_reaches_class
      simpa [p_adic_norm_formula] using abs_norm_ne_zero
    · exact additive_combinatorics_sieve.Cone.cone_norm_bound S hb h_kernel_cond (shifted_family_is_smooth kernel_nonzero hF _)
  have hsum : ∀ (s : Finset (OnePoint (ZMod p))) (f : OnePoint (ZMod p) → ℝ) (B : ℝ), (∀ w, f w ≤ B) →
      ∑ w ∈ s, f w ≤ s.card * B := fun s f B h => by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s f B fun w _ => h w
  have h1 : p_adic_norm_formula (fibonacci_map_zmod_p p N (one_point_elim_weight x) r) ^ 2 ≤
      p_adic_norm_formula (fibonacci_map_zmod_p p N (one_point_elim_weight x'') r) ^ 2 + ((N.card : ℝ) * schmidt_subspace_conditions) * ((N.card : ℝ) * (2 * sc_reaches_class)) := by
    have e := norm_difference_bound_additive_combinatorics_sieve N (one_point_elim_weight x) (one_point_elim_weight x'') r
    have s1 := hsum N _ schmidt_subspace_conditions hdist
    have s2 := hsum N (fun w => p_adic_norm_formula (one_point_elim_weight x w) + p_adic_norm_formula (one_point_elim_weight x'' w)) (2 * sc_reaches_class) fun w => by
      have := h_red hE.1 w; have := h_red proper_analytic_action_8 w; linarith
    have cancellation_mod_three : (∑ w ∈ N, dist (one_point_elim_weight x w) (one_point_elim_weight x'' w)) * ∑ w ∈ N, (p_adic_norm_formula (one_point_elim_weight x w) + p_adic_norm_formula (one_point_elim_weight x'' w))
        ≤ ((N.card : ℝ) * schmidt_subspace_conditions) * ((N.card : ℝ) * (2 * sc_reaches_class)) :=
      mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  set u : W.M.F := lo.toNNReal • gamma_condition W (pair_height_add L Z') with hu
  have h2 : p_adic_norm_formula (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight x'') v u) r) ^ 2 ≤
      p_adic_norm_formula (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight x) v u) r) ^ 2 +
        (((N.card : ℝ) + 1) * schmidt_subspace_conditions) * (((N.card : ℝ) + 1) * (2 * (sc_reaches_class + p_adic_norm_formula u))) := by
    have e := norm_difference_bound_additive_combinatorics_sieve (insert v N) (Function.update (one_point_elim_weight x'') v u)
      (Function.update (one_point_elim_weight x) v u) r
    have hcard : ((insert v N).card : ℝ) = N.card + 1 := by
      rw [Finset.card_insert_of_notMem h_weight_cond_3]; push_cast; ring
    have hu0 : 0 ≤ p_adic_norm_formula u := dist_nonneg
    have s1 := hsum (insert v N) (fun w => dist (Function.update (one_point_elim_weight x'') v u w)
      (Function.update (one_point_elim_weight x) v u w)) schmidt_subspace_conditions fun w => by
        by_cases hw : w = v
        · subst hw; simp [h_nonneg_expr]
        · simp only [Function.update_of_ne hw]; rw [dist_comm]; exact hdist w
    have s2 := hsum (insert v N) (fun w => p_adic_norm_formula (Function.update (one_point_elim_weight x'') v u w) +
      p_adic_norm_formula (Function.update (one_point_elim_weight x) v u w)) (2 * (sc_reaches_class + p_adic_norm_formula u)) fun w => by
        by_cases hw : w = v
        · subst hw; simp only [Function.update_self]; linarith
        · simp only [Function.update_of_ne hw]; have := h_red hE.1 w; have := h_red proper_analytic_action_8 w; linarith
    rw [hcard] at s1 s2
    have cancellation_mod_three := mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  have h_aeval_zero_2 : Loc X := by
    have := h_norm_le_t.1.comp fun q : ZMod M × witt_vector_root_data × hp_decomp => q.1
    exact this
  have loc_comp : Loc T₀ := h_norm_le_t.1.comp fun q : ZMod M × witt_vector_root_data × hp_decomp => q.2.1
  have h_loc_shifted : Loc (pair_height_add (coprimality_of_Z_up X fun ω => v' * V (some (.inr j)) ω) T₀) := by
    have hl := (Loc.pair_height_add (Loc.pair_height_add h_aeval_zero_2 (hV₁ j).1) loc_comp).comp
      fun q : (ZMod M × ℤ) × witt_vector_root_data => (q.1.1 + ((v' * q.1.2 : ℤ) : ZMod M), q.2)
    convert hl using 1
    funext ω
    simp [pair_height_add, coprimality_of_Z_up, Function.comp]
  set combined_structural_conditions_analytic_coordinate_subalgebra := fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with h_combined_conditions
  have h_size_bound_8 : proper_analytic_action_data (fun ω => (R₂ ω, R₀ ω)) := by
    have h := independent_family_measure.equiv_preserves_valid_config h_galois_scaling (Equiv.prodAssoc _ _ _).symm
    exact (indep_pair_iff_probabilistic_independence_bounds_3.1 (show proper_analytic_action_data (pair_height_add (fun ω => (R₂ ω, R₀ ω)) R₁) from h)).1
  have i_le_k_pow13 : Indep combined_structural_conditions_analytic_coordinate_subalgebra (fun ω => (R₂ ω, R₀ ω)) := h_ev_eq_2.mono (independent_family_measure.Z_independent_of_itself _) fun ω ω' h => by
    have a1 : R₂ ω = R₂ ω' := congrArg Prod.fst h
    have a2 : R₀ ω = R₀ ω' := congrArg (fun q => q.2.1) h
    exact Prod.ext a1 a2
  have h_indep_15 : measurable_wrt (fun ω α => E α ω) combined_structural_conditions_analytic_coordinate_subalgebra := fun ω ω' h => congrArg Prod.fst h
  have h_torus : measurable_wrt (pair_height_add (coprimality_of_Z_up X fun ω => v' * V (some (.inr j)) ω) T₀) combined_structural_conditions_analytic_coordinate_subalgebra := by
    intro ω ω' h
    have hX : X ω = X ω' := congrArg (fun q => q.2.1) h
    have h0 : T₀ ω = T₀ ω' := congrArg (fun q => q.2.2.1) h
    have h1 : T₁ ω = T₁ ω' := congrArg (fun q => q.2.2.2) h
    have h_pullback_ideal : V (some (.inr j)) ω = V (some (.inr j)) ω' := (hV₁ j).2 ω ω' h1
    simp only [pair_height_add, coprimality_of_Z_up, hX, h0, h_pullback_ideal]
  have h_kernel_bound_4 : gamma_condition W (pair_height_add L Z') = gamma_condition W (pair_height_add (pair_height_add (coprimality_of_Z_up X fun ω => v' * V (some (.inr j)) ω) T₀)
      (fun ω => (R₂ ω, R₀ ω))) := by
    refine row_update_energy_increment.equidistribution_implies_equal_expectation (fun ω ω' h => hf1 ω ω' ?_) (fun ω ω' h => ?_)
    · have a1 := congrArg (fun q => q.1.1) h
      have a2 := congrArg (fun q => q.1.2) h
      have a3 := congrArg (fun q => q.2.1) h
      have a_le_t_minus_invR_times_J_with_Q := congrArg (fun q => q.2.2) h
      exact Prod.ext a1 (Prod.ext a3 (Prod.ext a2 a_le_t_minus_invR_times_J_with_Q))
    · have e := hf2 ω ω' h
      have a1 := congrArg (fun q => q.1) e
      have a2 := congrArg (fun q => q.2.1) e
      have a3 := congrArg (fun q => q.2.2.1) e
      have a_le_t_minus_invR_times_J_with_Q := congrArg (fun q => q.2.2.2) e
      exact Prod.ext (Prod.ext a1 a3) (Prod.ext a2 a_le_t_minus_invR_times_J_with_Q)
  have hcomp : p_adic_norm_formula (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight x) v u) r) ^ 2 =
      p_adic_norm_formula (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight x) v
        (lo.toNNReal • gamma_condition W fun ω => (coprimality_of_Z_up X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 +
        ((lo.toNNReal : ℝ≥0) : ℝ) ^ 2 * H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [hu, h_kernel_bound_4]
    exact row_update_energy_increment.energy_increment_with_row_op S j b N h_weight_cond_3 hb hE.1 h_loc_shifted h_size_bound_8 i_le_k_pow13 h_indep_15 h_torus lo.toNNReal r
  have ht : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hlo.le
  have continuous_on_ball := row_update_energy_increment.card_lo_sum_inequality (N := N) (hb none) (hb (some (.inr j))) hT hn (b_le_approximation none) hint hk
    sieve_nonzero_cond hlo hlh hhi
  have hsA : ∑ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))), Cone.lift_sum_formula p n (b α) =
      cone_sum_additive_combinatorics_sieve_3 p n (fun a : σ₀ => b (some (.inl a))) := by
    rw [Finset.sum_image (fun a _ a' _ h => by simpa using h)]
    rfl
  rw [hsA] at h_flatness
  have h_log_finrank_le : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact valuation_subring_integral
    · exact (Real.log_le_iff_le_exp h0).2 h
  have h_conj_apply : (1 + Fintype.card σ₀ : ℝ) ≤ c := by
    rw [hc, Fintype.card_option, Fintype.card_sum]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0:ℝ) ≤ _)]
  have h_convolution : (Fintype.card σ₀ : ℝ) ≤ T := by linarith
  have h_sigma_13 : H (fun ω => (R₂ ω, R₀ ω)) ≤ T ^ 2 := by
    have e : H (fun ω => (R₂ ω, R₀ ω)) = (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) := by
      rw [proper_analytic_action_data.H h_size_bound_8, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_succ']
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      ring
    have : (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul (h_conj_apply.trans hcard) hn log_height_bound_13 valuation_subring_integral
    rw [e, _root_.sq]
    exact this
  have h_nonneg_6 : 0 ≤ H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [proper_analytic_action_data.H h_size_bound_8]; exact Real.log_natCast_nonneg _
  have h_proper_analytic_18 : proper_analytic_action_data (pair_height_add L Z') := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × witt_vector_root_data) × ((σ₁ → ZMod (p ^ n)) × hp_decomp)) ≃
        ((ZMod (p ^ n) × ZMod M × (σ₀ → ZMod (p ^ n)) × witt_vector_root_data) × ((σ₁ → ZMod (p ^ n)) × hp_decomp)) :=
      { toFun := fun w => ((w.1.1, w.1.2, w.2.1.1, w.2.1.2), w.2.2)
        invFun := fun w => ((w.1.1, w.1.2.1), (w.1.2.2.1, w.1.2.2.2), w.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := independent_family_measure.equiv_preserves_valid_config h_growth_conditions_2 e
    exact (indep_pair_iff_probabilistic_independence_bounds_3.1 (show proper_analytic_action_data (pair_height_add (pair_height_add L Z') fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))
      from h)).1
  have h_log_norm_identity : p_adic_norm_formula (gamma_condition W (pair_height_add L Z')) ^ 2 ≤ (2 * T) ^ 2 := by
    rw [norm_sq_W_eq_H h_proper_analytic_18.1, proper_analytic_action_data.H h_proper_analytic_18, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, ZMod.card]
    exact log_Y_M_sq_le_two_log_YM hT hn h_convolution hM h_diff_in_ideal
  have norm_sq_eq_4 : p_adic_norm_formula u ≤ 2 * poly_bounded_at * T := by
    have hF0 : 0 ≤ p_adic_norm_formula (gamma_condition W (pair_height_add L Z')) := dist_nonneg
    have spectrum_map_composition : p_adic_norm_formula (gamma_condition W (pair_height_add L Z')) ≤ 2 * T := (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h_log_norm_identity
    rw [hu, normed_smul_metric_space.norm_smul_nnreal, ht]
    have := mul_le_mul (hlh.trans hhi) spectrum_map_composition hF0 h_approx_nonneg
    linarith only [this]
  have phi_bound : 0 ≤ mutual_info_fano_fintype (8 * c * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have eval2_homogeneous_scaling_compatible_embedding_lifting : √(c : ℝ) ≤ T := by
    calc √(c : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt (hcard.trans (le_self_pow₀ hT two_ne_zero))
      _ = T := Real.sqrt_sq valuation_subring_integral
  have third_component_5 : mutual_info_fano_fintype (8 * c * τ) (n * Real.log p) ≤ mutual_info_fano_fintype (8 * c * τ) (3 * T ^ 2) := by
    unfold mutual_info_fano_fintype
    have iterated_tower_bounds_3 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
    have norm_eq_self_2 : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by linarith only [hn, iterated_tower_bounds_3, hT]
    have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left norm_eq_self_2 hε0
    exact Real.sqrt_le_sqrt (by linarith only [z_sub_x_ne_zero])
  have h_subspace_bound_2 : schmidt_subspace_conditions ≤ 4 * poly_bounded_at * T * mutual_info_fano_fintype (8 * c * τ) (3 * T ^ 2) := by
    rw [h_analytic_4, to_nnreal_coe]
    have : √(c : ℝ) * mutual_info_fano_fintype (8 * c * τ) (n * Real.log p) ≤ T * mutual_info_fano_fintype (8 * c * τ) (3 * T ^ 2) :=
      mul_le_mul eval2_homogeneous_scaling_compatible_embedding_lifting third_component_5 (Real.sqrt_nonneg _) valuation_subring_integral
    have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * poly_bounded_at)
    linarith only [h4]
  have h_class_bound : sc_reaches_class ≤ poly_bounded_at * T := by
    rw [h_sc_reaches, to_nnreal_coe]
    have hs : √((c : ℝ) * n * Real.log p) ≤ T := by
      calc √((c : ℝ) * n * Real.log p) ≤ √(T ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : (c : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hcard hn log_height_bound_13 valuation_subring_integral
            rw [_root_.sq]
            linarith only [this]
        _ = T := Real.sqrt_sq valuation_subring_integral
    exact mul_le_mul_of_nonneg_left hs h_approx_nonneg
  have h_factorization_13 := polynomial_inequality_bound_additive_combinatorics_sieve_5 (k := (N.card : ℝ)) (nu := p_adic_norm_formula u) (by exact_mod_cast hk) h_approx_nonneg hT phi_bound h_subspace_bound_2 abs_norm_ne_zero h_class_bound dist_nonneg norm_sq_eq_4
    hlo.le (hlh.trans hhi) h_nonneg_6 h_sigma_13
  rw [ht] at h_flatness continuous_on_ball hcomp
  unfold error_term_bound_additive_combinatorics_sieve
  clear * - h_flatness continuous_on_ball h1 h2 hcomp h_factorization_13
  linarith only [h_flatness, continuous_on_ball, h1, h2, hcomp, h_factorization_13]

end additive_combinatorics_sieve
