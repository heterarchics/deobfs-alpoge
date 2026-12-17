module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.pigeonhole_mod_lift
import Proofs.approximation_transfer_2
import Proofs.free_lattice_independence
import Proofs.probabilistic_independence_bounds_4
import Proofs.independent_family_props
import Proofs.additive_combinatorics_sieve
import Proofs.truncation_sup_step_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

private def is_admissible_function (f : ℝ≥0 → ℝ≥0) : Prop := f 0 = 0 ∧ Monotone f ∧ ∀ x ≤ 1, f x ≤ 1

private def pointwise_apply_function (f : ℝ≥0 → ℝ≥0) (P : grid_function_type) : grid_function_type := fun j k => f (P j k)

private theorem pointwise_apply_commutes_with_slice {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : grid_function_type) (h η : ℝ) :
    (pointwise_apply_function f P).iterative_join h η = fun j μ => f (P.iterative_join h η j μ) := by
  funext j μ
  simp only [grid_function_type.iterative_join, pointwise_apply_function]; split_ifs <;> simp [hf]

private theorem admissible_preserves_triangle_inequality {f : ℝ≥0 → ℝ≥0} (hf : is_admissible_function f) {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) : (pointwise_apply_function f P).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨rational_in_zmultiples_implies_zero, hfm, hf1⟩ := hf
  obtain ⟨ha, hl, hz, hs⟩ := hP
  refine ⟨fun k => hfm.comp_antitone (ha k), fun j k => hf1 _ (hl j k), fun j k hj => ?_,
    fun j k kernel_nonzero_2 => hs j k fun h0 => kernel_nonzero_2 ?_⟩
  · simp [pointwise_apply_function, hz j k hj, rational_in_zmultiples_implies_zero]
  · simp [pointwise_apply_function, h0, rational_in_zmultiples_implies_zero]

private theorem min_is_admissible (θ : ℝ≥0) : is_admissible_function fun x => min x θ :=
  ⟨by simp, fun _ _ h => min_le_min_right θ h, fun x hx => (min_le_left x θ).trans hx⟩

private theorem subtraction_is_admissible (θ : ℝ≥0) : is_admissible_function fun x => x - θ :=
  ⟨by simp, fun _ _ h => tsub_le_tsub_right h θ, fun x hx => tsub_le_self.trans hx⟩

private theorem half_scaling_is_admissible : is_admissible_function fun x => (1 / 2 : ℝ≥0) * x := by
  refine ⟨by simp, fun a b hab => mul_le_mul_of_nonneg_left hab zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * x ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hx zero_le
    _ ≤ 1 := by norm_num

private theorem average_with_admissible_is_admissible {g : ℝ≥0 → ℝ≥0} (hg : is_admissible_function g) :
    is_admissible_function fun x => (1 / 2 : ℝ≥0) * (x + g x) := by
  obtain ⟨h0, hm, h1⟩ := hg
  refine ⟨by simp [h0], fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (hm hab)) zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * (x + g x) ≤ (1 / 2) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hx (h1 x hx)) zero_le
    _ = 1 := by norm_num

private def nat_ceil_exp (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem nat_ceil_exp_pos (x : ℝ) : 0 < nat_ceil_exp x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem exp_le_nat_ceil_exp (x : ℝ) : Real.exp x ≤ nat_ceil_exp x := Nat.le_ceil _

private theorem le_log_nat_ceil_exp (x : ℝ) : x ≤ Real.log (nat_ceil_exp x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast nat_ceil_exp_pos x)]
  exact exp_le_nat_ceil_exp x

private theorem nat_ceil_exp_le_exp_add_one {x : ℝ} (hx : 0 ≤ x) : (nat_ceil_exp x : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((nat_ceil_exp x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private theorem log_one_plus_x_le_x {x : ℝ} (hx : 0 ≤ x) : Real.log (nat_ceil_exp x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast nat_ceil_exp_pos x)]
  exact nat_ceil_exp_le_exp_add_one hx

private theorem cast_eq_of_eq {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : structure_with_cell_distance_bound w sc n a) : (cast (congrArg (structure_with_cell_distance_bound w sc n) e) ζ).toapproximation_data_field_sieve_construction = ζ.toapproximation_data_field_sieve_construction := by
  subst e; rfl

private theorem cast_preserves_predicate {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : structure_with_cell_distance_bound w sc n a) (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) :
    zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (cast (congrArg (structure_with_cell_distance_bound w sc n) e) ζ) := by
  subst e; exact hζ

private theorem sum_equiv_prod_pi_Y_eq {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ s : σ ⊕ σ, approximation_data_field_sieve_construction w (ZMod (Sum.elim q q' s)))
    (X : product_finite_type → ∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) (hX : uniform_random_variable X) :
    (preimage_2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (probabilistic_independence_bounds.equiv_is_valid _)
      (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => F (Sum.inl α)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => F (Sum.inr α)))).Y X =
        (approximation_data_field_sieve_construction.iInf_mem_x F).Y X := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, h_ae_linear⟩ := indep_pi_iff.1 (show uniform_random_variable fun ω s => X ω s from hX)
  have h_alpha_coord_eq : ∀ s, is_nonpositive_on_special_set ((F s).Y fun o => X o s) ∧ stabilizer_of_coloring (fun o => X o s) ((F s).Y fun o => X o s) :=
    fun s => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((F s).mean _ (one_point_weighted_sum_probabilistic_independence_bounds s)), (F s).fix _ (one_point_weighted_sum_probabilistic_independence_bounds s)⟩
  obtain ⟨K, hK, hxK, -⟩ := exists_normed_set_containing_family h_ae_linear h_alpha_coord_eq
  exact (finite_sum_sum_type_decompose hK hxK).symm

theorem main_approximation_existence_admissible_function_sieve : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ radius_val : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (Sum.elim (cap_threshold θ P) (subtract_threshold_admissible_function_sieve θ P)) (Sum.elim q q')
          (D + 20 * S₁ ^ 6 * Real.log S) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 30 * radius_val) (ε + o₁ sc),
        s'.y = zmod_equidistribution_main.lift_to_sum_zmod θ q' s.y ∧ ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (Sum.elim (cap_threshold θ P) (subtract_threshold_admissible_function_sieve θ P))) s'.y lo (U - 10 * Real.log sc.T)
            (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val θ q' _ hT _ hS hP coeff_complex_height_bound hz coordinate_satisfies_H hcz hr hR
    h_bound_89 hD tail_in_u h_lo_nonneg_2 _ h_cubic h_pigeonhole_input h_theta_le_bound_2 h_eq_q reverse_direction hσ1 hRS s
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_log_abs_norm : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]
    have := Real.exp_one_lt_d9
    have eval_sum_result : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have h_witness_57 : (10 : ℝ) ≤ sc.T := eval_sum_result.trans hT.1
    linarith
  have hlo : lo + 30 * Real.log sc.T ≤ U := by have := h_lo_nonneg_2; push_cast at this; linarith
  have h_theta_lt_one : (θ : ℝ) ≤ 1 := by exact_mod_cast h_theta_le_bound_2
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) coordinate_satisfies_H) hcz
  have integral_valued_implies_bounded_denominator : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_radius : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_log_inverse_eq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [tail_in_u α]
  have approximation_bound_4 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
    have := h_eq_q α
    nlinarith [h_radius α]
  have h_log_bound_81 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [h_radius α]) (approximation_bound_4 α)).trans (h_log_inverse_eq α)
  have h_iterative_join_2 : ∀ f, is_admissible_function f → ∀ α (n : ℕ) [NeZero n], lo ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T → Nonempty (w.field_sieve_data sc n fun j μ => f ((P α).iterative_join h η j μ)) := by
    intro f hf α n _ h1 h2
    rw [← pointwise_apply_commutes_with_slice hf.1 (P α) h η]; exact (hS _ (admissible_preserves_triangle_inequality hf (hP α))).1 n h1 h2
  have source_lookup : ∀ f, is_admissible_function f → ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : structure_with_cell_distance_bound w sc n (fun j μ => f ((P α).iterative_join h η j μ)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro f hf α n _ h1 h2
    rw [← pointwise_apply_commutes_with_slice hf.1 (P α) h η]; exact (hS _ (admissible_preserves_triangle_inequality hf (hP α))).2 n h1 h2
  have preservation : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (q α) ((cap_threshold θ P α).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ :=
    fun α => (hS _ (admissible_preserves_triangle_inequality (min_is_admissible θ) (hP α))).2 (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  have hcc : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (q' α) ((subtract_threshold_admissible_function_sieve θ P α).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ :=
    fun α => (hS _ (admissible_preserves_triangle_inequality (subtraction_is_admissible θ) (hP α))).2 (q' α) (reverse_direction α) (h_log_bound_81 α)
  choose h_cell_distance_bound_2 h_zeta_pow using preservation
  choose ht_result_2 h_valuation_bound_16 using hcc
  have h_stratification_seq : ∀ α, (cap_threshold θ P α).iterative_join h η = fun j μ => min ((P α).iterative_join h η j μ) θ :=
    fun α => pointwise_apply_commutes_with_slice (f := fun x => min x θ) (by simp) (P α) h η
  have iterative_join_eq : ∀ α, (subtract_threshold_admissible_function_sieve θ P α).iterative_join h η = fun j μ => (P α).iterative_join h η j μ - θ :=
    fun α => pointwise_apply_commutes_with_slice (f := fun x => x - θ) (by simp) (P α) h η
  let h_theta_bound_9 : ∀ s : σ ⊕ σ, structure_with_cell_distance_bound w sc (Sum.elim q q' s) ((Sum.elim (cap_threshold θ P) (subtract_threshold_admissible_function_sieve θ P) s).iterative_join h η) :=
    fun s => Sum.rec (motive := fun s =>
      structure_with_cell_distance_bound w sc (Sum.elim q q' s) ((Sum.elim (cap_threshold θ P) (subtract_threshold_admissible_function_sieve θ P) s).iterative_join h η)) h_cell_distance_bound_2 ht_result_2 s
  have term_unynge : ∀ s, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_theta_bound_9 s) := fun s =>
    Sum.rec (motive := fun s => zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_theta_bound_9 s)) h_zeta_pow h_valuation_bound_16 s
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have omega1_relation : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (integral_valued_implies_bounded_denominator α)) (by linarith))
  have lo_le_all : ∀ α, lo ≤ M α := fun α => by rw [hM]; exact le_max_left _ _
  have hMU : ∀ α, M α + 10 * Real.log sc.T + 2 ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [tail_in_u α]
    · rw [max_eq_left hle]; linarith
  obtain ⟨quadratic_form_eval_sieve_constructions, hQf⟩ : ∃ quadratic_form_eval_sieve_constructions : σ → ℕ, ∀ α, quadratic_form_eval_sieve_constructions α = nat_ceil_exp (M α) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_nat_ceil_exp, h_nat_ceil_exp_2⟩ : ∃ h_nat_ceil_exp : σ → ℕ, ∀ α, h_nat_ceil_exp α = nat_ceil_exp (M α + 10 * Real.log sc.T + 1) :=
    ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (quadratic_form_eval_sieve_constructions α) := fun α => ⟨by rw [hQf]; exact (nat_ceil_exp_pos _).ne'⟩
  have : ∀ α, NeZero (h_nat_ceil_exp α) := fun α => ⟨by rw [h_nat_ceil_exp_2]; exact (nat_ceil_exp_pos _).ne'⟩
  have t_plus_s1_ne : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log valuation_subring_integral]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ quadratic_form_eval_sieve_constructions α := fun α => by
    rw [hQf]
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [integral_valued_implies_bounded_denominator α]), t_plus_s1_ne]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ nat_ceil_exp (M α) := exp_le_nat_ceil_exp _
  have log_quasi_parallelogram : ∀ α, M α ≤ Real.log (quadratic_form_eval_sieve_constructions α) := fun α => by rw [hQf]; exact le_log_nat_ceil_exp _
  have h_log_bound_154 : ∀ α, Real.log (quadratic_form_eval_sieve_constructions α) ≤ M α + 1 := fun α => by rw [hQf]; exact log_one_plus_x_le_x (omega1_relation α)
  have hQ₂ : ∀ α, (quadratic_form_eval_sieve_constructions α : ℝ) * sc.T ^ 10 ≤ h_nat_ceil_exp α := fun α => by
    rw [hQf, h_nat_ceil_exp_2]
    calc (nat_ceil_exp (M α) : ℝ) * sc.T ^ 10 ≤ Real.exp (M α + 1) * Real.exp (10 * Real.log sc.T) := by
          rw [t_plus_s1_ne]; exact mul_le_mul_of_nonneg_right (nat_ceil_exp_le_exp_add_one (omega1_relation α)) (by positivity)
      _ = Real.exp (M α + 10 * Real.log sc.T + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ nat_ceil_exp (M α + 10 * Real.log sc.T + 1) := exp_le_nat_ceil_exp _
  have h_log_lower : ∀ α, M α + 10 * Real.log sc.T + 1 ≤ Real.log (h_nat_ceil_exp α) := fun α => by
    rw [h_nat_ceil_exp_2]; exact le_log_nat_ceil_exp _
  have h_log_bound_127 : ∀ α, Real.log (h_nat_ceil_exp α) ≤ M α + 10 * Real.log sc.T + 2 := fun α => by
    rw [h_nat_ceil_exp_2]
    have := log_one_plus_x_le_x (x := M α + 10 * Real.log sc.T + 1) (by linarith [omega1_relation α])
    linarith
  have hq_bound : ∀ α, lo ≤ Real.log (quadratic_form_eval_sieve_constructions α) := fun α => (lo_le_all α).trans (log_quasi_parallelogram α)
  have h_log_bound_24 : ∀ α, Real.log (quadratic_form_eval_sieve_constructions α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_log_bound_154 α, hMU α]
  have q_two_exists : ∀ α, lo ≤ Real.log (h_nat_ceil_exp α) := fun α => by linarith [lo_le_all α, h_log_lower α]
  have q2_exists : ∀ α, Real.log (h_nat_ceil_exp α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_log_bound_127 α, hMU α]
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_level3 sc ≤ o₁ sc := by
    unfold zmod_equidistribution_main.sieve_decay_level3 o₁ zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ zmod_equidistribution_main.sieve_decay_power; positivity
  choose h_seminorm_choice h_semi_norm using fun α => source_lookup _ (subtraction_is_admissible θ) α (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  choose h_seminorm_extension chosen_seminorm using fun α => source_lookup _ half_scaling_is_admissible α (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  choose h_choose_3 h_seminorm_witness using fun α =>
    source_lookup _ (average_with_admissible_is_admissible (min_is_admissible θ)) α (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  choose h_seminorm_4 h_seminorm_bound using fun α =>
    source_lookup _ (average_with_admissible_is_admissible (subtraction_is_admissible θ)) α (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  have hn2 := zmod_equidistribution_main.main_pigeonhole_construction (q := q) (q' := q') (Q := quadratic_form_eval_sieve_constructions) h_pigeonhole_input h_theta_le_bound_2 hT hcard s.ζ
    (fun α => cast (congrArg (structure_with_cell_distance_bound w sc (q α)) (h_stratification_seq α)) (h_cell_distance_bound_2 α))
    (fun α => cast (congrArg (structure_with_cell_distance_bound w sc (q' α)) (iterative_join_eq α)) (ht_result_2 α)) h_seminorm_choice s.good
    (fun α => cast_preserves_predicate (h_stratification_seq α) (h_cell_distance_bound_2 α) (h_zeta_pow α)) (fun α => cast_preserves_predicate (iterative_join_eq α) (ht_result_2 α) (h_valuation_bound_16 α)) h_semi_norm
    h_seminorm_extension h_choose_3 h_seminorm_4 chosen_seminorm h_seminorm_witness h_seminorm_bound h_eq_q hQ (fun α => (h_log_bound_24 α).trans h_cubic)
    (fun α => ⟨(hS _ (hP α)).1 (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α),
      h_iterative_join_2 _ (min_is_admissible θ) α (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α),
      h_iterative_join_2 _ (subtraction_is_admissible θ) α (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α)⟩)
    (fun α => ⟨h_iterative_join_2 _ half_scaling_is_admissible α (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α),
      h_iterative_join_2 _ (average_with_admissible_is_admissible (min_is_admissible θ)) α (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α),
      h_iterative_join_2 _ (average_with_admissible_is_admissible (subtraction_is_admissible θ)) α (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α)⟩)
    h_nat_ceil_exp hQ₂ (fun α => (q2_exists α).trans h_cubic)
    (fun α => h_iterative_join_2 _ (min_is_admissible θ) α (h_nat_ceil_exp α) (q_two_exists α) (q2_exists α))
  rw [show (approximation_data_field_sieve_construction.iInf_mem_x fun α => (cast (congrArg (structure_with_cell_distance_bound w sc (q α)) (h_stratification_seq α)) (h_cell_distance_bound_2 α)).toapproximation_data_field_sieve_construction) =
      approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction from congrArg approximation_data_field_sieve_construction.iInf_mem_x (funext fun α => cast_eq_of_eq (h_stratification_seq α) (h_cell_distance_bound_2 α)),
    show (approximation_data_field_sieve_construction.iInf_mem_x fun α => (cast (congrArg (structure_with_cell_distance_bound w sc (q' α)) (iterative_join_eq α)) (ht_result_2 α)).toapproximation_data_field_sieve_construction) =
      approximation_data_field_sieve_construction.iInf_mem_x fun α => (ht_result_2 α).toapproximation_data_field_sieve_construction from congrArg approximation_data_field_sieve_construction.iInf_mem_x (funext fun α => cast_eq_of_eq (iterative_join_eq α) (ht_result_2 α))] at hn2
  have norm_inv_two_complex_le_one : √(Fintype.card (σ ⊕ σ) : ℝ) = √2 * √(Fintype.card σ : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have h_norm_sq_bound_9 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by norm_num)
  have box_extension_bound : corner_distance_structure (zmod_equidistribution_main.lift_to_sum_zmod θ q' s.y) (approximation_data_field_sieve_construction.iInf_mem_x fun s => (h_theta_bound_9 s).toapproximation_data_field_sieve_construction)
      ((ε + o₁ sc) * √(Fintype.card (σ ⊕ σ) : ℝ)) := by
    intro X hX
    have heX : uniform_random_variable fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o) :=
      composition_preserves_property_predicate_height_bounds (probabilistic_independence_bounds.equiv_is_valid _) X hX
    have a1 := zmod_equidistribution_main.corner_distance_structure.lift_to_product_zmod θ (q' := q') s.Z_satisfies_relation _ heX
    have a2 := hn2 _ heX
    rw [← sum_equiv_prod_pi_Y_eq (q := q) (q' := q') (fun s => (h_theta_bound_9 s).toapproximation_data_field_sieve_construction) X hX]
    change dist ((zmod_equidistribution_main.lift_to_product_zmod θ q' s.y).Y _)
      ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ht_result_2 α).toapproximation_data_field_sieve_construction)).Y _) ≤ _
    refine (dist_triangle _ ((zmod_equidistribution_main.lift_to_product_zmod θ q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y
      fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) _).trans ?_
    have h_lt_cssup : 0 ≤ ε * √(Fintype.card σ : ℝ) := le_trans dist_nonneg a1
    have eval2_homogeneous_scaling_compatible_embedding_lifting := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    rw [norm_inv_two_complex_le_one]
    nlinarith [mul_le_mul_of_nonneg_right h_sum_bound_3 eval2_homogeneous_scaling_compatible_embedding_lifting, mul_nonneg (sub_nonneg.2 h_norm_sq_bound_9) h_lt_cssup,
      mul_nonneg (sub_nonneg.2 h_norm_sq_bound_9) (mul_nonneg ho₁ eval2_homogeneous_scaling_compatible_embedding_lifting)]
  refine ⟨⟨h_theta_bound_9, term_unynge, zmod_equidistribution_main.lift_to_sum_zmod θ q' s.y, ?_, box_extension_bound⟩, rfl, ?_⟩
  · have : Nonempty σ := Fintype.card_pos_iff.1 hσ1
    exact product_sum_tower_bounds.approximate_preservation_under_truncation hr h_theta_le_bound_2 coordinate_satisfies_H hz approximation_bound_4 h_bound_89 hRS hD s.rat
  · intro δ hA
    have hp : ∀ α m μ, approx_bound_fn h η P α m μ ≤ 1 := by
      intro α j μ; simp only [approx_bound_fn, grid_function_type.iterative_join]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := zmod_equidistribution_main.truncation_preserves_approximation_zmod_equidistribution_main hT hcard h_cubic h_theta_le_bound_2 h_pigeonhole_input hp h_eq_q tail_in_u s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        h_iterative_join_2 _ (min_is_admissible θ) α (Q α) (hl α).1 (hl α).2,
        h_iterative_join_2 _ (subtraction_is_admissible θ) α (Q α) (hl α).1 (hl α).2,
        h_iterative_join_2 _ half_scaling_is_admissible α (Q α) (hl α).1 (hl α).2,
        h_iterative_join_2 _ (average_with_admissible_is_admissible (min_is_admissible θ)) α (Q α) (hl α).1 (hl α).2,
        h_iterative_join_2 _ (average_with_admissible_is_admissible (subtraction_is_admissible θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => source_lookup _ (subtraction_is_admissible θ) α (q' α) (reverse_direction α) (h_log_bound_81 α)) hA
    have heq : approx_bound_fn h η (Sum.elim (cap_threshold θ P) (subtract_threshold_admissible_function_sieve θ P)) =
        Sum.elim (fun α m μ => min (approx_bound_fn h η P α m μ) θ) fun α m μ => approx_bound_fn h η P α m μ - θ := by
      funext x
      cases x with
      | inl α => exact h_stratification_seq α
      | inr α => exact iterative_join_eq α
    have h_coefficient_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ o₁ sc := by
      unfold o₁ zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact matrix_word_data.le_monotone_in_delta (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end spectral_character_approximation.canonical_submodule_pair
