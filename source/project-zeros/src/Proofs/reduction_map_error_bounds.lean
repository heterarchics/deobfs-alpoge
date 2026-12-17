module
public import Proofs.approximation_map_existence_3
public import Proofs.embedding_sum_additivity
public import Proofs.approximation_distance_bound_9
public import Proofs.density_ratio_linearity
public import Proofs.covering_contraction
public import Proofs.field_sieve_approximation_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.reduction_map_error_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem dist_bound_via_observations (hω : w.tendsto_to_zero_transverse_tendsto sc.ω) (h_case : w.supported_by_K_only ≤ sc.T) {x x' : w.W.M.F} {R' B' e' η ε : ℝ}
    (hx : w.approximation_sequence x sc.G sc.G (sc.e / sc.T ^ 2)) (hx' : w.approximation_sequence x' R' B' e') (hR' : R' ≤ 5 * sc.G)
    (hB' : B' ≤ 100 * sc.G ^ 5 / sc.e) (coroot_commutes_with_other_e : e' ≤ sc.e / sc.T) (hε : ε ≤ 1 / 2)
    (h : sc.ω.weight_exception_sum_bound ε fun P => dist (w.residual_map P x) (w.residual_map P x') ≤ η) :
    dist x x' ≤ η + 10 * sc.e := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he0 := sc.chain_edge_lengths_positive
  have hG : 100 ≤ sc.G := hT.trans h_ideal_gen_prop
  have he1 : sc.e ≤ 1 / 100 := sc.linear_log_cubic_bound.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hK : 0 < sc.e ^ 2 / (8 * (6 * sc.G)) := by positivity
  have h_extra_8 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e := le_div_self (by positivity) he0 (by linarith)
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have h_log_cubed_eq_2 := density_ratio_evaluation_linearity.ratio_bound_eight (d := (Fintype.card w.D : ℝ)) (cl := w.supported_by_K_only) (B₁ := sc.G) (B₂ := B')
    (Λ := sc.ω.Λ) hG he0 he1 (by linarith) (by linarith) (by linarith) h_extra_8 hB' sc.scale_bound
  have hε' : ε + (Fintype.card w.D : ℝ) * (sc.G + B' + w.supported_by_K_only * (6 * sc.G) * (2 * (6 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (8 * (6 * sc.G)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.dist_bound_via_covering hx hx' he0 (by linarith) (by linarith) hK sc.ω hω h hε'
  have hsq : Real.sqrt (8 * (6 * sc.G) * (sc.e ^ 2 / (8 * (6 * sc.G)))) = sc.e := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (6 * sc.G) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he0.le
  rw [hsq] at hd
  have analytic_approx : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) hT
  have iterated_tower_bounds_2 : sc.e / sc.T ^ 2 ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) (by nlinarith)
  linarith

theorem good_element_implies_property {m : ℕ} {a : bounded_measurable_function L} (ha : chain_and_tails_property w sc c B m a) : ∀ τ, decreasing_truncated_sequence_prop m (a τ) := by
  obtain ⟨-, -, g, -, -, h_main_implication_2⟩ := ha
  exact fun τ => (h_main_implication_2 τ).1

theorem threshold_monotone {P : Nat.Primes} {n : ℕ} {E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)}
    {V : Unit → product_finite_type → 𝓞 L} (h : w.evasion_condition_field_sieve_construction_2 P n (sc.τ / 4) E V) : w.evasion_condition_field_sieve_construction_2 P n sc.τ E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith [sc.tau_positive_2])⟩

open Classical in
theorem reduce_additivity_error {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (ha' : chain_and_tails_property w sc c B m a') (h_idempotent_9 : chain_and_tails_property w sc c B m (a + a')) (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q}
    (hX : uniform_random_variable X) : dist (R.sieve_map_definition (a + a') q X) (R.sieve_map_definition a q X ⊞₂ R.sieve_map_definition a' q X) ≤ 15 * sc.e := by
  obtain ⟨h_case, hIn, hn⟩ := approximation_map_existence.std_consequences ha
  obtain ⟨-, -, M0⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R h_idempotent_9 hq hX
  obtain ⟨hy0, -, gram_determinant_properties⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha hq hX
  obtain ⟨h_valued_nonzero, -, M2⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha' hq hX
  rw [hn] at M0 gram_determinant_properties M2
  obtain ⟨hA, hC⟩ := addition_approximation_distance.addition_preserves_approximation_and_distance_bound sc hIn h_case hy0 h_valued_nonzero (R.approx X ha hq hX) (R.approx X ha' hq hX)
  have he0 := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.linear_log_cubic_bound.trans (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)
  have hM := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω M0 gram_determinant_properties) M2) hC
  have v_le_bound_expr : sc.ω.weight_exception_sum_bound (1 / 10 + 1 / 10 + 1 / 10 + sc.e) fun P =>
      dist (w.residual_map P (R.sieve_map_definition (a + a') q X)) (w.residual_map P (R.sieve_map_definition a q X ⊞₂ R.sieve_map_definition a' q X)) ≤ 5 * sc.e := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨⟨⟨d0, d1⟩, d2⟩, d3⟩
    obtain ⟨E, hE⟩ := approximation_map_existence.exists_error_correction hc h_idempotent_9 hq hX P hP
    have h_k_exists_2 := threshold_monotone (sc := sc) hE
    have e0 : dist (w.residual_map P (R.sieve_map_definition (a + a') q X))
        (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m ((a + a') p.2) (E p)) ≤ sc.e := d0 E h_k_exists_2
    have e1 : dist (w.residual_map P (R.sieve_map_definition a q X))
        (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a p.2) (E p)) ≤ sc.e := d1 E h_k_exists_2
    have e2 : dist (w.residual_map P (R.sieve_map_definition a' q X))
        (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a' p.2) (E p)) ≤ sc.e := d2 E h_k_exists_2
    have hCA := sum_additivity_over_embeddings_2.sum_additivity_over_embeddings (w := w) P (good_element_implies_property ha) (good_element_implies_property ha') E (by convert hE.1)
    replace e0 : dist (w.residual_map P (R.sieve_map_definition (a + a') q X))
        ((span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a p.2) (E p)) ⊞₂
          (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a' p.2) (E p))) ≤ sc.e :=
      (congrArg (dist (w.residual_map P (R.sieve_map_definition (a + a') q X))) hCA.symm).trans_le e0
    have h_off_diag_zero_2 := op_lipschitz (w.residual_map P (R.sieve_map_definition a q X)) (w.residual_map P (R.sieve_map_definition a' q X))
      (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a p.2) (E p))
      (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a' p.2) (E p))
    have t1 := dist_triangle (w.residual_map P (R.sieve_map_definition (a + a') q X))
      ((span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a p.2) (E p)) ⊞₂
        (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a' p.2) (E p)))
      (w.residual_map P (R.sieve_map_definition a q X) ⊞₂ w.residual_map P (R.sieve_map_definition a' q X))
    have t2 := dist_triangle (w.residual_map P (R.sieve_map_definition (a + a') q X)) (w.residual_map P (R.sieve_map_definition a q X) ⊞₂ w.residual_map P (R.sieve_map_definition a' q X))
      (w.residual_map P (R.sieve_map_definition a q X ⊞₂ R.sieve_map_definition a' q X))
    rw [dist_comm] at h_off_diag_zero_2 d3
    linarith
  have := dist_bound_via_observations hIn h_case (R.approx X h_idempotent_9 hq hX) hA le_rfl le_rfl le_rfl (by linarith) v_le_bound_expr
  linarith

open Classical in
theorem reduce_scalar_mult_error {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c)
    (ha : chain_and_tails_property w sc c B m a) (h_param_4 : chain_and_tails_property w sc c B m (κ • a)) (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q}
    (hX : uniform_random_variable X) : dist (R.sieve_map_definition (κ • a) q X) (κ • R.sieve_map_definition a q X) ≤ 12 * sc.e := by
  obtain ⟨h_case, hIn, hn⟩ := approximation_map_existence.std_consequences ha
  obtain ⟨-, -, M0⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R h_param_4 hq hX
  obtain ⟨-, -, gram_determinant_properties⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha hq hX
  rw [hn] at M0 gram_determinant_properties
  have hT := sc.sc_T_lower_bound
  have he0 := sc.chain_edge_lengths_positive
  have hG : 100 ≤ sc.G := hT.trans sc.t_upper_bound
  have hA := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.scalar_mult_preserves_additive_combinatorics_sieve w (R.approx X ha hq hX) hκ (by linarith)
  have hM := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω M0 gram_determinant_properties
  have v_le_bound_expr : sc.ω.weight_exception_sum_bound (1 / 10 + 1 / 10) fun P =>
      dist (w.residual_map P (R.sieve_map_definition (κ • a) q X)) (w.residual_map P (κ • R.sieve_map_definition a q X)) ≤ 2 * sc.e := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨d0, d1⟩
    obtain ⟨E, hE⟩ := approximation_map_existence.exists_error_correction hc ha hq hX P hP
    have h_k_exists_2 := threshold_monotone (sc := sc) hE
    have e0 : dist (w.residual_map P (R.sieve_map_definition (κ • a) q X))
        (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m ((κ • a) p.2) (E p)) ≤ sc.e := d0 E h_k_exists_2
    have e1 : dist (w.residual_map P (R.sieve_map_definition a q X))
        (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a p.2) (E p)) ≤ sc.e := d1 E h_k_exists_2
    have hCS := density_ratio_evaluation_linearity.product_evaluation_linearity w P (good_element_implies_property ha) κ E (by convert hE.1)
    replace e0 : dist (w.residual_map P (R.sieve_map_definition (κ • a) q X))
        (κ • span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a p.2) (E p)) ≤ sc.e :=
      (congrArg (dist (w.residual_map P (R.sieve_map_definition (κ • a) q X))) hCS.symm).trans_le e0
    rw [additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.operator_homogeneity]
    have h_finrank_sum_eq : dist (κ • w.residual_map P (R.sieve_map_definition a q X))
        (κ • span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a p.2) (E p)) ≤ sc.e := by
      refine (le_of_eq (entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal κ _ _)).trans ?_
      have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
      exact (mul_le_of_le_one_left dist_nonneg hκ').trans e1
    exact (dist_triangle _ (κ • span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a p.2) (E p))
      _).trans ((add_le_add e0 ((dist_comm _ _).trans_le h_finrank_sum_eq)).trans (by linarith))
  have h_one_le_t_pow_2 : sc.e / sc.T ^ 2 ≤ sc.e / sc.T := div_le_div_of_nonneg_left he0.le (by linarith) (by nlinarith)
  have h_extra_8 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e :=
      le_div_self (by positivity) he0 (sc.linear_log_cubic_bound.trans (by rw [div_le_one (by linarith)]; linarith))
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have := dist_bound_via_observations hIn h_case (R.approx X h_param_4 hq hX) hA (by linarith) h_extra_8 h_one_le_t_pow_2 (by norm_num) v_le_bound_expr
  linarith

theorem reduce_sum_error_list {ν : Type} [DecidableEq ν] {m q : ℕ} [NeZero q] {a : ν → bounded_measurable_function L} (hc : 1 ≤ c)
    (ha : ∀ i, chain_and_tails_property w sc c B m (a i)) (valuation_bound_estimate_discriminant_solution_decomposition : ∀ s : Finset ν, chain_and_tails_property w sc c B m (∑ i ∈ s, a i))
    (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) (l : List ν) (hl : l.Nodup) :
    dist (R.sieve_map_definition (l.map a).sum q X) ((l.map fun i => R.sieve_map_definition (a i) q X).foldr (· ⊞₂ ·) 0) ≤
      15 * sc.e * l.length := by
  induction l with
  | nil => simp [R.zero q X]
  | cons i l ih =>
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    have hS : chain_and_tails_property w sc c B m (l.map a).sum := by
      have h := valuation_bound_estimate_discriminant_solution_decomposition l.toFinset
      rwa [List.sum_toFinset _ hl'] at h
    have hiS : chain_and_tails_property w sc c B m (a i + (l.map a).sum) := by
      have h := valuation_bound_estimate_discriminant_solution_decomposition (i :: l).toFinset
      rwa [List.sum_toFinset _ hl, List.map_cons, List.sum_cons] at h
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
    have h1 := reduce_additivity_error R hc (ha i) hS hiS hq hX
    have h2 := op_lipschitz (R.sieve_map_definition (a i) q X) (R.sieve_map_definition (l.map a).sum q X) (R.sieve_map_definition (a i) q X)
      ((l.map fun i => R.sieve_map_definition (a i) q X).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at h2
    have h3 := dist_triangle (R.sieve_map_definition (a i + (l.map a).sum) q X) (R.sieve_map_definition (a i) q X ⊞₂ R.sieve_map_definition (l.map a).sum q X)
      (R.sieve_map_definition (a i) q X ⊞₂ (l.map fun i => R.sieve_map_definition (a i) q X).foldr (· ⊞₂ ·) 0)
    have ih' := ih hl'
    push_cast
    linarith

theorem dist_additivity_bound {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m a')
    (h_idempotent_9 : chain_and_tails_property w sc c B m (a + a')) (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    dist (R.sieve_map_definition (a + a') q X) (R.sieve_map_definition a q X ⊞₂ R.sieve_map_definition a' q X) ≤ sc.e * sc.T ^ 2 := by
  have h := reduce_additivity_error R hc ha ha' h_idempotent_9 hq hX
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have iterated_tower_bounds_2 : (15 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem dist_scalar_mult_bound {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (h_param_4 : chain_and_tails_property w sc c B m (κ • a)) (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    dist (R.sieve_map_definition (κ • a) q X) (κ • R.sieve_map_definition a q X) ≤ sc.e * sc.T ^ 2 := by
  have h := reduce_scalar_mult_error R hκ hc ha h_param_4 hq hX
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have iterated_tower_bounds_2 : (12 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem dist_summation_bound {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → bounded_measurable_function L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, chain_and_tails_property w sc c B m (a i)) (hs : chain_and_tails_property w sc c B m (∑ i, a i))
    (valuation_bound_estimate_discriminant_solution_decomposition : ∀ s : Finset ν, chain_and_tails_property w sc c B m (∑ i ∈ s, a i))
    (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    dist (R.sieve_map_definition (∑ i, a i) q X) (span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h := reduce_sum_error_list R hc ha valuation_bound_estimate_discriminant_solution_decomposition hq hX (Finset.univ : Finset ν).toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList, Finset.length_toList, Finset.card_univ] at h
  have hb : (span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) q X) =
      (((Finset.univ : Finset ν).toList.map fun i => R.sieve_map_definition (a i) q X).foldr (· ⊞₂ ·) 0) := rfl
  rw [hb]
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have h1 : 15 * sc.e * (Fintype.card ν : ℝ) ≤ 15 * sc.e * sc.T := mul_le_mul_of_nonneg_left hν (by positivity)
  have hp : 0 ≤ sc.e * sc.T := by positivity
  have h2 : 15 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (15 : ℝ) ≤ sc.T by linarith) hp
    nlinarith
  refine h.trans ?_
  linarith

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.reduction_map_error_bounds
