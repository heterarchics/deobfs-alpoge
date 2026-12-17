module
public import Proofs.sieve_reindex_partition
public import Proofs.sieve_exponential_sum_identities
public import Proofs.shift_discrepancy_bounds
public import Proofs.entropy_bound_transform
public import Proofs.perm_group_action_commutes
public import Proofs.fiberwise_sum_injectivity
public import Proofs.cone_entropy_shift_identity
public import Proofs.convolution_shift_compat
public import Proofs.equidistribution_linear_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.convolution_two_element

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair additive_combinatorics_sieve.Cone spectral_character_approximation.global_zeta_properties

def core_W_prime_M_F (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : root_continuity_and_factorization Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (v : OnePoint (ZMod P)) :
    (w.core P).W'.M.F :=
  cone_construction_cone_evaluation_decomposition_2 (w.sys P h7) n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v

def A_res_M_F (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : root_continuity_and_factorization Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (x : OnePoint (algebraic_closure_zmod P)) :
    (w.A.res P).M.F :=
  (w.core P).core_morphism_map (core_W_prime_M_F w P h7 n e st σ' E (Function.invFun (onepoint_embedding_zmodp_to_k (P : ℕ)) x))

theorem two_element_type_univ {σ : Type} [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Unit Empty σ) :
    (Finset.univ : Finset σ) = {e.up (), e.lo ()} ∧ e.up () ≠ e.lo () := by
  refine ⟨?_, ?_⟩
  · ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact x.elim
  · intro h
    have := e.injective h
    simp at this

theorem convolution_shift_identity_convolution_two_element_2 {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (h : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (v : ℤ) :
    cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime p v) =
      mollifier_function_construction S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ mollifier_function_construction S n c E₂ := by
  rw [cone_image_modular_invariance S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem main_inequality_two_element {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ} (hW : prime_interval_and_condition_prop) {σ : Type} [Fintype σ] [DecidableEq σ]
    (e : root_continuity_and_factorization Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, decreasing_truncated_sequence_prop n (st α)) (intertwining_structured_decomposition_partition_3 : st_monotone_gap_condition e st)
    {b : ℕ → ℝ → ℝ≥0} (hb : decreasing_truncated_sequence_prop n b) (hle : ∀ α m μ, st α m μ ≤ b m μ)
    {lo hi : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    {k : ℕ} (ν : Fin k → ℤ) (hk : 3 ≤ k) (rpow_nonneg_bound : Function.Injective fun v => (ν v : ZMod p))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_lo_bound_2 : (σ' : ℝ) ≤ lo) (h_card_bound_25 : 4 * hi ≤ k * σ') (s : ℤ)
    {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) {Γ : Type} {V : product_finite_type → Γ} (hV : Loc V) :
    inner_product_form (((k : ℝ≥0) * σ')⁻¹ • fibonacci_map_zmod_p p (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S p ν) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (σ' • st (e.up ())) (σ' • st (e.lo ()))
                        (fun ω => E ω (e.up ())) (fun ω => E ω (e.lo ())) v) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime p s)) (kernel_quotient_path_construction W V) ≤
      inner_product_form (cone_module_from_family S n (fun _ => b) E) (kernel_quotient_path_construction W V) := by
  classical
  obtain ⟨huniv, kernel_nonzero_2⟩ := two_element_type_univ e
  set a := st (e.up ()) with a_norm_sq
  set c := st (e.lo ()) with h_c_def
  set E₁ : product_finite_type → ZMod (p ^ n) := fun ω => E ω (e.up ()) with h_approx_condition
  set E₂ : product_finite_type → ZMod (p ^ n) := fun ω => E ω (e.lo ()) with h_prob_indep_bound_5
  set N := entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S p ν with hN
  have h_decomposition_8 : uniform_random_variable (shifted_pair E₁ E₂) := entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.equidistributed_pair_iff (E := fun α ω => E ω α) hE kernel_nonzero_2
  have h_cast_left : N.card = k := entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.three_elements_card rpow_nonneg_bound
  have k_at_least_three : 3 ≤ N.card := h_cast_left ▸ hk
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_sigma_exists : (0 : ℝ) < σ' := lt_of_lt_of_le one_pos (by exact_mod_cast hσ1)
  have ha : decreasing_truncated_sequence_prop n a := hst _
  have hc : decreasing_truncated_sequence_prop n c := hst _
  have hac : ∀ i, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ := fun i μ _ =>
    ⟨(intertwining_structured_decomposition_partition_3 () i μ).1, (intertwining_structured_decomposition_partition_3 () i μ).2.1⟩
  have hd : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, σ' * a m μ = σ' * c m μ ∨
      (2 * μ / N.card ≤ ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ∧
        ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ≤ μ) := by
    intro m μ _
    obtain ⟨h1, -, h3, h4⟩ := intertwining_structured_decomposition_partition_3 () m μ
    rcases h4 with h4 | h4
    · left
      change σ' * st (e.up ()) m μ = σ' * st (e.lo ()) m μ
      rw [h4]
    · right
      have hc0 : (0 : ℝ) ≤ c m μ := (c m μ).2
      have imaginary_part_inequality : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h3
      have hane : a m μ ≠ 0 := by
        intro h0
        have : (a m μ : ℝ) = 0 := by exact_mod_cast h0
        change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
        linarith
      obtain ⟨hlo, hhi⟩ := hsupp (e.up ()) m μ hane
      rw [h_cast_left]
      push_cast
      change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
      constructor
      · rw [div_le_iff₀ transition_matrix_existence]
        nlinarith
      · nlinarith
  have one_point_weighted_sum_probabilistic_independence_bounds : Indep (shifted_pair E₁ E₂) (fun _ : product_finite_type => ()) := modular_update_probability.indep_trivial h_decomposition_8.1
  have hy : ∀ v ∈ N, stabilizer_of_coloring (fun _ : product_finite_type => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _
  have hs := spectral_character_approximation.canonical_submodule_pair.sieve_decomposition_identity_admissible_function_sieve S hW ha hc hac σ' k_at_least_three hd h_decomposition_8 one_point_weighted_sum_probabilistic_independence_bounds hy (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime p s)
  simp only [normed_smul_metric_space.op_zero_right, lipschitz_homomorphism_fiber_function.vanishing_of_constant_function] at hs
  rw [hs, smul_smul, show ((N.card : ℝ≥0)) = (k : ℝ≥0) by rw [h_cast_left]]
  have h_zero_ne_k : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_nonzero_eval : σ' ≠ 0 := by
    intro h0
    rw [h0] at hσ1
    exact absurd hσ1 (by norm_num)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ((k : ℝ≥0) * σ')⁻¹ * (k : ℝ≥0) = σ'⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ h_zero_ne_k, one_mul]
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
  set sh := cone_correction_term N.card (σ' • a) (σ' • c) with h_approx_cond_14
  have a_le_c : ∀ i, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, (σ' • c) i μ ≤ (σ' • a) i μ ∧ (σ' • a) (i + 1) μ ≤ (σ' • c) i μ :=
    fun i μ hμ => ⟨mul_le_mul_of_nonneg_left (hac i μ hμ).1 (by positivity), mul_le_mul_of_nonneg_left (hac i μ hμ).2 (by positivity)⟩
  obtain ⟨h_a_double_prime, hC'', h_is_integral_iff⟩ := cone_symmetric_reduction_cone (N := N) hW (step_function_approximation.scalar_mul_preserves_bound ha σ') (step_function_approximation.scalar_mul_preserves_bound hc σ')
    a_le_c k_at_least_three hd
  set A'' : ℕ → ℝ → ℝ≥0 := fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((σ' • a) m - sh m) with h_step_indicator_def
  set C'' : ℕ → ℝ → ℝ≥0 := fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((σ' • c) m + sh m) with h_step_indicator
  have complexification_tensor_lift : cone_construction_cone_evaluation_decomposition_2 S n (σ' • a - sh) (σ' • c + sh) E₁ E₂ (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime p s) =
      cone_construction_cone_evaluation_decomposition_2 S n A'' C'' E₁ E₂ (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime p s) :=
    step_function_structure_matrix_step_filtration_foundations.cone_map_congr S (fun i μ hμ => by simp [h_step_indicator_def, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ])
      (fun i μ hμ => by simp [h_step_indicator, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]) _
  have hX : uniform_random_variable (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) :=
    (cone_pairing_decomposition.independence_add_scalar_multiple h_decomposition_8 (s : ZMod (p ^ n))).fst_2
  rw [complexification_tensor_lift, convolution_shift_identity_convolution_two_element_2 S h_a_double_prime hC'' (fun m μ hμ => (h_is_integral_iff m μ hμ).2) h_decomposition_8 s, normed_smul_metric_space.smul_dist_add,
    ← cone_construction_smul S h_a_double_prime _ hX, ← cone_construction_smul S hC'' _ h_decomposition_8.snd]
  set g : Matrix σ σ ℤ := Matrix.transvection (e.up ()) (e.lo ()) s with hg
  set b'' : σ → ℕ → ℝ → ℝ≥0 := fun α => if α = e.up () then σ'⁻¹ • A'' else σ'⁻¹ • C'' with h_b_elem
  have alg_hom_result : ∀ ω, (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.up ()) =
      E ω (e.up ()) + (s : ZMod (p ^ n)) * E ω (e.lo ()) ∧
      (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.lo ()) = E ω (e.lo ()) := by
    intro ω
    simp [hg, Matrix.mulVec, dotProduct, Matrix.transvection, huniv, Finset.sum_pair kernel_nonzero_2, kernel_nonzero_2, kernel_nonzero_2.symm,
      Matrix.one_apply]
  have g_lt_encard : cone_module_from_family S n b'' (fun ω => Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) =
      mollifier_function_construction S n (σ'⁻¹ • A'') (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂ mollifier_function_construction S n (σ'⁻¹ • C'') E₂ := by
    rw [cone_module_from_family, huniv, modular_pair_constructions.finset_sum_pair kernel_nonzero_2]
    congr 1
    · simp only [h_b_elem, ite_true]
      congr 1
      funext ω
      exact (alg_hom_result ω).1
    · simp only [h_b_elem, kernel_nonzero_2.symm, ite_false]
      congr 1
      funext ω
      exact (alg_hom_result ω).2
  have h_decreasing_seq_3 : ∀ α, decreasing_truncated_sequence_prop n (b'' α) := by
    intro α
    by_cases h : α = e.up ()
    · simp only [h_b_elem, h, ite_true]; exact step_function_approximation.scalar_mul_preserves_bound h_a_double_prime _
    · simp only [h_b_elem, h, ite_false]; exact step_function_approximation.scalar_mul_preserves_bound hC'' _
  have h_k_g_snd : ∀ (f : ℝ → ℝ≥0) μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ ≤ f μ := fun f μ => by
    unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
    exact Set.indicator_le_self _ _ μ
  have pos_diff_sum : 0 < σ' := pos_iff_ne_zero.2 h_nonzero_eval
  have h_erase_last_prop : ∀ α m μ, b'' α m μ ≤ b m μ := by
    intro α m μ
    have bound_monotone_exponent : σ'⁻¹ * A'' m μ ≤ a m μ := by
      rw [inv_mul_le_iff₀ pos_diff_sum]
      refine (h_k_g_snd _ μ).trans ?_
      exact tsub_le_self
    by_cases h : α = e.up ()
    · simp only [h_b_elem, h, ite_true, Pi.smul_apply, smul_eq_mul]
      exact bound_monotone_exponent.trans (hle _ m μ)
    · simp only [h_b_elem, h, ite_false, Pi.smul_apply, smul_eq_mul]
      refine le_trans ?_ (hle (e.up ()) m μ)
      by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
      · exact le_trans (mul_le_mul_of_nonneg_left (h_is_integral_iff m μ hμ).1 (by positivity)) bound_monotone_exponent
      · simp [h_step_indicator, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
  have det_bound_divisibility : IsUnit ((g.det : ℤ) : ZMod p) := by
    rw [hg, Matrix.det_transvection_of_ne _ _ kernel_nonzero_2]
    simp
  rw [← g_lt_encard]
  exact spectral_character_approximation.jacobian_chart_compatibility_lifting.matrix_transform_entropy_bound S h_decreasing_seq_3 hb h_erase_last_prop g det_bound_divisibility hE hV

theorem distinct_columns_independent {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : product_finite_type → σ → ZMod (p ^ n)} (hF : uniform_random_variable F) {α γ : σ} (hαγ : α ≠ γ) :
    uniform_random_variable (shifted_pair (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

theorem scalar_mul_preserves_convolution_two_element {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem pair_independence_implies_first {p n : ℕ} [Fact p.Prime] {A B : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair A B)) : uniform_random_variable A :=
  h.comp (surjective_add_hom_is_measurable (AddMonoidHom.fst (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(q, 0), rfl⟩)

theorem relation_symmetry_convolution_two_element {p n : ℕ} [Fact p.Prime] {A B : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair A B)) : uniform_random_variable B :=
  h.comp (surjective_add_hom_is_measurable (AddMonoidHom.snd (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(0, q), rfl⟩)

theorem up_lo_distinct {σ : Type} (e : root_continuity_and_factorization Unit Empty σ) : e.up () ≠ e.lo () := by
  intro h
  have := e.injective h
  simp at this

theorem convolution_shift_identity_convolution_two_element_3 {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (h : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (v : ℤ) :
    cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime p v) =
      mollifier_function_construction S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ mollifier_function_construction S n c E₂ := by
  rw [cone_image_modular_invariance S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem multi_convolution_product_formula (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (e : root_continuity_and_factorization Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, decreasing_truncated_sequence_prop n (st α))
    (intertwining_structured_decomposition_partition_3 : st_monotone_gap_condition e st) {k : ℕ} (ν : Fin k → ℤ)
    (σ' : ℝ≥0) (s : ℤ) {E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun ω α => E α ω) :
    (∀ v, A_res_M_F w P h7 n e st σ' E (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      σ' • (w.parallel_set P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
        w.parallel_set P n (st (e.lo ())) (E (e.lo ())))) ∧
    limit_of_frobenius_twists (P : ℕ) (Finset.univ.image fun v => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) (A_res_M_F w P h7 n e st σ' E)
        (((s : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      (w.core P).core_morphism_map (fibonacci_map_zmod_p (P : ℕ) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S P ν) (core_W_prime_M_F w P h7 n e st σ' E) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime P s)) := by
  have h_trunc_error_bound : uniform_random_variable (shifted_pair (E (e.up ())) (E (e.lo ()))) := distinct_columns_independent hE (up_lo_distinct e)
  have hsa : decreasing_truncated_sequence_prop n (σ' • st (e.up ())) := scalar_mul_preserves_convolution_two_element (hst _) σ'
  have eval2_homogeneous_scaling_compatible_embedding_lifting : decreasing_truncated_sequence_prop n (σ' • st (e.lo ())) := scalar_mul_preserves_convolution_two_element (hst _) σ'
  have hint : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ), (σ' • st (e.up ())) (m + 1) μ ≤ (σ' • st (e.lo ())) m μ :=
    fun m μ _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (intertwining_structured_decomposition_partition_3 () m μ).2.1 (by positivity)
  refine ⟨fun v => ?_, ?_⟩
  · have hr : (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = onepoint_embedding_zmodp_to_k (P : ℕ) (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.slope_at_prime P (ν v)) :=
      (entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.onepoint_embedding_cast_identity (ν v)).symm
    simp only [A_res_M_F]
    rw [hr, Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (P : ℕ)).injective]
    simp only [core_W_prime_M_F]
    rw [convolution_shift_identity_convolution_two_element_3 (w.sys P h7) hsa eval2_homogeneous_scaling_compatible_embedding_lifting hint h_trunc_error_bound (ν v)]
    have hu1 : uniform_random_variable (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) :=
      pair_independence_implies_first (entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition.independence_add_scalar_multiple h_trunc_error_bound _)
    have hu2 : uniform_random_variable (E (e.lo ())) := relation_symmetry_convolution_two_element h_trunc_error_bound
    rw [cone_construction_smul (w.sys P h7) (hst _) σ' hu1, cone_construction_smul (w.sys P h7) (hst _) σ' hu2, ← normed_smul_metric_space.smul_dist_add,
      Core.nnonneg_smul, Core.additive_probabilistic_independence_bounds]
    simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, h7, dite_true]
  · simp only [entropy_decomposition_determinant.probabilistic_independence_bounds.fibonacci_map_zmod_p, Core.core_morphism_map]
    rw [← commorphism_preserves_weighted_sum]
    congr 1
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair.threshold_Y_S, Finset.map_eq_image, Finset.image_image]
    congr 1

theorem prime_avoidance_injection (c : ℕ) (hc : 1 ≤ c) (sc : sieve_parameter_context) (g : Parameters) (hR : main_hypothesis_bundle_main_sieve_estimate c sc g) {k : ℕ}
    (ν : Fin k → ℤ) (hν : Function.Injective ν) (h_length_bound_2 : (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) {H : ℝ} (hH : 1 ≤ H)
    (log_bound_30 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)) (diff_helper : ∀ v, (|ν v| : ℝ) ≤ H) (s : ℤ)
    (hs : matrix_word_data.good_point_condition_predicate_height_bounds ν (s, 1)) (h_exp_bound_35 : (|s| : ℝ) ≤ H) :
    sc.ω.weight_exception_sum_bound (1 / 8) fun P => 7 ≤ (P : ℕ) ∧ Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (s : ZMod P) ≠ (ν v : ZMod P) := by
  obtain ⟨⟨_, _⟩, _, _, h_bound_122, term_rcuemq, _, _, _, _⟩ := hR
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
  have beta_in_t : 100 ≤ g.β * sc.T := by nlinarith
  have hlo : (7 : ℝ) ≤ sc.lo :=
    le_trans (by linarith) (le_trans (le_self_pow₀ (by linarith) hc0) term_rcuemq)
  have h7 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have := (sc.scaled_component_has P hP).1
    exact_mod_cast (show (7 : ℝ) ≤ (P : ℕ) by linarith)
  have h_symplectic_invariance : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have k_le_t_2 : (k : ℝ) ≤ sc.T := h_length_bound_2.trans h_symplectic_invariance
  set N : Finset ℤ := Finset.univ.image ν with hN
  have hsN : s ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨v, _, boolean_component_weight⟩
    exact hs.2 v (by rw [boolean_component_weight]; ring)
  have nat_le_mul_height : ∀ v ∈ N, |(v : ℝ)| ≤ H := by
    intro v boolean_component_weight
    rw [hN, Finset.mem_image] at boolean_component_weight
    obtain ⟨u, _, rfl⟩ := boolean_component_weight
    exact_mod_cast diff_helper u
  have hM := inj_on_zmod_modulus_bound sc.ω hH nat_le_mul_height hsN (by exact_mod_cast h_exp_bound_35)
  have hcard : (N.card : ℝ) ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := ν)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_iterate_grow : sc.T ^ 2 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he0]
    have h_ramification_tower : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
    calc sc.T ^ 2 * sc.e ≤ sc.T ^ 2 * (1 / sc.T) := by gcongr
      _ = sc.T := by field_simp
      _ ≤ sc.G := sc.t_upper_bound
  have hΛ : sc.T ^ 4 ≤ sc.ω.Λ := by
    calc sc.T ^ 4 ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx (by norm_num)
      _ = (sc.T ^ 2) ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := by gcongr
      _ ≤ sc.ω.Λ := sc.scale_bound
  have h_norm_nonzero : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) hΛ
  have nonvanishing_log_representation : Real.log (2 * H) ≤ sc.T + 1 := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hw : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤ 1 / 8 := by
    rw [div_le_iff₀ h_norm_nonzero]
    have h1 : ((N.card : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith) 2
    have h2 : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (sc.T + 1) :=
      mul_le_mul h1 nonvanishing_log_representation h_log_nonneg_59 (by positivity)
    have h3 : (sc.T + 1) ^ 2 * (sc.T + 1) ≤ 8 * sc.T ^ 3 := by nlinarith
    have h4 : 64 * sc.T ^ 3 ≤ sc.T ^ 4 := by
      have : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  refine (prime_weight_structure.weight_exception_sum_bound.mono sc.ω hM hw fun P hP hinj => ⟨h7 P hP, fun v u hvu => ?_, fun v integrality_under_hasse_derivative_property => ?_⟩)
  · apply hν
    exact hinj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ u))) hvu
  · have := hinj (Finset.mem_insert_self s N)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v))) integrality_under_hasse_derivative_property
    exact hs.2 v (by rw [this]; ring)


end spectral_character_approximation.convolution_two_element
