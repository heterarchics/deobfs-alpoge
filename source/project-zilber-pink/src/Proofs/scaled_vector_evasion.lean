module
public import Proofs.field_sieve_construction
public import Proofs.field_approximation_condition
public import Proofs.scaled_coeff_approx
public import Proofs.field_sieve_separation
public import Proofs.projection_module_properties
public import Proofs.vojta_integral_functional
public import Proofs.independence_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace main_construction_data_additive_combinatorics_sieve

theorem scaled_vector_approximation (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, decreasing_truncated_sequence_prop sc.n (a i)) {V : ν → saturation_set → 𝓞 L} {x : w.W.M.F}
    (hx : w.good_reduction_element sc a V x) {matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} (h_key_result_3 : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) :
    (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x).step_mean = 0 ∧ w.approximation_sequence (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) (matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) (matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) (matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e) ∧
      sc.ω.weight_exception_sum_bound (1 / 10) fun P =>
        ∀ E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n), w.evasion_condition_field_sieve_construction_2 P sc.n sc.τ E V →
          dist (w.truncated_composition_in_kernel P (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x))
            (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i) (E i)) ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨h_sieve_weight_2, ⟨y, hy, hdy⟩, h_ae_nonsingular⟩ := hx
  have hc : ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ)) = matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_key_result_3
  refine ⟨?_, ⟨matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, h_sieve_weight_2, mul_zero]
  · have h := hy.smul matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal
    rwa [hc] at h
  · rw [normed_smul_metric_space.dist_smul_nnreal, hc]
    exact mul_le_mul_of_nonneg_left hdy h_key_result_3
  · unfold prime_weight_structure.weight_exception_sum_bound at h_ae_nonsingular ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h_ae_nonsingular
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP.1
    have hU : proper_analytic_action_data fun o i => E i o := by convert hE.1
    have hm := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.smul_rational_approximation_construction w.omega_is_good P h7 ha matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal hU
    have key : dist (w.truncated_composition_in_kernel P (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x)) (additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family w.omega_is_good P sc.n (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) E) ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e := by
      rw [hm, main_construction_data_additive_combinatorics_sieve.projection_is_homogeneous_nnreal]
      refine (normed_smul_metric_space.dist_smul_nnreal _ _ _).le.trans ?_
      rw [hc]
      exact mul_le_mul_of_nonneg_left (hQ E hE) h_key_result_3
    exact key

theorem main_construction_exists_field_sieve_construction {w : main_construction_data_additive_combinatorics_sieve L} {c : ℕ} (hc : 2 ≤ c) {sc : sieve_parameter_context} {g : Parameters} (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g)
    (hω : w.monotone_predicate_le sc.ω) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
    {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E signed_divisors.V := by
  classical
  rcases signed_divisors with ⟨j, τS, hcard, a, hst, hon, hle, matrix_entrywise_analytic_analytic_matrix_implicit_function, h_kronecker_delta_eq_one, h_consistency, hint, sieve_nonzero_cond, h_extra_bound_6, X, T₀, T₁, hc₀, hc₁,
    h_norm_le_t, U, map_cast_mul, hU₀, hU₁, hQb, galois_embedding, hN⟩
  have h_witness_35 := hN.1
  intro P hP
  have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hω hP
  obtain ⟨E, trunc_error_bound_2, sorted_enumeration_tail⟩ := galois_embedding P hP
  have h_proper_analytic_action_3 : proper_analytic_action_data (pair_height_add X (pair_height_add T₀ T₁)) := h_norm_le_t
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc (pair_height_add T₀ T₁) := (proper_analytic_action_data.snd h_proper_analytic_action_3).1
  have hX : proper_analytic_action_data X := proper_analytic_action_data.prod_fst_x h_proper_analytic_action_3
  have hXZ : Indep X (pair_height_add T₀ T₁) := proper_analytic_action_data.indep_2 h_proper_analytic_action_3
  have hV : ∀ i : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L),
      measurable_wrt (fun o => w.gamma_existence_2 P sc.n (i.2 • w.twisted_module_map 1 (U i.1) o)) (pair_height_add T₀ T₁) := by
    rintro ⟨γ, τ'⟩ o o' h
    obtain ⟨h0, h1⟩ : T₀ o = T₀ o' ∧ T₁ o = T₁ o' := Prod.ext_iff.mp h
    rcases γ with a | b
    · show w.gamma_existence_2 P sc.n (τ' • inv_apply_2 (w.ext_galois_basis 1) (U (.inl a) o)) = w.gamma_existence_2 P sc.n (τ' • inv_apply_2 (w.ext_galois_basis 1) (U (.inl a) o'))
      rw [hU₀ a o o' h0]
    · show w.gamma_existence_2 P sc.n (τ' • inv_apply_2 (w.ext_galois_basis 1) (U (.inr b) o)) = w.gamma_existence_2 P sc.n (τ' • inv_apply_2 (w.ext_galois_basis 1) (U (.inr b) o'))
      rw [hU₁ b o o' h1]
  have first_component_7 := sieve_card_bound.1
  obtain ⟨⟨-, term_kzinvj⟩, -, -, h_bound_114, -⟩ := first_component_7
  have hT := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have h_continuous_4 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx_3
  have h_t_le_t_pow_c : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx_3 (by omega)
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := by linarith
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_decay_bound_6 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ beta_in_t (by omega)
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have h_find_spec_3 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_diag _
  have h_succ_smul : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (P.2.one_lt).le
    exact one_le_pow₀ this
  obtain ⟨hQ, log_p_le_bound⟩ := hQb (.inr j)
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ (algebraic_closure_Q_in_C (.inr j) : ℝ) := by positivity
  have h_sign_map : (algebraic_closure_Q_in_C (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_log_height_nonneg_2 h_continuous_4) h_witness_35
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ algebraic_closure_Q_in_C (.inr j) := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ algebraic_closure_Q_in_C (.inr j) := hQ
  have h_pow_le_max_pow : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ beta_in_t
        _ ≤ algebraic_closure_Q_in_C (.inr j) := hPQ
        _ ≤ N := h_sign_map
    exact_mod_cast this
  obtain ⟨E', proper_analytic_data_6, ext_indep_prop, h_eval_eq_5⟩ := extended_independence_construction one_point_weighted_sum_probabilistic_independence_bounds hm (w.ext_galois_basis 1)
    (fun τ' : L ≃ₐ[ℚ] L => (w.ring_hom_map P h_weighted_homog_sum sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
    (w.bijectivity_of_composed_map h_weighted_homog_sum sc.n) hX hXZ hV (by convert trunc_error_bound_2)
  have hQe : Real.exp 1 ≤ (algebraic_closure_Q_in_C (.inr j) : ℝ) := by
    have h_ratio_bound_4 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc Real.exp 1 ≤ 3 := h_ratio_bound_4
      _ ≤ sc.T := by linarith
      _ ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) one_le_exp_beta
      _ ≤ (g.β * sc.T) ^ c := h_decay_bound_6
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := le_mul_of_one_le_left h_pow_le_max_pow h_succ_smul
      _ ≤ algebraic_closure_Q_in_C (.inr j) := hPQ
  have h_log_nonneg_14 : (1 : ℝ) ≤ Real.log (algebraic_closure_Q_in_C (.inr j)) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
    exact hQe
  have moller_character_formula : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    calc (Fintype.card w.D : ℝ) = (Fintype.card w.D : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (algebraic_closure_Q_in_C (.inr j)) := mul_le_mul_of_nonneg_left h_log_nonneg_14 moller_character_formula
      _ ≤ sc.T := log_p_le_bound
  have h_pos_n : (0 : ℝ) < N := by
    have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact this
  have prime_factor_result : (0 : ℝ) < g.β := g.beta_pos_x
  have commuting_prod_ne_zero : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have h4 : 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n) ≤ N := by
    have hk : 4 * g.β * sc.T ≤ (g.β * sc.T) ^ c * sc.T ^ c := by
      calc 4 * g.β * sc.T = (g.β * sc.T) * 4 := by ring
        _ ≤ (g.β * sc.T) ^ c * sc.T ^ c := mul_le_mul h_decay_bound_6 (by linarith) (by norm_num) h_pow_le_max_pow
    calc 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)
        ≤ 4 * g.β * (sc.T * ((P : ℕ) : ℝ) ^ sc.n) := by gcongr
      _ = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β * sc.T) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * ((g.β * sc.T) ^ c * sc.T ^ c) := by gcongr
      _ = (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) * sc.T ^ c := by ring
      _ ≤ (algebraic_closure_Q_in_C (.inr j) : ℝ) * sc.T ^ c := by gcongr
      _ ≤ N := h_witness_35
  have h_sum_bound_4 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / N ≤ sc.τ / 4 := by
    push_cast
    rw [div_le_iff₀ h_pos_n]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) =
        (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n
        = g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by positivity) (mul_nonneg moller_character_formula commuting_prod_ne_zero))
          (by linarith [sc.tau_positive])
  let idx : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) :=
    fun i => i.1.elim (Sum.inr i.2) fun γ => Sum.inl (γ, i.2)
  have hidx : Function.Bijective idx := by
    refine ⟨?_, ?_⟩
    · let inv : ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) :=
        fun k => k.elim (fun i => (some i.1, i.2)) fun τ => (none, τ)
      have hinv : Function.LeftInverse inv idx := by
        rintro ⟨_ | γ, τ⟩ <;> rfl
      exact hinv.injective
    · rintro (⟨γ, τ⟩ | τ)
      · exact ⟨(some γ, τ), rfl⟩
      · exact ⟨(none, τ), rfl⟩
  have hrd : ∀ z : 𝓞 L, w.gamma_existence_2 P sc.n z = w.ring_hom_map P h_weighted_homog_sum sc.n z := by
    intro z
    unfold main_construction_data_additive_combinatorics_sieve.gamma_existence_2
    rw [dif_pos h_weighted_homog_sum]
    rfl
  refine ⟨fun i => E' (idx i), ?_, ?_⟩
  · have := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config proper_analytic_data_6
      (Equiv.arrowCongr (Equiv.ofBijective idx hidx).symm (Equiv.refl _))
    convert this using 1
    all_goals first
      | (funext o; funext i; rfl)
      | rfl
      | exact Subsingleton.elim _ _
      | (funext o; rfl)
  · rintro (_ | γ) τ'
    · refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun o ho => ⟨τ', ?_⟩) (h_eval_eq_5.trans h_sum_bound_4)
      intro hc'
      apply ho
      show E' (Sum.inr τ') o = w.gamma_existence_2 P sc.n (τ' • inv_apply_2 (w.ext_galois_basis 1) (X o))
      rw [hc', hrd]
      rfl
    · exact (ext_indep_prop (γ, τ')).trans (sorted_enumeration_tail γ τ')

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
