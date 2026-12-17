module

public import Proofs.automorphism_energy
public import Proofs.reduction_approximation
public import Proofs.projection_contraction_props
public import Proofs.depth_pair_congruence
public import Proofs.modular_cover_approximation
public import Proofs.sigma_twist_equivalence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem dist_bound_two_constructions {m q q' q'' : ℕ} [NeZero q] [NeZero q'] [NeZero q''] {a a' : bounded_measurable_function L}
    (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m a') (hle : ∀ τ k μ, a τ k μ ≤ a' τ k μ)
    (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m q') (hq'' : is_admissible_packing w sc m q'') {X : product_finite_type → vec_mod_q w.D q}
    {Y : product_finite_type → vec_mod_q w.D q'} {X' : product_finite_type → vec_mod_q w.D q''} (hXY : uniform_random_variable (shifted_pair X Y)) (hX' : uniform_random_variable X') (s : 𝓞 L)
    (hs : s = 1 ∨ s = -1) (h : probability_x (fun o => w.twisted_module_map 1 X' o ≠ w.twisted_module_map 1 X o + s * w.twisted_module_map 1 Y o) ≤ sc.τ / 8) :
    dist (R.sieve_map_definition a q'' X' ⊞₂ R.sieve_map_definition a' q' Y) (R.sieve_map_definition a q X ⊞₂ R.sieve_map_definition a' q' Y) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hm1, hmn, g, sieve_card_bound, h_card_le_iterate, hon⟩ := ha
  have ha₀ : chain_and_tails_property w sc c B m a := ⟨hm1, hmn, g, sieve_card_bound, h_card_le_iterate, hon⟩
  obtain ⟨-, -, g', -, -, h_eigen⟩ := id ha'
  obtain ⟨hX, hY, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  have depth_n_eq_m : (sieve_parameter_context.depth sc m).n = m := sieve_parameter_context.depth_n_equals_m hm1 hmn
  have hx := depth_congruence.depth_pair_congruence R ha₀ ha' hq'' hq' hX' hY
  have hx' := depth_congruence.depth_pair_congruence R ha₀ ha' hq hq' hX hY
  obtain ⟨⟨⟨-, term_dkpmwk⟩, -, -, h_bound_122, term_rcuemq, -⟩, -, volume_real_thin_eq, supported_by_k_3⟩ := sieve_card_bound
  have opaque_X_property_from_group_data : w.tendsto_to_zero_transverse_tendsto sc.ω := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.omega_is_valid w volume_real_thin_eq
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have tower_degree_lower_bound : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have h_supported_by_k_2 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans tower_degree_lower_bound
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have c_lt_length : w.supported_by_K_only ≤ sc.T := (le_self_pow₀ h_supported_by_k_2 (by norm_num : (10 : ℕ) ≠ 0)).trans supported_by_k_3
  have h32 : 32 * w.supported_by_K_only ≤ sc.T := by
    rcases le_or_gt w.supported_by_K_only 2 with h2 | h2
    · linarith
    · have h_sub_ne_zero : (2 : ℝ) ^ 9 ≤ w.supported_by_K_only ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have eval_sum_result : w.supported_by_K_only ^ 10 = w.supported_by_K_only * w.supported_by_K_only ^ 9 := by ring
      nlinarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ analytic_approx hc0).trans h_bound_122
  have beta_ne_zero : 0 < g.β := by linarith
  have h_product_ge_one : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_product_ge_one hc0).trans term_rcuemq
  have h_lo_le_one : 1 ≤ sc.lo := h_product_ge_one.trans hlo
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have h_tau_fixed_2 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right term_dkpmwk beta_ne_zero.le
    rwa [inv_mul_cancel₀ beta_ne_zero.ne'] at this
  have h_card_bound_46 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.supported_by_K_only) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : w.supported_by_K_only ≤ sc.τ * g.β * w.supported_by_K_only := le_mul_of_one_le_left (by linarith) h_tau_fixed_2
    linarith
  have h_local_analytic_frac : Loc (fun _ : product_finite_type => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_alg_indep_apply : H (fun _ : product_finite_type => ()) ≤ (sieve_parameter_context.depth sc m).T ^ 2 := by
    have : H (fun _ : product_finite_type => ()) = 0 := by simp [H, probability_x]
    rw [this]
    positivity
  have key := distance_bound_via_reduction (sd := sieve_parameter_context.depth sc m) c_lt_length opaque_X_property_from_group_data hx hx' h_local_analytic_frac h_local_analytic_frac h_alg_indep_apply h_alg_indep_apply
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right] at key
    calc _ ≤ 0 + (sieve_parameter_context.depth sc m).e * (sieve_parameter_context.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.multiplicative_submultiplicative := opaque_X_property_from_group_data hP
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have log_height_nonneg : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans h_diag
  have p_eq_maximal_ideal : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag m
  have pow_nonneg_y : 0 ≤ sc.Y ^ m := pow_nonneg log_height_nonneg m
  have hQ : sc.Y ^ m * sc.lo ≤ min (q : ℝ) (q' : ℝ) := le_min hq.1 hq'.1
  have q_pos_3 : (0 : ℝ) < ((min q q' : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_min (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.pos_of_ne_zero (NeZero.ne q')))
  have hPQ : (P : ℕ) ^ (sieve_parameter_context.depth sc m).n ≤ min q q' := by
    rw [depth_n_eq_m]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ ((min q q' : ℕ) : ℝ) := by
      push_cast
      calc ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := p_eq_maximal_ideal
        _ ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right pow_nonneg_y h_lo_le_one
        _ ≤ _ := hQ
    exact_mod_cast this
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) : ℝ) / ((min q q' : ℕ) : ℝ) ≤
      sc.τ / 32 := by
    rw [div_le_iff₀ q_pos_3, depth_n_eq_m]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left p_eq_maximal_ideal (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right h_card_bound_46 pow_nonneg_y
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * min (q : ℝ) (q' : ℝ) := mul_le_mul_of_nonneg_left hQ (by positivity)
  obtain ⟨E', h_k_exists_2⟩ := modular_cover_approximation.existence_of_modular_cover w hSp (sieve_parameter_context.depth sc m).n (min q q') hPQ
    (min_le_left _ _) (min_le_right _ _) hXY
  have hE := modular_cover_approximation.approximation_shift_sign w hSp h_k_exists_2 s hs h
  have hA : ∀ i : Fin 2 × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (![a, a'] i.1 i.2) := by
    rintro ⟨i, τ⟩
    rw [depth_n_eq_m]
    fin_cases i
    · simpa using (hon τ).1
    · simpa using (h_eigen τ).1
  have hle' : ∀ τ k μ, ![a, a'] (0 : Fin 2) τ k μ ≤ ![a, a'] (1 : Fin 2) τ k μ := by
    intro τ k μ
    simpa using hle τ k μ
  refine ⟨sigma_modify_embedding_invariance.modify_embedding_sigma (w.sieve_map_definition P (sieve_parameter_context.depth sc m).n s) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨h_k_exists_2.1, fun α τ => (h_k_exists_2.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := sigma_modify_embedding_invariance.product_invariant_under_sigma_modify w hSp hA hle' h_k_exists_2 (w.sieve_map_definition P (sieve_parameter_context.depth sc m).n s)
  simp only [hcone, dist_self, le_refl]

theorem multi_index_reconstruction_distance {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → bounded_measurable_function L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, chain_and_tails_property w sc c B m (a i)) (ha' : ∀ i, chain_and_tails_property w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, is_admissible_packing w sc m (q i)) (hq' : ∀ i, is_admissible_packing w sc m (q' i))
    (hq'' : ∀ i, is_admissible_packing w sc m (q'' i)) {X : ∀ i, product_finite_type → vec_mod_q w.D (q i)} {Y : ∀ i, product_finite_type → vec_mod_q w.D (q' i)}
    {X' : ∀ i, product_finite_type → vec_mod_q w.D (q'' i)} (hXY : uniform_random_variable (shifted_pair (fun o i => X i o) (fun o i => Y i o)))
    (h_proper_analytic_30 : uniform_random_variable (shifted_pair (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, probability_x (fun o => w.twisted_module_map 1 (X' i) o ≠ w.twisted_module_map 1 (X i) o + s i * w.twisted_module_map 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q'' i) (X' i)) ⊞₂ span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a' i) (q' i) (Y i))
      ((span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q i) (X i)) ⊞₂ span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  exact sigma_twist_sum_elim.multi_index_reconstruction_distance R hν hc ha ha' hle hq hq' hq'' hXY h_proper_analytic_30 s hs h

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
