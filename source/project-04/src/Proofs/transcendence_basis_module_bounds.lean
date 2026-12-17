import Proofs.derivations_tau_algebraicity
import Proofs.transcendence_basis_transfer_3
import Proofs.alg_independence_galois

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.transcendence_basis_module_bounds
open IntermediateField Submodule Set Filter Module MvPowerSeries

theorem existence_of_bounding_natural {A I c M q B κ : ℕ} (h : A ^ (q + 1) ≤ c * I) (hB : B + 1 ≤ M * A) (hκ : c * M ^ q ≤ κ) (l : κ < A) (p : 0 < κ) : ∃ N, N * (B + 1) ^ q < I ∧ A ≤ 2 * κ * N := by
  obtain ⟨N, a, b, d⟩ : ∃ N, N * κ ≤ A - 1 ∧ A - 1 < κ * (N + 1) ∧ 0 < N := ⟨(A - 1) / κ, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ p, Nat.div_pos (by omega) p⟩
  refine ⟨N, lt_of_not_ge fun e => h.not_gt ?_, ?_⟩
  · calc c * I ≤ c * (N * (M * A) ^ q) := Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB q)))
      _ = N * (c * M ^ q) * A ^ q := by ring
      _ ≤ N * κ * A ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hκ)
      _ < A * A ^ q := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = A ^ (q + 1) := (pow_succ' A q).symm
  · have : κ * (N + 1) ≤ 2 * κ * N := by nlinarith
    omega

variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k K] {U U' : Submodule k K}
theorem transcendence_basis_exists_transcendence_basis_module_bounds (f : field_extension_finitely_generated k K) : ∃ (q : ℕ) (t : Fin q → K), IsTranscendenceBasis k t ∧ Algebra.trdeg k K = q := by
  obtain ⟨σ, _, z, hz⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer f
  have h := (isTranscendenceBasis_equiv (Finite.equivFin σ).symm).2 hz
  exact ⟨_, _, h, h.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin _)⟩
theorem valuation_product_mul (n : U ≠ ⊥) (g : quotients_generate_top k (U' : Set K)) : quotients_generate_top k ((U * U' :) : Set K) := by
  obtain ⟨u, m, u0⟩ := U.exists_mem_ne_zero_of_ne_bot n
  exact top_unique (g.ge.trans (adjoin.mono _ _ _ fun _ ⟨a, upper_half_digit, b, reduction_maps_element_into_image, e⟩ => ⟨_, Submodule.mul_mem_mul m upper_half_digit, _, Submodule.mul_mem_mul m reduction_maps_element_into_image, e.trans (mul_div_mul_left a b u0).symm⟩))
theorem valuation_power_mul_transcendence_basis_module_bounds (n : U ≠ ⊥) (g : quotients_generate_top k (U : Set K)) {j : ℕ} (h : 0 < j) : quotients_generate_top k ((U ^ j :) : Set K) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
  rw [_root_.pow_succ]
  exact valuation_product_mul (pow_ne_zero j n) g
variable [Algebra k F] [Algebra F K] {τ : F →ₐ[k] MvPowerSeries σ F}
omit [Algebra k K] in
theorem coeff_map_membership {ι : Type} [Fintype ι] {S : Set K} {u : ι → K} (h : ∀ i, u i ∈ S) (c : ι → F) : linear_combination_tau τ u c ∈ poly_degree_bound_structure τ S :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
omit [Algebra k K] in
theorem single_element_in_module {S : Set K} {u : K} (h : u ∈ S) : C u ∈ poly_degree_bound_structure τ S := by
  simpa [linear_combination_tau] using coeff_map_membership (τ := τ) (u := fun _ : Unit => u) (fun _ => h) fun _ => 1
theorem power_series_product_module {s s' : MvPowerSeries σ K} (h : s ∈ poly_degree_bound_structure τ (U : Set K)) (h' : s' ∈ poly_degree_bound_structure τ (U' : Set K)) : s * s' ∈ poly_degree_bound_structure τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, m, rfl⟩ := h
  obtain ⟨n', u', c', m', rfl⟩ := h'
  have : linear_combination_tau τ u c * linear_combination_tau τ u' c' = linear_combination_tau τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [linear_combination_tau, Finset.sum_mul_sum, Fintype.sum_prod_type, _root_.map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rw [this]
  exact coeff_map_membership (fun p : Fin n × Fin n' => Submodule.mul_mem_mul (m (mem_range_self p.1)) (m' (mem_range_self p.2))) _
theorem power_series_power_module {s : MvPowerSeries σ K} (h : s ∈ poly_degree_bound_structure τ (U : Set K)) (i : ℕ) : s ^ i ∈ poly_degree_bound_structure τ ((U ^ i :) : Set K) := by
  induction i with
  | zero =>
    rw [_root_.pow_zero, _root_.pow_zero, ← _root_.map_one C]
    exact single_element_in_module (Submodule.one_le.1 le_rfl)
  | succ i ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    exact power_series_product_module ih h
theorem degree_bound_for_set_power [LinearOrder σ] {T j : ℕ} (h : main_existence_theorem τ U T) (ring_int_embedding : 0 < j) : ∀ γ ∈ minimal_support_exponents τ ((U ^ j :) : Set K), γ.degree ≤ T * j := fun γ ⟨s, m, n, l⟩ => by
  have c := h j ring_int_embedding s m fun z => n (by rw [z, _root_.map_zero])
  by_contra! g
  exact (ENat.natCast_lt_natCast.2 g).not_ge ((MvPowerSeries.le_order fun d hd => by_contra fun e => hd.not_ge (Nat.cast_le.2 (Finsupp.DegLex.monotone_degree (l d e)))).trans c)
variable [IsScalarTower k F K]
theorem finrank_set_power_eq_span_power (j : ℕ) : rank_in_subset F ((U ^ j :) : Set K) = finrank F (span F (U : Set K) ^ j :) := by
  rw [rank_in_subset, Submodule.pow_eq_span_pow_set, span_span_of_tower, Submodule.span_pow]

def bounding_sequence (n : ℕ) : ℕ := n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n
theorem low (main_result_instance_submodule_growth_bound : submodule_growth_bound_derivation_approximation_framework) (instance_filtered_submodule_leading_term_transcendence : spectral_character_approximation) (power_series_ideal_generation_graded_ideal_power_series_valuation_closure : power_series_ideal_generation_derivation_approximation_framework) (cn : cardinality_inequality_powers) [CharZero k] (f : field_extension_finitely_generated k K) (property_transfer_to_module : algebraic_elements_in_bottom k K) {n₀ n q a : ℕ} {t : Fin (q + 1) → F} {D : _} {τ : F →ₐ[k] MvPowerSeries (Fin (q + 1)) F}
    (ty : has_derivations_and_tau t D τ) (hn : n ≤ n₀) (hq : q + 1 ≤ n₀) (hd : Algebra.trdeg F K ≤ n₀) (fg : U.FG) (ne : U ≠ ⊥) (g : quotients_generate_top k (U : Set K)) (a0 : 0 < a) (is : algebraicity_from_order_vanishing τ U a) (cp : main_existence_theorem τ U (2 * 2 ^ n * a)) :
    ∃ j > 0, ∃ N, Box k F ((U ^ j :) : Set K) N ∧ a * j ≤ 3 * n₀ * (2 * bounding_sequence n₀) * N := by
  have := char_zero_extension k F
  obtain ⟨j₁, p₁, S, N₁, hS, hX⟩ := power_series_ideal_generation_graded_ideal_power_series_valuation_closure k F K f property_transfer_to_module _ t D τ U ty fg a is
  have nonzero_condition : span F ((U ^ j₁ :) : Set K) ≠ ⊥ := fun z => pow_ne_zero j₁ ne ((Submodule.eq_bot_iff _).2 (span_eq_bot.1 z))
  have h_span_fg : (span F ((U ^ j₁ :) : Set K)).FG := (fg.pow j₁).elim fun T h => ⟨T, by rw [← h, span_span_of_tower]⟩
  obtain ⟨j, h₁, h₂, h₃⟩ := (((main_result_instance_submodule_growth_bound F K _ n₀ h_span_fg hd).2 nonzero_condition).and_eventually ((cn k F K f property_transfer_to_module _ t D τ _ ty (fg.pow j₁) (pow_ne_zero j₁ ne) (valuation_power_mul_transcendence_basis_module_bounds ne g p₁) q.succ_pos (a * j₁) N₁ S hS hX).and
    (eventually_gt_atTop (bounding_sequence n₀)))).exists
  have ring_int_embedding : 0 < j := (Nat.zero_le _).trans_lt h₃
  have build_step_result := degree_bound_for_set_power cp (j := j₁ * (3 * j)) (by positivity)
  rw [pow_mul] at build_step_result
  have h₄ := (h₂ ((Finsupp.finite_of_degree_le _).subset build_step_result)).trans (Nat.mul_le_mul_left _ ((finrank_set_power_eq_span_power _).le.trans h₁))
  have poly_f : 0 < finrank F (span F ((U ^ j₁ :) : Set K) ^ j :) :=
    have := Module.Finite.iff_fg.2 (h_span_fg.pow j)
    Nat.pos_of_ne_zero fun z => pow_ne_zero j nonzero_condition (Submodule.finrank_eq_zero.1 z)
  rw [finrank_set_power_eq_span_power, ← mul_assoc, mul_comm] at h₄
  have h₅ := (Nat.pow_succ_le_ascFactorial (a * j₁ * j) (q + 1)).trans ((Nat.ascFactorial_eq_factorial_mul_choose' _ _).le.trans
    (Nat.mul_le_mul (Nat.factorial_le hq) (Nat.le_of_mul_le_mul_right h₄ poly_f)))
  rw [mul_comm _ (2 * 3 ^ n₀), ← mul_assoc] at h₅
  have e_two_arg_function : 0 < a * j₁ := Nat.mul_pos a0 p₁
  obtain ⟨N, h₆, h₇⟩ := existence_of_bounding_natural (M := 2 * 2 ^ n₀ * 3 + 1) (B := 2 * 2 ^ n * a * (j₁ * (3 * j))) (κ := bounding_sequence n₀) h₅
    (by nlinarith [Nat.mul_le_mul_right (a * j₁ * j) (Nat.pow_le_pow_right two_pos hn), Nat.mul_pos e_two_arg_function ring_int_embedding])
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_succ_le hq))) (h₃.trans_le (Nat.le_mul_of_pos_left _ e_two_arg_function)) (by unfold bounding_sequence; positivity)
  refine ⟨j₁ * (3 * j) * (q + 1), by positivity, N, ?_, ?_⟩
  · rw [pow_mul, pow_mul]
    exact (instance_filtered_submodule_leading_term_transcendence k F K f property_transfer_to_module _ t D τ _ ty ((fg.pow j₁).pow _)).2.2 _ N build_step_result h₆
  · calc a * (j₁ * (3 * j) * (q + 1)) = 3 * (q + 1) * (a * j₁ * j) := by ring
      _ ≤ 3 * n₀ * (2 * bounding_sequence n₀ * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) h₇
      _ = _ := by ring

theorem main_result_wrapper_transcendence_basis_module_bounds : derivation_approximation_framework.main_implication_chain_derivation_approximation_framework_2 := by
  intro lifted_char_poly_eval binomial_matrix_filtration_bounds_and_binomial_weights main_result_instance_submodule_growth_bound instance_filtered_submodule_leading_term_transcendence ord distance_p1X_2L power_series_ideal_generation_graded_ideal_power_series_valuation_closure cn n₀
  refine ⟨2 ^ n₀ * (3 * n₀ * (2 * bounding_sequence n₀)), fun k K _ _ _ _ f property_transfer_to_module n hn specialized_dimension U B b i fU spec_inclusion_to_invertible_subalgebra exponential_growth_bounds_4 block_count_with_ceil index_three i0 hb => ?_⟩
  obtain ⟨n', t, ht, e⟩ := transcendence_basis_exists_transcendence_basis_module_bounds f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans specialized_dimension)
  obtain ⟨D, hD, -⟩ := (lifted_char_poly_eval k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (binomial_matrix_filtration_bounds_and_binomial_weights.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, valuation_scalar_bound⟩ := (ord k K property_transfer_to_module _ t D τ U ty fU).1 b hb
  obtain ⟨β, atom_beta_pair, h_beta_3⟩ := B.exists_mem_ne_zero_of_ne_bot exponential_growth_bounds_4
  have base_u_squared : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have h_product_ne_bot : U ^ i * B ≠ ⊥ := mul_ne_zero base_u_squared exponential_growth_bounds_4
  have perm_invariant_family_pointwise := (fU.pow i).mul spec_inclusion_to_invertible_subalgebra
  obtain ⟨j, ring_int_embedding, a, ha, cp, hs⟩ := (ord k K property_transfer_to_module _ t D τ _ ty perm_invariant_family_pointwise).2.2 (b * i) (Nat.mul_pos index_three i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, power_series_product_module (power_series_power_module ms i) (single_element_in_module atom_beta_pair),
    mul_ne_zero (pow_ne_zero i s0) fun z => h_beta_3 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right valuation_scalar_bound i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos index_three i0) ring_int_embedding).trans_le ha)
  obtain ⟨F, h_finite_place_log, monomial_basis_function, hF⟩ := distance_p1X_2L k K property_transfer_to_module _ t D τ _ ty (perm_invariant_family_pointwise.pow j) a a0 hs
  have main_upper_bound_expression : field_extension_finitely_generated k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.algebraic_independence_finite_generation.fg_subfield_inheritance le_top f))
  obtain ⟨q, t', ht', e'⟩ := transcendence_basis_exists_transcendence_basis_module_bounds main_upper_bound_expression
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_finite_place_log (bot_unique fun x m => property_transfer_to_module x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (lifted_char_poly_eval k F main_upper_bound_expression _ t' ht').1
  obtain ⟨τ', ty'⟩ := (binomial_matrix_filtration_bounds_and_binomial_weights.1 k F main_upper_bound_expression _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans specialized_dimension).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, bounded_function_finset, l⟩ := low main_result_instance_submodule_growth_bound instance_filtered_submodule_leading_term_transcendence power_series_ideal_generation_graded_ideal_power_series_valuation_closure cn f property_transfer_to_module ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (perm_invariant_family_pointwise.pow j) (pow_ne_zero j h_product_ne_bot)
    (valuation_power_mul_transcendence_basis_module_bounds h_product_ne_bot (valuation_product_mul base_u_squared block_count_with_ceil) ring_int_embedding) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_finite_place_log, monomial_basis_function, j * j', Nat.mul_pos ring_int_embedding p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * bounding_sequence n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end derivation_approximation_framework.transcendence_basis_module_bounds
