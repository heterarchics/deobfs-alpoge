import Proofs.shimura_lattice_theta_series
import Proofs.abelian_variety_torsion
import Proofs.computable_function_closure

namespace matrix_quadratic_forms_2

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure discriminant_bound_number_field

variable {K M : field_structure_def} [NumberField K] [NumberField M] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ}

private theorem exists_matrix_and_maps_decomposition {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {n : Type}
    [Fintype n] [DecidableEq n] (h : abelian_module_periodicity_structure A X π) (q : n ≃ with_gamma_self_bound (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → pair_of_rational_vectors n →ₗ[ℚ] _) (l : ℕ) (ψ : pair_of_rational_vectors (Fin g) →ₗ[ℚ] _), good_data_structure_galois_lattice_torsion X π W φ l ∧
      (∀ γ, lie_algebra_slice_axioms_bundle A ε γ → morphism_data_spectral_diophantine_framework ε π φ γ) ∧ (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := lattice_subgroup_decomposition h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, symmetric_positive_definite_imaginary W ∧ matrix_equivalence_via_linear_map W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := linear_iso_extends_to_continuous z.sp
    obtain ⟨-, s, w₂⟩ := symplectic_map_matrix_factorization (block_diagonal_preserves_property_sigma_decomposition_and_lattice fun _ : Fin 8 => X.ex_mem_degree_sum.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (replace_form a) :)⟩
  have rr : ∀ a, linear_map_precompose_q q.symm (linear_map_precompose_q q a) = a := reindex_lattice_inverse_left q.symm
  let φ (i : Fin 8) := (proj_comp_distrib i ∘ₗ T.toLinearMap) ∘ₗ linear_map_precompose_q q.symm
  have pi : ∀ i a, φ i (linear_map_precompose_q q (T.symm a)) = proj_comp_distrib i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ := fun a o => by
    simpa only [reindex_lattice_inverse_left] using reindex_maps_lattice_into q (z.low (linear_map_precompose_q q.symm a) o)
  have up : ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (reindex_maps_lattice_into q.symm k) i
  have l1 : matrix_equivalence_via_linear_map (W.submatrix q q) W (linear_map_precompose_q q.symm) := by
    simpa using matrix_submatrix_equiv q.symm (W.submatrix q q)
  have iso : structure_sigma_decomposition_and_lattice (W.submatrix q q) X.Ω φ l := ⟨fun i => composition_preserves_relation_lattice_reindexing_linear_maps l1 (composition_preserves_relation_lattice_reindexing_linear_maps lin (block_diag_inj_is_linear_map_i i)),
    fun a b => ((bilinear_form_sigma_decomp _ _).symm.trans (z.sp _ _)).trans (inner_preserved_under_reindex q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, linear_map_precompose_q q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, property_preserved_under_submatrix q w, iso, fun x => ⟨_, fun i => pi i (lift_concat x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨linear_map_precompose_q q ∘ₗ T.symm.toLinearMap ∘ₗ block_diagonal_linear_map_sigma_decomposition_and_lattice (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ linear_map_precompose_q q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, block_diag_inj_apply_linear_map]
      rfl
    · have := reindex_maps_lattice_into q (k N U d u (linear_map_precompose_q q.symm a) (by rw [← map_nsmul]; exact reindex_maps_lattice_into q.symm o))
      rwa [map_sub, reindex_lattice_inverse_left] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, block_diag_inj_eq_pi_single, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using reindex_maps_lattice_into q.symm o

private theorem exists_measure_from_step (Y : Ab K e ε (Fin g)) : ∃ X : shimura_data_matrix_quadratic_forms g 1 (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)),
    X.lattice = growth_condition_transcendence_degree_bounds_6 _ ∧ ∀ a : pair_of_rational_vectors (Fin g), (∀ γ, Y.Φ γ a = a) → (a : pair_of_rational_vectors (Fin g) ⧸ X.lattice) ∈ X.greedy_fix := by
  choose s hs using fun σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) => ring_aut_extends_to_group_action e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) →* stabilizer_of_intermediate_field K := .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, group_action_lifting.commutes_with_family ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a', N • a ∈ growth_condition_transcendence_degree_bounds_6 _ →
      row_op_closed_property (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ growth_condition_transcendence_degree_bounds_6 _ ∧ ∃ l ∈ growth_condition_transcendence_degree_bounds_6 _, a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.to_algebra_object.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : pair_of_rational_vectors (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _, QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (nonvanishing_bilinear_form Y.ex_mem_degree_sum 0).elim fun _ => left_ne_zero_of_mul
  let F (a : V (Fin g)) := Y.c⁻¹ * relation_data_fast_growing_bounds_algebraic Y.Ω ((2 : ℝ) • a)
  have value (a) : F (replace_form a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.ex_mem_degree_sum.coefficient_true_branch, map_smul_sigma_decomposition_and_lattice]
    rfl
  have form : is_periodic_function_matrix_quadratic_forms Y.Ω (growth_condition_transcendence_degree_bounds_6 _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.ex_mem_degree_sum.sg.c_prime_is_valid
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, real_to_complex_smul, omega_form_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 hl
    have := congrFun (periodic_scaled Y.ex_mem_degree_sum.sg m) ((2 : ℝ) • a)
    simp only [F, sqrt_eight_lambda_eta, hm, smul_add, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, growth_condition_transcendence_degree_bounds_6 _, Y.Φ.comp res, Y.ex_mem_degree_sum.sg, one_ne_zero, le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨n, n₀, hn⟩ := integral_lattice_valuation.norm_le_one_clears_denominator b
    replace hm := divisor_preserves_torsion_sigma_decomposition_and_lattice (dvd_mul_right m n) hm
    replace hn := divisor_preserves_torsion_sigma_decomposition_and_lattice (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨twisted_action_on_triple, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := bilinear_form_integer_on_lattice_sigma_decomposition_and_lattice hl ub
    obtain ⟨y, hy⟩ := bilinear_form_integer_on_lattice_sigma_decomposition_and_lattice twisted_action_on_triple hl'
    obtain ⟨z, hz⟩ := bilinear_form_integer_on_lattice_sigma_decomposition_and_lattice hl hl'
    rw [← Y.ex_mem_degree_sum.ex, hs, (act.2 a (divisor_preserves_torsion_sigma_decomposition_and_lattice (dvd_mul_right _ _) hm)).2 b (divisor_preserves_torsion_sigma_decomposition_and_lattice (dvd_mul_right _ _) hn), Y.ex_mem_degree_sum.ex]
    generalize m * n = N at hx hy
    refine (approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [cross_term_matrix, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := nonvanishing_bilinear_form Y.ex_mem_degree_sum 0
    obtain ⟨a, ha⟩ := divisibility_existence two_ne_zero (project_to_tail b)
    exact hb (by rw [ha]; simp [bilinear_exponential_form, (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨twisted_action_on_triple, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := bilinear_form_integer_on_lattice_sigma_decomposition_and_lattice hl twisted_action_on_triple
  rw [value, hs, (act.2 _ (divisor_preserves_torsion_sigma_decomposition_and_lattice (dvd_mul_right _ _) (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (replace_form (U a)), sqrt_eight_lambda_eta, additive_sigma_decomposition_and_lattice, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) (4 * x), approximation_hypotheses_valuation_definitions.ex_zero,
    one_mul]
  replace hx := (sym_eq_inner_product _ _).trans (congrArg _ hx)
  rw [map_smul_sigma_decomposition_and_lattice, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry] at hx
  rw [map_smul_sigma_decomposition_and_lattice, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem index_nonzero_and_bounded :
    (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)).index ≠ 0 ∧ (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem bounded_fixed_points_existence_matrix_quadratic_forms_2 : bounded_fixed_points_existence_matrix_quadratic_forms_3 := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨_, _, X, π, k⟩ := number_field_bracketing_existence (g := galois_stabilizer_spec.dim A) (embed_real_vector A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := exists_matrix_and_maps_decomposition (n := Fin (8 * galois_stabilizer_spec.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, -⟩ := root_of_unity_extension (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have z_sub_x_ne_zero : (8 : ℕ) ≠ 0 := by norm_num
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight (embed_real_vector A) z_sub_x_ne_zero
  obtain ⟨L, _, le₂, neg_log_V2_weight, fix⟩ := torsion_extension_criterion
    ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup (embed_real_vector A))).comp (galois_stabilizer_arithmetic.project_x le₁)) fin
    ((vanishing_ideal_cone_geometry.summand_weight _ (embed_real_vector A) _ z_sub_x_ne_zero).2.le.trans (Nat.pow_le_pow_right z_sub_x_ne_zero.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin).imp fun S k γ => k (galois_stabilizer_arithmetic.project_x le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.make_instance (le₁.trans le₂) fun γ => lift _ ⟨(fix (galois_stabilizer_arithmetic.project_x le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, lattice_span, morphism_evaluation_at_points⟩ := exists_measure_from_step Y
  choose! a ha using k.mvpoly_eq_sum_monomials_from_support
  refine ⟨_, Z, index_nonzero_and_bounded.1, index_nonzero_and_bounded.2.trans (neg_log_V2_weight.trans (Nat.mul_le_mul_left _ (neg_log_V1_weight.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => morphism_evaluation_at_points _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, lattice_span, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end matrix_quadratic_forms_2
