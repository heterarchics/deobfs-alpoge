import Proofs.galois_field_discriminant
import Proofs.periodic_lattice_invariance
import Proofs.idempotent_matrix_factorization

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g : ℕ}

theorem existence_of_matrix_and_maps_matrix_quadratic_forms {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {n : Type}
    [Fintype n] [DecidableEq n] (h : hensel_lift_transcendence.is_good_period_map A X π) (q : n ≃ hensel_lift_transcendence.eight_copies
      (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → rational_pair_type n →ₗ[ℚ] _) (l : ℕ) (ψ : rational_pair_type (Fin g) →ₗ[ℚ] _),
      hensel_lift_transcendence.abelian_lift_structure X π W φ l ∧
      (∀ γ, hensel_lift_transcendence.gamma_torsion_and_fixed_point A ε γ → hensel_lift_transcendence.galois_compatibility_condition_abelian_variety_period_torsor ε π φ γ) ∧
        (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ integer_lattice_subgroup _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := hensel_lift_transcendence.subgroup_lifting_existence h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, valid_kahler_potential W ∧ is_linear_period_map W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := q_isom_extends_to_real_isometry z.sp
    obtain ⟨-, s, w₂⟩ :=
      period_matrix_factorization (block_diagonal_orthogonal fun _ : Fin 8 =>
      X.half_dim_intersection.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (cast_rat_to_real_pair a) :)⟩
  have rr : ∀ a, restrict_linear_map q.symm (restrict_linear_map q a) = a := restrict_linear_map_section q.symm
  let φ (i : Fin 8) := (sigma_component_linear_map_gaussian_sum_identities i ∘ₗ T.toLinearMap) ∘ₗ restrict_linear_map q.symm
  have pi : ∀ i a, φ i (restrict_linear_map q (T.symm a)) = sigma_component_linear_map_gaussian_sum_identities i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ integer_lattice_subgroup _ := fun a o => by
    simpa only [restrict_linear_map_section] using restrict_preserves_lattice q
      (z.low (restrict_linear_map q.symm a) o)
  have up : ∀ a ∈ integer_lattice_subgroup _, ∀ i, π (l • φ i a) = 0 :=
    fun a k i => z.up _ (restrict_preserves_lattice q.symm k) i
  have l1 : is_linear_period_map (W.submatrix q q) W (restrict_linear_map q.symm) := by
    simpa using hensel_lift_transcendence.submatrix_equiv_preserves_property_abelian_variety_period_torsor q.symm (W.submatrix q q)
  have iso : is_compatible_lattice_family (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => omega_intertwining_composition l1 (omega_intertwining_composition lin (block_diagonal_intertwines_projection i)),
    fun a b => ((inner_product_sigma_decomp _ _).symm.trans (z.sp _ _)).trans
      (restrict_preserves_bilinear_form q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, restrict_linear_map q ∘ₗ T.symm.toLinearMap ∘ₗ sigma_component_inclusion
    (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, submatrix_preserves_property_gaussian_sum_identities_2 q w, iso, fun x => ⟨_, fun i => pi i (sigma_component_pair_construction x)⟩, low, up⟩,
      fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.divisibility_implies_lattice_membership_via_kernel h f
    refine ⟨c, c0, fun N U d u =>
      ⟨restrict_linear_map q ∘ₗ T.symm.toLinearMap ∘ₗ block_linear_map_gaussian_sum_identities (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ restrict_linear_map q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, linear_map_commutes_with_projection_gaussian_sum_identities]
      rfl
    · have := restrict_preserves_lattice q (k N U d u (restrict_linear_map q.symm a) (by
        rw [← map_nsmul]; exact restrict_preserves_lattice q.symm o))
      rwa [map_sub, restrict_linear_map_section] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, sigma_projection_on_inclusion, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using restrict_preserves_lattice q.symm o

theorem lattice_existence_matrix_quadratic_forms (Y : shimura_data_gaussian_sum_identities K e ε (Fin g)) :
    ∃ X : abelian_scheme_data g 1 (fixing_subgroup_galois_scheme_definitions (e '' K)),
    X.lattice = integer_lattice_subgroup _ ∧ ∀ a : rational_pair_type (Fin g), (∀ γ, Y.Φ γ a = a) →
      (a : rational_pair_type (Fin g) ⧸ X.lattice) ∈ X.greedy_fix := by
  choose s hs using fun σ : fixing_subgroup_galois_scheme_definitions (e '' K) =>
    automorphism_descends_to_subfield e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : fixing_subgroup_galois_scheme_definitions (e '' K) →* field_fixing_subgroup K :=
    .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, weil_galois_action ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a',
    N • a ∈ integer_lattice_subgroup _ →
      row_op_closed_property (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ integer_lattice_subgroup _ ∧ ∃ l ∈ integer_lattice_subgroup _,
        a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.valuation_to_absolute_value_valuation_norm_height_bounds.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : rational_pair_type (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _,
      QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by
        rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (gauss_sum_nonvanishing_gaussian_sum_identities Y.half_dim_intersection 0).elim fun _ => left_ne_zero_of_mul
  let F (a : phase_space_pair (Fin g)) := Y.c⁻¹ * gauss_sum_shifted Y.Ω ((2 : ℝ) • a)
  have value (a) : F (cast_rat_to_real_pair a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.half_dim_intersection.coefficient_true_branch, map_smul_linear]
    rfl
  have form : is_modular_form_condition Y.Ω (integer_lattice_subgroup _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.half_dim_intersection.sg.theta_analytic_one
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, complex_map_smul, bilinear_form_smul_gaussian_sum_identities, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := lattice_membership_via_embedding.1 hl
    have := congrFun (integral_invariance_under_double_lattice Y.half_dim_intersection.sg m) ((2 : ℝ) • a)
    simp only [F, gauss_kernel_twist, hm, smul_add, bilinear_smul_left,
      bilinear_smul_right] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, integer_lattice_subgroup _, Y.Φ.comp res, Y.half_dim_intersection.sg, one_ne_zero, le_rfl, fun l hl =>
    nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := lattice_scaling_exists a
    obtain ⟨n, n₀, hn⟩ := lattice_scaling_exists b
    replace hm := divisor_preserves_torsion_gaussian_sum_identities (dvd_mul_right m n) hm
    replace hn := divisor_preserves_torsion_gaussian_sum_identities (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨twisted_action_on_triple, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := pairing_integer_on_lattice hl ub
    obtain ⟨y, hy⟩ := pairing_integer_on_lattice twisted_action_on_triple hl'
    obtain ⟨z, hz⟩ := pairing_integer_on_lattice hl hl'
    rw [← Y.half_dim_intersection.ex, hs, (act.2 a (divisor_preserves_torsion_gaussian_sum_identities (dvd_mul_right _ _) hm)).2 b
      (divisor_preserves_torsion_gaussian_sum_identities (dvd_mul_right _ _) hn), Y.half_dim_intersection.ex]
    generalize m * n = N at hx hy
    refine (periodic_mod_two (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [rational_symplectic_form, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := gauss_sum_nonvanishing_gaussian_sum_identities Y.half_dim_intersection 0
    obtain ⟨a, ha⟩ := exists_scalar_multiple_decomposition two_ne_zero (scale_lattice_point_rat b)
    exact hb (by rw [ha]; simp [eval_theta_product,
      (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := lattice_scaling_exists a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨twisted_action_on_triple, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := pairing_integer_on_lattice hl twisted_action_on_triple
  rw [value, hs,
    (act.2 _ (divisor_preserves_torsion_gaussian_sum_identities (dvd_mul_right _ _)
    (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (cast_rat_to_real_pair (U a)), gauss_kernel_twist,
      embedding_additive_gaussian_sum_identities, periodic_mod_two (t := 0) (4 * x), complex_exp_zero,
    one_mul]
  replace hx := (embedding_preserves_pairing _ _).trans (congrArg _ hx)
  rw [map_smul_linear, bilinear_smul_right] at hx
  rw [map_smul_linear, bilinear_smul_left]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem index_bounds :
    (fixing_subgroup_galois_scheme_definitions (e '' K)).index ≠ 0 ∧ (fixing_subgroup_galois_scheme_definitions (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ fixing_subgroup_galois_scheme_definitions (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K alg_closure_Q)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem bounded_torsion_existence_matrix_quadratic_forms_3 : bounded_torsion_existence_matrix_quadratic_forms_2 := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : alg_closure_Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨_, _, X, π, k⟩ :=
    hensel_lift_transcendence.existence_of_shimura_datum (g := topological_krull_dim A) (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := existence_of_matrix_and_maps_matrix_quadratic_forms (n := Fin (8 * topological_krull_dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, -⟩ :=
    discriminant_bound_number_field.root_of_unity_field_extension (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, complex_exponential_factor, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have z_sub_x_ne_zero : (8 : ℕ) ≠ 0 := by norm_num
  have fin := torsion_kernel_finite torsion_surjective_and_cardinality
    (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) z_sub_x_ne_zero
  obtain ⟨L, _, le₂, neg_log_V2_weight, fix⟩ := discriminant_bound_number_field.galois_fixed_field_existence_discriminant_bound_number_field
    ((DistribMulAction.toAddMonoidEnd (field_fixing_subgroup K) (height_one_spectrum_adic (hensel_lift_transcendence.extract_abelian_variety_from_morphism A))).comp
      (restrict_embedding_to_smaller_subalgebra le₁)) fin
    ((torsion_surjective_and_cardinality _ (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) _ z_sub_x_ne_zero).2.le.trans
      (Nat.pow_le_pow_right z_sub_x_ne_zero.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((finite_set_stabilizer fin).imp fun S k γ => k (restrict_embedding_to_smaller_subalgebra le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.make_instance (le₁.trans le₂) fun γ => lift _ ⟨(fix (restrict_embedding_to_smaller_subalgebra le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, energy_vector, morphism_evaluation_at_points⟩ := lattice_existence_matrix_quadratic_forms Y
  choose! a ha using k.surjective_cover
  refine ⟨_, Z, index_bounds.1, index_bounds.2.trans (neg_log_V2_weight.trans (Nat.mul_le_mul_left _ (neg_log_V1_weight.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => morphism_evaluation_at_points _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, energy_vector, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem abelian_scheme_data.preimage_indices (X : abelian_scheme_data g k Γ) {W : Matrix (Fin h) (Fin h) ℂ}
    (hW : valid_kahler_potential W) {ι : Type} [Fintype ι]
    {φ : ι → rational_pair_type (Fin h) →ₗ[ℚ] rational_pair_type (Fin g)} (linear : ∀ i,
      ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      shifted_momentum X.Ω (cast_rat_to_real_pair (φ i a)) = N *ᵥ shifted_momentum W (cast_rat_to_real_pair a))
        (isometry : ∀ a b, ∑ i, rational_symplectic_form (φ i a) (φ i b) = rational_symplectic_form a b)
    {L : AddSubgroup (rational_pair_type (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i,
      l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (rational_pair_type (Fin h) ⧸ L)} (h_inj_cond : ∀ a a' : rational_pair_type (Fin h), u a = a' →
      ∀ i,
      X.action σ (l • φ i a : rational_pair_type (Fin g)) = (l • φ i a' : rational_pair_type (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', row_op_closed_property u n a a' → row_op_closed_property u n b b' →
      σ.1 (complex_exponential_factor (rational_symplectic_form a b : ℚ)) = complex_exponential_factor (rational_symplectic_form a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', is_modular_form_condition W L (r ^ 2) F ∧ is_modular_form_condition W L (r ^ 2) F' ∧
        equivariant_function_pair_matrix_quadratic_forms σ.1 u F F' := by
  have power (f : ι → ℂ) : complex_exponential_factor (∑ i, f i) = ∏ i, complex_exponential_factor (f i) := by
    rw [complex_exponential_factor, Finset.mul_sum, Complex.exp_sum]
    rfl
  have sieve_swap_invariance (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : row_op_closed_property u ((∏ i, n i) * l) a a')
    (i) :
      row_op_closed_property (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine row_op_closed_property.congruence_divisibility_trans z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i
      ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul,
        _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [row_op_closed_property, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, h_inj_cond _ _ m,
      QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀,
      fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using sieve_swap_invariance n n₀ 1 ha i) (by
      simpa using sieve_swap_invariance n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (analytic_vanishing_implies_zero X.symmetric_implies hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice :=
    (lattice_scaling_exists t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.exists_equiv_data σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := row_op_closed_property.congruence_divisibility_trans (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [row_op_closed_property, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => linear_map_extends_to_continuous ((m * l) • φ i)
  choose A hA using linear
  have s (x y) :
    ∑ i, (r ^ 2 : ℕ) * symplectic_form_gaussian_sum_identities (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * symplectic_form_gaussian_sum_identities x
    y :=
    embedding_dense_range_gaussian_sum_identities.induction_on₂ (p := fun x y => ∑ i,
      (r ^ 2 : ℕ) * symplectic_form_gaussian_sum_identities (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * symplectic_form_gaussian_sum_identities x y)
      (isClosed_eq (by unfold symplectic_form_gaussian_sum_identities; fun_prop) (by
        unfold symplectic_form_gaussian_sum_identities; fun_prop)) (fun a b => by
        simp only [hT, embedding_preserves_pairing]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [bilinear_form_eq_underlying_gaussian_sum_identities, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : is_modular_form_condition X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      is_modular_form_condition W L ((r * (m * l)) ^ 2) fun a => ∏ i,
        gauss_kernel_twist (r ^ 2 : ℕ) (cast_rat_to_real_pair x) G (T i a) := by
    have small := is_modular_form_condition.torsion_theta_value (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.symmetric_implies
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := bilinear_form_on_integer_set_is_integer (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, bilinear_form_eq_underlying_gaussian_sum_identities,
          nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨oscillatory_integrand_class.finprod_2 hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.symmetric_implies) (fun _ =>
      small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => embedding_dense_range_gaussian_sum_identities.induction_on (p := fun x =>
        shifted_momentum X.Ω (T i x) =
        ((m * l) • A i) *ᵥ shifted_momentum W x) x (isClosed_eq (by
          unfold shifted_momentum embed_real_to_complex_gaussian_sum_identities; fun_prop) (by
            unfold shifted_momentum embed_real_to_complex_gaussian_sum_identities; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' cast_rat_to_real_pair embedding_additive_gaussian_sum_identities) _ _)
    rw [gauss_kernel_twist, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0,
    Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (complex_exp_never_zero _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm',
      fun a => ?_⟩
  choose n n₀ hn using fun i => equivariant_theta_shift_simplified hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha =>
    ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (sieve_swap_invariance n n₀ _ ha i)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g : ℕ}

private def fin_curry_equiv (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] rational_pair_type (Fin g) :=
  LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem matrix_vec_mul_equiv (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    shifted_momentum Ω (cast_rat_to_real_pair (fin_curry_equiv g x)) = extend_matrix_with_unit_column Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem pairing_map_identity (x y) :
    rational_symplectic_form (fin_curry_equiv g x) (fin_curry_equiv g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [fin_curry_equiv, rational_symplectic_form, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem integral_membership_iff_integer_combination {x} : fin_curry_equiv g x ∈ integer_lattice_subgroup _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [integer_lattice_subgroup, fin_curry_equiv, AddSubgroup.mem_prod, AddSubgroup.mem_pi,
    AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem idempotent_factorization_existence {Ω N : Matrix (Fin g) (Fin g) ℂ} (sym_implies : valid_kahler_potential Ω)
    {p : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g)}
    (linear : ∀ a, shifted_momentum Ω (cast_rat_to_real_pair (p a)) = N *ᵥ shifted_momentum Ω (cast_rat_to_real_pair a))
      (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ integer_lattice_subgroup _, d • p l ∈ integer_lattice_subgroup _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ)
      (φ : rational_pair_type (Fin h) →ₗ[ℚ] rational_pair_type (Fin g))
      (ψ : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin h)), valid_kahler_potential W ∧
        (∀ a, shifted_momentum Ω (cast_rat_to_real_pair (φ a)) = M *ᵥ shifted_momentum W (cast_rat_to_real_pair a)) ∧
      (∀ a b, rational_symplectic_form (φ a) (φ b) = rational_symplectic_form a b) ∧ (∀ a, φ (ψ a) = p a) ∧
        (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ integer_lattice_subgroup _ → a ∈ integer_lattice_subgroup _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, fin_curry_equiv g (E *ᵥ x) = p (fin_curry_equiv g x) :=
    ⟨LinearMap.toMatrix' ((fin_curry_equiv g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (integral_membership_iff_integer_combination (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (integral_membership_iff_integer_combination.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have embed_lower_right : E * E = E := ext_iff_mulVec.2 fun x => (fin_curry_equiv g).injective (by
    rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ :=
    polarization_with_integral_lattice (Rat.castHom ℂ)
    (N := N) (e := e) sym_implies (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective
      (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he,
        Matrix.smul_mul,
        Matrix.mul_smul, embed_lower_right, Nat.cast_smul_eq_nsmul])) (by
      have : extend_matrix_with_unit_column Ω * E.map ((↑) : ℚ → ℂ) = N * extend_matrix_with_unit_column Ω := by
        ext a b
        have := linear (fin_curry_equiv g (Pi.single b 1))
        rw [← hE, matrix_vec_mul_equiv, matrix_vec_mul_equiv, cast, mulVec_mulVec, mulVec_mulVec,
          show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by
            ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E :=
    smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, fin_curry_equiv g ∘ₗ Φ.mulVecLin ∘ₗ (fin_curry_equiv h).symm,
    fin_curry_equiv h ∘ₗ Ψ.mulVecLin ∘ₗ (fin_curry_equiv g).symm, hW, (fin_curry_equiv h).surjective.forall.2 fun x => ?_,
    (fin_curry_equiv h).surjective.forall₂.2 fun x y => ?_, (fin_curry_equiv g).surjective.forall.2 fun x => by
      simp [range, hE],
    fun a => by simp [inv], (fin_curry_equiv h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((fin_curry_equiv h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, matrix_vec_mul_equiv,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, pairing_map_identity]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (integral_membership_iff_integer_combination (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact integral_membership_iff_integer_combination.2 (int x n hn)

theorem exists_nonsingular_restriction {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B]
    (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (upper_range_set_is_closed : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using upper_range_set_is_closed
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem dimension_reduction_property_holds : dimension_reduction_property := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ integer_lattice_subgroup (Fin g)) : (c * k) • p l ∈ integer_lattice_subgroup _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    idempotent_factorization_existence X.symmetric_implies hN hp.idempotent hp.proper
      (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : rational_pair_type (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι :=
    (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := exists_nonsingular_restriction X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.upper_range_set_is_closed σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.preimage_indices hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by
    simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha =>
    int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩,
      (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (pairing_integer_implies_lattice fun m hm =>
      (lattice_pairing_is_integer (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, bilinear_form_nsmul_left, hp.adjoint, keep, pairing_smul_right_matrix_quadratic_forms_3]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end matrix_quadratic_forms

end
