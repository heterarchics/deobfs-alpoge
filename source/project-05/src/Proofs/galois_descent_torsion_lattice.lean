import Proofs.galois_descent_criterion
import Proofs.witt_vector_valuation_2
import Proofs.homogeneous_component_spec
import Proofs.galois_descent_geometry
import Proofs.theta_galois_quotient
import Proofs.diophantine_isomorphism_transfer
import Proofs.matrix_quadratic_forms_2
import Proofs.matrix_factorization_height

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem padic_galois_descent {p : ℕ} [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p)
    {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} (L : intermediate_field_Q_galois_scheme_definitions)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : intermediate_field_degree_as_set_function L),
      (∀ z, σ (e z) = e (s.1 z)) → padic_power_compatibility ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ :=
    fixed_subfield_power_frobenius 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by
      simp
  rw [one_pow, pow_one] at hy
  have := algebraic_closure_of_rationals_is_countable_galois_automorphisms_alg_closure
  refine ⟨y, hy, theory_with_continuous_lub.main_result_instance_padic_norm_valuation_ideals L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := complex_automorphism_extending_embedding_v2 e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem abelian_scheme_data.action_ratio_invariance (X : abelian_scheme_data g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : rational_pair_type (Fin g)}
      (ha : m • a ∈ integer_lattice_subgroup _)
    (hb : m • b ∈ integer_lattice_subgroup _) :
      σ.1 (gauss_sum_shifted X.Ω (cast_rat_to_real_pair a) / gauss_sum_shifted X.Ω (cast_rat_to_real_pair b)) = gauss_sum_shifted X.Ω
      (cast_rat_to_real_pair a) / gauss_sum_shifted X.Ω (cast_rat_to_real_pair b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : lattice_integrality_condition X.lattice 2 0 := fun _ _ => ⟨0, by simp [rational_symplectic_form]⟩
  obtain ⟨d, d₀, hd⟩ :=
    eisenstein_series_scaling_factor (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : rational_pair_type (Fin g)} (ha : m • a ∈ integer_lattice_subgroup _) :
    σ.1 (gauss_sum_shifted X.Ω (cast_rat_to_real_pair a)) = d * gauss_sum_shifted X.Ω (cast_rat_to_real_pair a) := by
    obtain ⟨c, rfl⟩ := exists_scalar_multiple_decomposition two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := divisor_preserves_lattice_membership_matrix_quadratic_forms (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [embed_option_sigma, gauss_kernel_twist, symplectic_form_gaussian_sum_identities, map_preserves_zero_matrix_quadratic_forms, complex_exp_zero, map_natural_smul,
      -nsmul_eq_mul] using equivariant_eval_at_lattice_point_simplified (a' := c)
      ((analytic_submodule _ _ _).smul_mem d (theta_is_modular_form_even even_two dual)) (hd 0 dual) n₀ mem
        (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          smul_inv_smul_cancel_matrix_quadratic_forms_3 (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem endomorphism_torsion_fixed {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := factor_coprime_power (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem r_ge_two_implies_property (hr : 2 ≤ r) : existence_intertwining_scalar r := fun K _ e g k X p _ ι nd automorphism_separating_valuation cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ :=
    not_forall.1 (mt (analytic_vanishing_implies_zero X.symmetric_implies X.symmetric_implies.theta_analytic_one) fun z =>
    theta_nonvanishing_matrix_quadratic_forms_5 X.symmetric_implies one_ne_zero 0 (funext fun a => by
      simp [embed_option_sigma, gauss_kernel_twist, z]))
  obtain ⟨m, m₀, hm⟩ := exists_nonscalar_multiple_in_lattice_matrix_quadratic_forms_3 a₀
  have key (N : ℕ) (N₀ : N ≠ 0) :
    ∃ (L : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ integer_lattice_subgroup _ →
      ∃ y, e y = gauss_sum_shifted X.Ω (cast_rat_to_real_pair a) / gauss_sum_shifted X.Ω (cast_rat_to_real_pair a₀) ∧ ∃ w : L,
        ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set algebraic_closure_Q_galois_scheme_definitions)) :=
      IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : intermediate_field_Q_galois_scheme_definitions) := ⟨⟩
    refine ⟨_, this, fun a j ha => padic_galois_descent ι _ fun σ s h f =>
      X.action_ratio_invariance (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by
        positivity)
      (fun y hy => endomorphism_torsion_fixed A₀ (fix _ fun z hz => ?_) (automorphism_separating_valuation _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (divisor_preserves_lattice_membership_matrix_quadratic_forms ha (dvd_mul_left _ _)) (divisor_preserves_lattice_membership_matrix_quadratic_forms hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = gauss_sum_shifted X.Ω (cast_rat_to_real_pair a) / gauss_sum_shifted X.Ω
    (cast_rat_to_real_pair a₀) by
    obtain ⟨N, N₀, hN⟩ := exists_nonscalar_multiple_in_lattice_matrix_quadratic_forms_3 a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : gauss_sum_shifted X.Ω (cast_rat_to_real_pair a) = gauss_sum_shifted X.Ω (cast_rat_to_real_pair a₀) * e (θ a) := by
    rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := multivariate_ideal_membership.exists_rational_section e
  have left_mult_conjugation : weil_representation_structure r (fun t => ι (E t)) fun a => ι (θ a) :=
    weil_representation_structure.ultrafilter_limit_map_single e.injective ι c₀ (by
      simpa only [hE, ← value] using theta_function_satisfies_condition X.symmetric_implies r₀)
  obtain ⟨a₁, z₁, top⟩ :=
    left_mult_conjugation.max_norm_attainment hr (padic_norm_of_coprime_nat nd)
    (transcendence_criterion_gaussian_sum_identities X.symmetric_implies hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (p_adic_embedding_valuation_discrete ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha =>
      or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) :
    (gauss_sum_shifted X.Ω (cast_rat_to_real_pair a₁))⁻¹ * gauss_sum_shifted X.Ω (cast_rat_to_real_pair a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(gauss_sum_shifted X.Ω (cast_rat_to_real_pair a₁))⁻¹, ⟨(r : algebraic_closure_Q_galois_scheme_definitions)⁻¹, padic_valuation_subring_mem_iff.2 (by
    simp [padic_norm_of_coprime_nat nd]), by simp⟩,
    fun t => ⟨E t, padic_valuation_subring_mem_iff.2 (unit_norm_of_character left_mult_conjugation t).le, hE t⟩, fun a =>
      ⟨one_ne_zero, fun b => ⟨_, padic_valuation_subring_mem_iff.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := lattice_decomposition_exists r₀ hb
  have := congrArg norm (left_mult_conjugation.almost_everywhere_main_result (a + scale_lattice_point_rat c) _ hc)
  rw [add_add_sub_cancel, norm_mul, unit_norm_of_character left_mult_conjugation, one_mul, eq] at this
  have one : ‖ι (θ (a + scale_lattice_point_rat c) / θ a₁)‖ = 1 := by
    rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + scale_lattice_point_rat c) / θ a₁)⁻¹, padic_valuation_subring_mem_iff.2 ?_, by
    simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem linear_map_extension_with_weights (sym_implies : valid_kahler_potential Ω) (hW : valid_kahler_potential W) {φ : ι →
    rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin h)}
    (linear : ∀ i, is_linear_period_map Ω W (φ i)) (d : ι → ℤ) :
      ∃ T : phase_space_pair (Fin g) →L[ℝ] phase_space_pair (Fin h),
      is_intertwining_map Ω W T.toLinearMap ∧ ∀ a, T (cast_rat_to_real_pair a) = cast_rat_to_real_pair (∑ i,
        d i • φ i a) := by
  obtain ⟨T, hT⟩ := linear_map_extends_to_continuous (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ :=
    And.intro (exists_polarization_data_gaussian_sum_identities sym_implies) (exists_polarization_data_gaussian_sum_identities hW)
  obtain ⟨M, hM⟩ := (s.polarization_data_equiv_iff t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
      (s.polarization_data_equiv_iff t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => embedding_dense_range_gaussian_sum_identities.induction_on (p := fun x =>
    shifted_momentum W (T x) = M *ᵥ shifted_momentum Ω x) x
    (isClosed_eq (by unfold shifted_momentum embed_real_to_complex_gaussian_sum_identities; fun_prop) (by
      unfold shifted_momentum embed_real_to_complex_gaussian_sum_identities; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem abelian_scheme_data.exists_scaled_reindexed_B_prime (X : abelian_scheme_data g k Γ) (hW : valid_kahler_potential W) {φ : ι →
    rational_pair_type (Fin h) →ₗ[ℚ] rational_pair_type (Fin g)}
    (linear : ∀ i, is_linear_period_map W X.Ω (φ i)) (isometry : ∀ a b, ∑ i,
      rational_symplectic_form (φ i a) (φ i b) = rational_symplectic_form a b)
    (surjective_cover : ∀ x : ι → rational_pair_type (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a,
      (∀ i, φ i a ∈ X.lattice) → a ∈ integer_lattice_subgroup _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ integer_lattice_subgroup _, ∀ i, l • φ i a ∈ X.lattice) :
      ∃ Y : abelian_scheme_data h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (surjective_cover x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ :=
    hensel_lift_transcendence.induced_quotient_representation X.action (fun i =>
    (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o =>
      ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans
        ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) :=
    X.preimage_indices hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i =>
    map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem r_ge_two_implies_property2 (hr : 2 ≤ r) : existence_polarization_integrality r := fun K _ e g k X p _ ι nd automorphism_separating_valuation cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ :=
    hensel_lift_transcendence.lattice_decomposition_with_integer_combination X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ hensel_lift_transcendence.eight_copies (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := block_diagonal_orthogonal fun _ : Fin 8 => X.symmetric_implies
  obtain ⟨W, w, lin⟩ : ∃ W, valid_kahler_potential W ∧ is_linear_period_map W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := q_isom_extends_to_real_isometry z.sp
    obtain ⟨-, s, w₂⟩ := period_matrix_factorization block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (cast_rat_to_real_pair a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ :=
    And.intro (exists_polarization_data_gaussian_sum_identities w) (exists_polarization_data_gaussian_sum_identities block)
  have back : is_linear_period_map _ W T.symm.toLinearMap := (s'.polarization_data_equiv_iff s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.polarization_data_equiv_iff s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (sigma_component_linear_map_gaussian_sum_identities i ∘ₗ T.toLinearMap) ∘ₗ restrict_linear_map q.symm
  let ψ (i : Fin 8) :=
    restrict_linear_map q ∘ₗ T.symm.toLinearMap ∘ₗ sigma_component_inclusion (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (restrict_linear_map q (T.symm a)) = sigma_component_linear_map_gaussian_sum_identities i a :=
    congrArg (sigma_component_linear_map_gaussian_sum_identities i) ((congrArg T (restrict_linear_map_section q.symm _)).trans
      (T.apply_symm_apply a))
  have build_triple (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ integer_lattice_subgroup _ := by
    simpa only [restrict_linear_map_section] using restrict_preserves_lattice q
      (z.low (restrict_linear_map q.symm a) o)
  have isometry (a b) : ∑ i, rational_symplectic_form (φ i a) (φ i b) = rational_symplectic_form a b :=
    ((inner_product_sigma_decomp _ _).symm.trans (z.sp _ _)).trans
      (restrict_preserves_bilinear_form q.symm a b)
  have reindex : is_linear_period_map (W.submatrix q q) W (restrict_linear_map q.symm) := by
    simpa using hensel_lift_transcendence.submatrix_equiv_preserves_property_abelian_variety_period_torsor q.symm (W.submatrix q q)
  have down (i) : is_linear_period_map _ _ (φ i) :=
    omega_intertwining_composition reindex (omega_intertwining_composition lin (block_diagonal_intertwines_projection i))
  have up (i) : is_linear_period_map _ _ (ψ i) :=
    omega_intertwining_composition (omega_intertwining_composition (block_diagonal_is_linear_period_map (W := fun _ : Fin 8 =>
    X.Ω) i) back) (hensel_lift_transcendence.submatrix_equiv_preserves_property_abelian_variety_period_torsor q W)
  obtain ⟨Y, hY, fix⟩ :=
    X.exists_scaled_reindexed_B_prime (submatrix_preserves_property_gaussian_sum_identities_2 q w) down isometry (fun x =>
    ⟨_, fun i => pi i (sigma_component_pair_construction x)⟩) low z.ne
    fun a o i => z.up _ (restrict_preserves_lattice q.symm o) i
  obtain ⟨κ, bal⟩ :=
    r_ge_two_implies_property hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (automorphism_separating_valuation σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, rank_bound_height_bound_monomial_system, hN⟩ :=
    linear_map_extension_with_weights X.symmetric_implies (submatrix_preserves_property_gaussian_sum_identities_2 q w) up (Pi.single i₀ 1)
  obtain ⟨Q', h_ext_weight, hQ'⟩ := linear_map_extension_with_weights X.symmetric_implies (submatrix_preserves_property_gaussian_sum_identities_2 q w) up d
  obtain ⟨Q, rho_Q_squared_formula, hQ⟩ := linear_map_extension_with_weights (submatrix_preserves_property_gaussian_sum_identities_2 q w) X.symmetric_implies down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by
    simp [build_triple, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨submatrix_preserves_property_gaussian_sum_identities_2 q w,
    ⟨rank_bound_height_bound_monomial_system, h_ext_weight, rho_Q_squared_formula⟩,
    fun x => embedding_dense_range_gaussian_sum_identities.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by
      fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ lattice_membership_via_embedding.1 (low _ fun i =>
      part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (restrict_preserves_lattice q.symm
      (lattice_pair_mem_lattice m)), projection_roundtrip m ▸ hQ _⟩, one_ne_zero,
    embedding_dense_range_gaussian_sum_identities.induction_on₂ (p := fun x y =>
      symplectic_form_gaussian_sum_identities (N x) (N y) = (1 : ℕ) * symplectic_form_gaussian_sum_identities x y)
      (isClosed_eq (by unfold symplectic_form_gaussian_sum_identities; fun_prop) (by
        unfold symplectic_form_gaussian_sum_identities; fun_prop)) fun a b => ?_,
    fun x y => (embedding_dense_range_gaussian_sum_identities.prodMap embedding_dense_range_gaussian_sum_identities).induction_on
      (p := fun x : _ × _ => symplectic_form_gaussian_sum_identities (Q' x.1) x.2 =
      (1 : ℕ) * symplectic_form_gaussian_sum_identities x.1 (Q x.2)) (x, y) (isClosed_eq (by
        unfold symplectic_form_gaussian_sum_identities; fun_prop) (by unfold symplectic_form_gaussian_sum_identities; fun_prop)) fun a => ?_,
    fun x => embedding_dense_range_gaussian_sum_identities.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by
      fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, build_triple, Pi.single_apply, d₁]
  · simp only [hN, embedding_preserves_pairing, ← isometry, part]
    simp [Pi.single_apply, bilinear_form_eq_underlying_gaussian_sum_identities, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', embedding_preserves_pairing, ← isometry, part]
    simp [bilinear_form_eq_underlying_gaussian_sum_identities, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← map_natural_smul]
    rw [← natCast_zsmul]
    simp

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open NumberField Matrix

variable {g k q n r s : ℕ} {F F' : phase_space_pair (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : abelian_scheme_data g k Γ} {σ : Γ} {a a' : rational_pair_type (Fin g)}

private theorem equivariant_map_on_lattice (hq : Even q) (h' : is_modular_form_condition X.Ω X.lattice q F')
    (c : equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
      (h : row_op_closed_property (X.action σ) n a a') :
    σ.1 (F (cast_rat_to_real_pair a)) = F' (cast_rat_to_real_pair a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.exists_equiv_data σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.subgroup_membership_from_norm (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.lattice_pairing_is_integer hl (h.relation_preserves_lattice_multiples n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.equivariant_eval_at_lattice_point_simplified h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (cast_rat_to_real_pair a'),
    gauss_kernel_twist, map_additive_matrix_quadratic_forms, bilinear_form_compatibility_matrix_quadratic_forms, bilinear_form_nsmul_left,
    ← pairing_smul_right_matrix_quadratic_forms_3, hz, periodic_mod_two (t := 0) (q * z) (by push_cast; ring), complex_exp_zero, one_mul]

private theorem continuous_vanishing_on_dense_lattice (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (cast_rat_to_real_pair a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ =>
    ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by
      rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by
      positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • lattice_pair_to_module (fun i => ⌊r ^ j / k * x.1 i⌋,
    fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [smul_inv_smul_cancel_matrix_quadratic_forms_3 (by positivity)]; exact X.exponent _ (lattice_pair_mem_lattice _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by
    simpa [cast_rat_to_real_pair, lattice_pair_to_module] using key _

end

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ}
    {X : abelian_scheme_data g k (fixing_subgroup_galois_scheme_definitions (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p}

private theorem eigenform_decomposition_span (s₀ : s ≠ 0) (hs : Even s) (cont : X.torsion_galois_fixed e) {κ : ℂ}
    (infinite_place_coefficient_data : κ ≠ 0)
    (hκ : ∀ a, κ * gauss_sum_shifted X.Ω (cast_rat_to_real_pair a) ∈ (padic_valuation_subring ι).toSubring.map e) :
      ∃ (n : ℕ) (Φ : Fin n → phase_space_pair (Fin g) → ℂ),
      (∀ i, is_modular_form_condition X.Ω X.lattice (s ^ 2) (Φ i) ∧
        (∀ σ, equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (cast_rat_to_real_pair a) ∈ (padic_valuation_subring ι).toSubring.map e) ∧
      analytic_submodule X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, aeval_intertwining⟩ := X.module_endomorphism_existence s₀ hs
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  let G (b : {b : pair_of_fin_functions (Fin g) (s * k) // lattice_integrality_condition X.lattice s (scale_lattice_point_rat b)}) :
    analytic_submodule X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.theta_is_modular_form_even hs b.2⟩
  have span : analytic_submodule X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) :=
    fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.modular_form_decomposition s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : lattice_integrality_condition X.lattice s (scale_lattice_point_rat b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ infinite_place_coefficient_data).1 (Submodule.subset_span ⟨⟨b, d⟩,
        rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ padic_valuation_subring ι :=
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← exp_int_mul_2, periodic_mod_two (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), complex_exp_zero]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (cast_rat_to_real_pair a) ∈ (padic_valuation_subring ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_,
      root (rational_symplectic_form (scale_lattice_point_rat b.1) (s • a)),
      rfl⟩) (hκ (s • a + scale_lattice_point_rat b.1)) using 1
    rw [hε, mul_left_comm, map_additive_matrix_quadratic_forms, ← Complex.ofReal_ratCast, ← bilinear_form_compatibility_matrix_quadratic_forms,
      map_natural_smul]
    simp [G, embed_option_sigma, gauss_kernel_twist]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧
    (G b).1 (cast_rat_to_real_pair a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero infinite_place_coefficient_data (theta_nonvanishing_matrix_quadratic_forms_5 X.symmetric_implies s₀ _) (X.vanishing_modular_form_theta_galois_modular s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set algebraic_closure_Q_galois_scheme_definitions)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ :=
    bounded_orbit_fixed_element_exists (e.comp (algebraMap L algebraic_closure_Q_galois_scheme_definitions)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := galois_module_invariant_span (Γ := fixing_subgroup_galois_scheme_definitions (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by
    rw [map_mul]; rfl) aeval_intertwining (G b) fun σ h => by
    have unit_product_from_list := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.eisenstein_series_scaling_factor s₀ hs unit_product_from_list
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.equivariant_target_unique_weak (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, infinite_place_coefficient_data] using (hd _ b.2).smul κ))
    have v := X.equivariant_eval_at_lattice_point_simplified (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (unit_product_from_list _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc,
        mul_nsmul,
        smul_inv_smul_cancel_matrix_quadratic_forms_3 (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : analytic_submodule X.Ω X.lattice (s ^ 2)) (h : ∀ a,
    IsAlgebraic ℚ (Ψ.1 (cast_rat_to_real_pair a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (cast_rat_to_real_pair a) ∈ (padic_valuation_subring ι).toSubring.map e := by
    choose z hz using fun a => galois_automorphisms_alg_closure.algebraic_element_in_image_of_e e (h a)
    have : z ∈ Submodule.span algebraic_closure_Q_galois_scheme_definitions (Set.range y) := by
      refine span_membership_lift_through_ring_hom e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ cast_rat_to_real_pair Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ :=
      pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (padic_norm_bounds.padic_prime_gt_one (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a =>
      ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ padic_valuation_subring ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (padic_valuation_subring_mem_iff.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, padic_norm_bounds.padic_algcl_prime_norm_padic_norm_bounds,
      inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans padic_norm_bounds.padic_prime_gt_one) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m =>
    scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).extension_is_algebraic.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.subgroup_index_finite_torsion a'
    obtain ⟨u, u₁, sum_problem_instance_parameters⟩ := X.action_relation_preimage_lattice_preservation (t j) (n := 2 * n) (by positivity) a'
    rw [← X.equivariant_eval_at_lattice_point_simplified (ρ _ (G x.1)).2 (conj _ _) n₀ (sum_problem_instance_parameters n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘
    (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ analytic_submodule X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [aeval_intertwining, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem main_result_72 : p_adic_integrality_result := by
  rintro K _ e g k X w E r s π hr s₀ hs irreducible_of_monic_mod_maximal automorphism_separating_valuation cont ⟨κ, infinite_place_coefficient_data, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : intermediate_field_degree_as_set_function K) : ∃ σ : fixing_subgroup_galois_scheme_definitions (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (extend_ring_aut_to_complex e γ.1).elim fun σ h => ⟨⟨σ, by
      rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : is_modular_form_condition X.Ω X.lattice d F) (c : ∀ σ,
    equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (cast_rat_to_real_pair a) = e z) (γ : intermediate_field_degree_as_set_function K)
        (f : padic_power_compatibility E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ equivariant_map_on_lattice hd h (c σ) (r₀ j) ha
      (automorphism_separating_valuation σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul,
      smul_inv_smul_cancel_matrix_quadratic_forms_3 (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := eigenform_decomposition_span s₀ hs cont infinite_place_coefficient_data hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := galois_descent_matrix_factorization E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.exists_equiv_data σ (r₀ j) a
      exact ⟨⟨a', j, h.relation_preserves_lattice_multiples (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂,
          equivariant_map_on_lattice ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ analytic_submodule X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (cast_rat_to_real_pair t) := by
      simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩,
      fun σ l =>
      Finset.sum_induction _ (fun F => equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ :=
        (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (continuous_vanishing_on_dense_lattice (X := X) hr (sub_mem (sum_mem fun l _ =>
            Submodule.smul_mem _ _ (form l))
            (show _ ∈ analytic_submodule _ _ _ from (hΦ i).1)).1.gaussian_integral_continuous fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := theory_with_continuous_lub.main_result_instance_padic_norm_valuation_ideals K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ stalk_image_subring w ↔ ‖E.e a‖ ≤ 1 :=
    valuation_norm_equivalence_etale_derivations_galois_spectrum ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show stalk_image_subring w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := stalk_image_subring w) irreducible_of_monic_mod_maximal]
    refine fun q => q.exists_right_inv.elim fun b hb =>
      (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : algebraic_closure_Q_galois_scheme_definitions) * _ = 1 from congrArg (fun x : stalk_image_subring w =>
      ((x : K) : algebraic_closure_Q_galois_scheme_definitions)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), padic_valuation_subring_mem_iff.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : algebraic_closure_Q_galois_scheme_definitions) = (π : K) * (b : K) from congrArg
    (fun x : stalk_image_subring w => ((x : K) : algebraic_closure_Q_galois_scheme_definitions)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

theorem main_result_137 : cover_condition_equivalence := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => number_field_subalgebra_property_holds K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) :=
    prime_exclusion_property hr irreducible_implies_proper_smooth_model instance_matrix_quadratic_forms diophantine_transfer_abelian_varieties
    (holds_for_r_ge_2 hr.two_le) (r_ge_two_implies_property2 hr.two_le) main_result_72
    (r_ge_two_implies_property hr.two_le) modular_form_spanning_theorem K A w
  obtain ⟨E⟩ : Nonempty (prime_above_structure w) := (nonempty_extension_etale_derivations_galois_spectrum w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, geometrically_connected_from_proper_flat_matrix_quadratic_forms_3 φ, ⟨φ⟩⟩

end matrix_quadratic_forms

end
