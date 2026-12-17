import Proofs.symplectic_matrix_factorization
import Proofs.galois_descent_criterion
import Proofs.dual_basis_trace_forms
import Proofs.weighted_homogeneous_vanishing
import Proofs.block_det_phase_relation

namespace matrix_quadratic_forms

open MvPolynomial Height homogeneous_vanishing_height schmidt_evertse_ferretti_toolkit Module NumberField

section
variable {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {A M ι σ : Type} [Fintype ι] [Fintype σ]
    [DecidableEq σ] {p : A → ι → ℂ} {t : M → A}
  {x : M → ι → K} {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem precompose_matrix_quadratic_forms (common : noetherian_property_homogeneous_vanishing_height p) {κ : Type} (φ : κ → ι) :
    noetherian_property_homogeneous_vanishing_height fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
private theorem auxiliary_height_bound_matrix_quadratic_forms_3 [Finite ι] [Nonempty σ] (common : noetherian_property_homogeneous_vanishing_height p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a,
      eval (p a ∘ φ) Q = 0)
    (polarization_condition_dual_rational_subgroup : ∀ m, lifts_to_algebra_hom i (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a,
      eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → K, (∀ a, eval (p a) (map i (parameterized_polynomial_construction f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map i (pderiv b (parameterized_polynomial_construction f b v))) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D *
        ((Fintype.card σ + 1) ^ D * finrank ℚ K + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, vandermonde_and_nonvanishing, hQ, boolean_component_weight⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ :=
    existence_of_nonvanishing_derivative_homogeneous (precompose_matrix_quadratic_forms common φ) (Classical.arbitrary σ) free _ Q vandermonde_and_nonvanishing
    hQ boolean_component_weight
  obtain ⟨v, v1, v2, v3, bound_g_by_beta_J⟩ := rational_approximation_with_bounded_height i (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (polarization_condition_dual_rational_subgroup m).imp fun c hc =>
      ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [parameterized_polynomial_construction, φ] using dense (parameterized_polynomial_construction f b ρ) (parameterized_polynomial_homogeneity b ρ)
        (fun m => by simpa [parameterized_polynomial_construction, φ] using hρ m) a) hR hw hs
  have e : map i (parameterized_polynomial_construction f b v) = rename φ (∑ m, C (i (v m)) * ∏ j, X (m j)) := by
    simp only [parameterized_polynomial_construction, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using bound_g_by_beta_J⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, pderiv_rename_commute_homogeneous_vanishing_height_3 hb]
    exact v2

private theorem auxiliary_zariski_density (common : noetherian_property_homogeneous_vanishing_height p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (polarization_condition_dual_rational_subgroup : ∀ m, lifts_to_algebra_hom i (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι K} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map i (E b)) ≠ 0) (r : ℕ) :
    schmidt_evertse_ferretti_toolkit.hom_dense_approximation r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ K) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
      (∀ u ∈ (· ∘ f) '' {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0}, eval u Q = 0) →
        Q = 0 := by
    intro Q j hj hQ hz
    by_contra vandermonde_and_nonvanishing
    let s : Finset ι := Finset.univ.filter (· ∉ Set.range f)
    have hG : (rename f Q * ∏ b ∈ s, E b).IsHomogeneous (j + ∑ _b ∈ s, D) :=
      hQ.rename_isHomogeneous.mul (IsHomogeneous.prod _ _ _ fun b _ => hE b)
    have hle : j + ∑ _b ∈ s, D ≤ k + Fintype.card ι * D := by
      rw [Finset.sum_const, smul_eq_mul]
      exact add_le_add hj (Nat.mul_le_mul_right D (Finset.card_le_univ s))
    have h1 := dense _ hle _ (hG.map i) fun m => ((polarization_condition_dual_rational_subgroup m).eval_zero_of_aeval_zero hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map i (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => vandermonde_and_nonvanishing ?_⟩
          refine map_injective _ i.injective ((free _ j (hQ.map _) fun a =>
            ?_).trans (map_zero _).symm)
          rw [← eval_rename, ← map_rename]
          exact hq a
        · exact ⟨⟨D, (hE b).map _⟩, h0 b (Finset.mem_filter.1 b.2).2⟩
    have h2 := h1 a
    rw [map_mul, map_mul, map_prod, map_prod] at h2
    exact mul_ne_zero (ha none) (Finset.prod_ne_zero_iff.2 fun b hb => ha (some ⟨b, hb⟩)) h2
  by_contra! kernel_nonzero
  choose! w hw using fun H hH => (h H hH).2
  refine Finset.prod_ne_zero_iff.2 (fun H hH => (h H hH).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine weighted_homogeneous_schmidt_evertse_ferretti_toolkit.homogeneous_vanishing_transfer_schmidt_evertse_ferretti_toolkit_3 (T := Set.univ) (fun Q j hj hQ hz u _ => by
    rw [key Q j hj hQ hz, map_zero])
    ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd _ _).trans hS) (fun u hu =>
      ?_)
    (fun j l => y (j, l)) fun _ => trivial
  choose y' hy' hu using hu
  obtain ⟨H, hH, hz⟩ := kernel_nonzero y' hy'
  rw [map_prod]
  refine Finset.prod_eq_zero hH ?_
  simpa only [← hu, Function.comp_apply] using hz

end

theorem main_height_inequality_matrix_quadratic_forms_4 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : elimination_height_bounds.growth_valuation_discriminant_bounds e C) {K : Type}
    [Field K] [NumberField K]
    (i : K →+* ℂ) {A M ι : Type} [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : noetherian_property_homogeneous_vanishing_height p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, submatrix_determinant_matrix_quadratic_forms_2 (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M →
        A} {x : M → ι → K}
    (polarization_condition_dual_rational_subgroup : ∀ m, lifts_to_algebra_hom i (x m) (p (t m)))
    (dense : ∀ j ≤ effective_bound_composition e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m,
        logHeight (x m) ≤ μ)
    (distance_p1X_2L : ∀ m π, lifts_to_algebra_hom i π (submatrix_determinant_matrix_quadratic_forms_2 (T (t m))) → η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ polynomial_n_r_bound n * (μ + finrank ℚ K) +
      (∑ m ∈ Finset.range (effective_bound_composition e n r),
        C m (finrank ℚ K) : ℕ) * (1 + Real.log |(discr K : ℝ)|) := by
  classical
  obtain ⟨f, free⟩ := existence_free_composition_map T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ product_triple_le rho_eq_s_on_G2 h_rho_properties h_rho_property using auxiliary_height_bound_matrix_quadratic_forms_3 common free dependent polarization_condition_dual_rational_subgroup
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun l j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ l).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have house_pow_le_pow_house : (g + 2) ^ D ≤ (n + 2) ^ n :=
    (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) hD)
  have morphism_evaluation_at_points : Fintype.card (ι × (Fin D → Option (Option (Fin g)))) ≤ n * (n + 2) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul hι house_pow_le_pow_house
  have h_mul_le_left_2 := Nat.mul_le_mul_left r hι
  have key := main_height_inequality_schmidt_evertse_ferretti_toolkit (n := n * (n + 2) ^ n + r * n + r + n + 1) (r := r) (R := lift_poly_to_extended_vars D f)
    (z := fun s : _ × _ => ρ s.1 s.2) (η := η) h inj (by omega) (by
      omega) (fun b _ => degree_bound_for_integer_polynomial (by omega) b) μ₀
    (fun y hy => ?_) (auxiliary_zariski_density (D := D - 1) common free polarization_condition_dual_rational_subgroup
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (parameterized_polynomial_homogeneity b (ρ b)).pderiv) rho_eq_s_on_G2 r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + finrank ℚ K) := by
      refine ((homogeneous_vanishing_height.logHeight_product_bound ρ h_rho_properties).trans (Finset.sum_le_sum fun b _ =>
        h_rho_property b)).trans ?_
      have h1 : ((Fintype.card (Option (Fin g)) : ℝ) + 1) ^ D ≤ (n + 2) ^ n := by
        rw [Fintype.card_option, Fintype.card_fin]
        exact_mod_cast house_pow_le_pow_house
      have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
      have h3 : (Fintype.card ι : ℝ) ≤ n := Nat.cast_le.2 hι
      have h4 : (0 : ℝ) ≤ (n + 2) ^ n := by positivity
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      nlinarith [mul_nonneg h4 μ₀, mul_le_mul_of_nonneg_right h2 μ₀, n.cast_nonneg (α := ℝ)]
    have h5 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 morphism_evaluation_at_points) 1) hz (logHeight_nonneg _)
      (by positivity)
    rw [effective_bound_composition, polynomial_n_r_bound]
    push_cast at key h5 ⊢
    linarith
  · obtain ⟨m, rfl, hs⟩ := hy
    simp only [eval_map_eq_apply]
    have h1 (b) (hb : b ∉ Set.range f) :
        eval (x m) (parameterized_polynomial_construction f b (ρ b)) = 0 ∧ eval (x m) (pderiv b (parameterized_polynomial_construction f b (ρ b))) ≠ 0 :=
      ⟨((polarization_condition_dual_rational_subgroup m).eval_zero_of_aeval_zero (parameterized_polynomial_homogeneity b (ρ b))).1 (product_triple_le b _), hs b hb⟩
    refine ⟨noncritical_points_exist h1, low m, fun v boolean_component_weight => ?_⟩
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add_one]
    refine distance_p1X_2L m _ ?_
    obtain ⟨κ, hκ, hp⟩ := polarization_condition_dual_rational_subgroup m
    have h2 := determinant_scaling_under_ring_map i hκ h1 boolean_component_weight (T (t m)) fun b _ j => by
      rw [← hp, ← ring_hom_map_construction]
      exact kernel D _ ((parameterized_polynomial_homogeneity b (ρ b)).map _) (product_triple_le b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module

open Polynomial IntermediateField in
private theorem galois_closure_degree_bound_matrix_quadratic_forms_3 (F : intermediate_field_Q_galois_automorphisms_alg_closure) [NumberField F] :
    ∃ (L : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧
      finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ alg_closure_Q)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet alg_closure_Q))
    (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ alg_closure_Q)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet alg_closure_Q), {}, .of_separable_splitting_field sep, ?_,
    ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2
      (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _
      (Polynomial.Gal.galActionHom_injective _ alg_closure_Q)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {g k N : ℕ}
    {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : phase_space_pair (Fin g) →+ hensel_lift_transcendence.abelian_variety_eval A e}

theorem galois_extension_with_symmetry (t : hensel_lift_transcendence.is_good_matrix_data A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l,
    j (k • cast_integer_to_real_pair l) = 0) (N₀ : N ≠ 0) (z_sub_x_ne_zero : 8 ∣ N) :
    ∃ (L : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a',
        rational_phase_space_point a →
        hensel_lift_transcendence.galois_twist_eval A hσ (j a) = j a' → ∃ t : ℂ,
          σ ∘ lift_to_away_den N Ω ((N : ℝ) • a) = t • lift_to_away_den N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨_, _, X, π, sc_iterate_predicate, rfl, hπ⟩ := hensel_lift_transcendence.existence_of_shimura_galois_module t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := torsion_kernel_finite torsion_surjective_and_cardinality A T₀
  obtain ⟨L₁, _, le₁, neg_log_V1_weight, spec_map_compat⟩ := discriminant_bound_number_field.galois_fixed_field_existence_discriminant_bound_number_field
    (DistribMulAction.toAddMonoidEnd (field_fixing_subgroup K) (height_one_spectrum_adic A))
      fin (torsion_surjective_and_cardinality _ A _ T₀).2.le (finite_set_stabilizer fin)
  obtain ⟨L₂, _, le₂, root, neg_log_V2_weight, -⟩ :=
    discriminant_bound_number_field.root_of_unity_field_extension (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← exp_int_mul_2,
      periodic_mod_two (t      := 0) 1 (by push_cast; ring), complex_exp_zero]))
  obtain ⟨L, _, _, h_le_scaled, h_torsion_bound_2⟩ := galois_closure_degree_bound_matrix_quadratic_forms_3 L₂
  rw [t.dim] at neg_log_V1_weight
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans h_le_scaled), h_torsion_bound_2.trans (Nat.factorial_le
    (neg_log_V2_weight.trans (Nat.mul_le_mul_right _ neg_log_V1_weight))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := automorphism_descends_to_subfield e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (h_le_scaled m)))
  have inj := base_change_map_injective A (i := algebraMap K alg_closure_Q) e rfl
  have act (Q : height_one_spectrum_adic A) :
    hensel_lift_transcendence.galois_twist_eval A hσ (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl Q) = additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e rfl (γ • Q) :=
    (hensel_lift_transcendence.base_change_compatibility_abelian_variety_period_torsor rfl _ _ (galois_embedding_fixed_on_base hσ) Q).trans
      (hensel_lift_transcendence.base_change_compatibility_abelian_variety_period_torsor (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : height_one_spectrum_adic A) (h : n • Q = 0) : γ • Q = Q :=
    (spec_map_compat γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ integer_lattice_subgroup _) : π (k • a) = 0 :=
    inj ((lattice_membership_characterization_differentiable_lattice_structure.1 (image_lattice_equiv.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, half_dim_intersection, law⟩ := (sc_iterate_predicate.trivial_lift_construction k₀ zero).abelian_lift_galois_action
  obtain ⟨a, rfl⟩ := surjectivity_onto_positive_definite r
  obtain ⟨n, n₀, q⟩ := lattice_scaling_exists a
  obtain ⟨U, ⟨-, u₁⟩, sum_problem_instance_parameters⟩ :=
    law γ (sc_iterate_predicate.trivial_lift_galois_compatibility k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((z_sub_x_ne_zero.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace sum_problem_instance_parameters : ∀ a, (4 * N ^ 2 * n) • a ∈ integer_lattice_subgroup _ → γ • π a = π (U a) :=
    fun a h => sum_problem_instance_parameters a h ()
  have left_mult_conjugation := X.volume_bound_measure.left_mult_conjugation 2 le_rfl
  have up {m n : ℕ} {a : rational_pair_type (Fin g)} (d : m ∣ n) (h : m • a ∈ integer_lattice_subgroup _) :
    n • a ∈ integer_lattice_subgroup _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ integer_lattice_subgroup _) : U a - a ∈ integer_lattice_subgroup _ :=
    sc_iterate_predicate.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← sum_problem_instance_parameters a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (gauss_sum_nonvanishing_gaussian_sum_identities half_dim_intersection 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) :
    gauss_sum_eval_scaled m X.Ω (cast_rat_to_real_pair a) b = c * e (weil_summand m ε θ a b) := by
    rw [← eval_simplify_m, weil_summand, weil_summand, map_mul, half_dim_intersection.ex, half_dim_intersection.sc_nnreal,
      mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) :
    σ (gauss_sum_eval_scaled N X.Ω (cast_rat_to_real_pair a) b) = σ c / c * gauss_sum_eval_scaled N X.Ω
    (cast_rat_to_real_pair (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ :=
      linear_map_shift_with_norm_condition left_mult_conjugation N₀ (fun x h => one x (up ⟨2, by
        ring⟩ h)) (scalar_mul_mem_sublattice N₀ b)
    have countable_alg_closed := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (scalar_mul_mem_sublattice N₀ b)
    have semiconj_map : (4 * N ^ 2 * n) • N • a ∈ integer_lattice_subgroup _ := by rw [smul_comm]; exact nsmul_mem q N
    have perm_cond_apply := (theta_function_satisfies_condition s one_ne_zero).almost_everywhere_main_result (N • U a + scale_lattice_point_rat b) y y₁
    beta_reduce at perm_cond_apply
    rw [half_dim_intersection.sc_nnreal, half_dim_intersection.sc_nnreal, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at perm_cond_apply
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀,
      weil_summand, weil_summand, map_mul γ.1,
      (u₁ _ countable_alg_closed).2 _ semiconj_map, (u₁ _ (by rw [smul_add]; exact add_mem semiconj_map countable_alg_closed)).1, map_add, map_nsmul, y₂,
        ← add_assoc, perm_cond_apply,
      ← mul_assoc, ← left_mult_conjugation.add, ← mul_one (ε (rational_symplectic_form (scale_lattice_point_rat b) _)), ← y₃,
        ← left_mult_conjugation.add]
    congr 4
    simp only [rational_symplectic_form, Prod.fst_add, Prod.snd_add, add_dotProduct,
      dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := lattice_membership_characterization_differentiable_lattice_structure.1 (t.ker.1 (show j (cast_rat_to_real_pair (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, sum_problem_instance_parameters a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.gaussian_shift_even (even_iff_two_dvd.2 (.trans (by
    decide) z_sub_x_ne_zero))] at key
  refine ⟨σ c / c * complex_exponential_factor (N ^ 2 * symplectic_form_gaussian_sum_identities a' (cast_integer_to_real_pair l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, equals_matrix_quadratic_forms s, equals_matrix_quadratic_forms s,
    smul_eq_mul, mul_assoc]
  exact key b

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : abelian_data g k C Γ)

theorem abelian_data.exists_scaled_action_preserving_map {n : ℕ} (n₀ : n ≠ 0) :
    ∃ Y : abelian_data g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : phase_space_pair (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : phase_space_pair (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.symmetric_implies,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl,
      fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by
      rw [lattice_map_smul_gaussian_sum_identities, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • cast_integer_to_real_pair l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, gaussians_is_gaussian, period, law⟩ := X.conjugate σ
    refine ⟨F, gaussians_is_gaussian, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q =>
      (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans
      (congrArg X.map (U.map_smul _ _))

theorem abelian_data.map_kernel_factorization_and_torsion {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (shifted_momentum X.Ω a)) :
    (∀ z, u z = 0 → z ∈ lattice_from_matrix_cols X.Ω) ∧ ∀ z ∈ lattice_from_matrix_cols X.Ω, k • u z = 0 := by
  have algebraic_element_periodic_under_ring_endo (m : frobenius_energy_measure g → ℤ) :
      shifted_momentum X.Ω (cast_integer_to_real_pair (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, shifted_momentum]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (algebraic_element_periodic_under_ring_endo (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (algebraic_element_periodic_under_ring_endo m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem abelian_data.finite_special_values_set (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.torsion_theta_value b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : complex_exponential_factor (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← exp_int_mul_2, periodic_mod_two (t := 0) 1 (by push_cast; field_simp; ring),
      complex_exp_zero]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * eval_quadratic_form_on_lattice M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.torsion_value_decomposition M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨complex_exponential_factor (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast,
    ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] {A : proper_integral_group_obj K} {e : alg_closure_Q →+* ℂ}
    {F : abelian_var_structure A e g}
  {X : abelian_data g k (points_over_algebra A (e.comp (algebraMap K alg_closure_Q))) (fixing_subgroup_galois_scheme_definitions (e '' K))}

omit [NumberField K] in
private theorem abelian_var_structure.is_abelelian_condition.exists_finite_fixing_finset (c : F.is_abelelian_condition X) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ S : Finset alg_closure_Q,
    ∀ σ : fixing_subgroup_galois_scheme_definitions (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 →
      X.action σ y = y := by
  obtain ⟨S, hS⟩ :=
    finite_set_stabilizer (s := {P | N • P = 0})
    (torsion_kernel_finite torsion_surjective_and_cardinality (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.ultraproduct_geodesic_existence N₀ hy
  obtain ⟨γ, hγ⟩ := lift_ring_automorphism_through_embedding e σ.1
  let s : intermediate_field_degree_as_set_function K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.action_compatible_with_cover_map (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem abelian_var_structure.is_abelelian_condition.exists_weil_pairing_and_galois_invariance (c : F.is_abelelian_condition X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.bounded_orbit_point M B ω ∧ ∀ b, X.algebraic_and_bounded_theta M B (κ • X.torsion_theta_value b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
        σ (κ * X.torsion_theta_value b x) = κ * X.torsion_theta_value b x := by
  obtain ⟨S, hS⟩ := c.exists_finite_fixing_finset (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.map_kernel_factorization_and_torsion (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ :=
    hensel_lift_transcendence.existence_with_torsion_condition (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (u := F.exp) F.dim_eq
    ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩ X.symmetric_implies hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have half_dim_intersection := eq ▸ Y.half_dim_intersection
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (matrix_function_nonzero X.symmetric_implies even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.algebraicity_of_normalized_torsion_value M₀ d half_dim_intersection n₀ b (x := x) m₀
  have fin := X.finite_special_values_set M₀ d (eval_quadratic_form_on_lattice M X.Ω b₀)⁻¹
  generalize hW :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = (eval_quadratic_form_on_lattice M X.Ω b₀)⁻¹ * X.torsion_theta_value b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (eval_quadratic_form_on_lattice M X.Ω b₀)⁻¹ * X.torsion_theta_value b x ∈ W :=
    hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ :=
    bounded_orbit_fixed_element_exists (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ :=
    ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image
    logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (eval_quadratic_form_on_lattice M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by
    omega)),
    (Set.encard_le_encard (by
      rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b =>
      ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl,
    ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Nat.one_le_cast.2 finrank_pos)))⟩

end matrix_quadratic_forms

end
