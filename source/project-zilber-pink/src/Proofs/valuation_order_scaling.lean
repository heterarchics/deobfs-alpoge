import Proofs.block_matrix_valuation
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem eta_vanishes_on_tail (η : lie_algebra_basis_structure g) (j : Fin r) : p_is_unit η (.inr (Fin.natAdd g j)) = 0 := by simp [p_is_unit, g_inverse_lipschitz]
theorem weighted_sum_preserves_property_valuation_equivalence_asymptotics {L : ℕ} {a : lie_algebra_basis_structure (g + r)} (h : structure_factorization_bound L a) (k : ℤ) (η : lie_algebra_basis_structure g) : bounded_strip_region L ((4 : ℤ) • a + k • p_is_unit η) :=
  ⟨a, h, fun j => by simp [eta_vanishes_on_tail]⟩
theorem dot_product_tail_identity {L : ℕ} {a : matrix_over (g + r) ℤ} (h : matrix_mv_polynomial_entries L a) (x : lie_algebra_basis_structure (g + r)) (j : Fin r) :
    (a *ᵥ x) (.inr (Fin.natAdd g j)) = x (.inr (Fin.natAdd g j)) := by
  change a _ ⬝ᵥ x = _
  rw [(h.2.2 j).1, single_dotProduct, one_mul]
theorem scalar_mult_preserves_order (hA : special_element_action_statement) (lw : Lw g M) {γ : multiplicative_submultiplicative (g + r)} (h : good_tuple_structure_polynomial_representation_and_determinant_solvers M γ) {L : ℕ} {x : lie_algebra_basis_structure (g + r)} :
    bounded_strip_region L (γ.1 *ᵥ x) ↔ bounded_strip_region L x := by
  have := (hA g r M lw (fun _ => ⟨0, lw_implies_positive_valuation_height_approximation lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
  simp only [bounded_strip_region, dot_product_tail_identity this]
theorem order_mul_scalar_mult {l : ℕ} (q : ℕ) {a : lie_algebra_basis_structure (g + r)} (h : bounded_strip_region l a) : bounded_strip_region (l * q) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul, h2, mul_assoc]
  · simp only [Pi.smul_apply, smul_eq_mul, h3]; ring
theorem count_invariant_under_scaling (l : ℕ) {q : ℕ} (hq : 0 < q) (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) (a : lie_algebra_basis_structure (g + r)) :
    units_map_matrix (l * q) c₀ T ((q : ℤ) • a) = units_map_matrix l c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [units_map_matrix, units_map_matrix]; congr 2; ext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [← mul_assoc, mul_comm (q : ℚ), mul_div_mul_right _ _ this]

section
variable {E F F' : Type} [Field E] [Field F] [Field F'] (ι : E →+* F) (ι' : E →+* F') {O : ValuationSubring F}
  {O' : ValuationSubring F'} (h : ∀ a, ι a ∈ O ↔ ι' a ∈ O')
include h
theorem valuations_are_equivalent : (O.valuation.comap ι).IsEquiv (O'.valuation.comap ι') :=
  Valuation.isEquiv_iff_val_le_one.2 fun {a} => by
    simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, h]
theorem transport_across_equivalence (hA : special_element_action_statement) (lw : Lw g M) {L : ℕ} {𝓗 : matrix_over (g + r) ℤ → Prop} (ω z : E) {U U' : lie_algebra_basis_structure (g + r) → F}
    {V V' : lie_algebra_basis_structure (g + r) → F'} (hU : ∀ x, bounded_strip_region L x → (∃ e, ι e = U x ∧ ι' e = V x) ∧ ∃ e, ι e = U' x ∧ ι' e = V' x)
    {t : padic_matrix_convergence g r M} (p : matroid_structure_entropy_decomposition_determinant_4 L 𝓗 (ι ω) (ι z) U U' O t) : matroid_structure_entropy_decomposition_determinant_4 L 𝓗 (ι' ω) (ι' z) V V' O' t := by
  have q := valuations_are_equivalent ι ι' h
  rcases t with t | t
  · obtain ⟨γ, h1, ⟨k, h2⟩, h3⟩ := p
    refine ⟨γ, h1, ⟨k, fun x hx => ?_⟩, h3⟩
    obtain ⟨a, a1, a2⟩ := (hU x hx).1
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := (hU _ ((scalar_mult_preserves_order hA lw h1).2 hx)).2
    have := h2 x hx
    rw [← a1, ← bound_iterated, ← map_pow, ← map_mul, ← map_sub] at this
    rw [← a2, ← k_leq_R_bound, ← map_pow, ← map_mul, ← map_sub]
    exact q.lt_one_iff_lt_one.1 this
  · obtain ⟨N, s, h1, h2, h3, h4⟩ := p
    refine ⟨N, s, h1, h2, h3, fun a ha => ?_⟩
    obtain ⟨η, D, k, ⟨d0, d1⟩, d2⟩ := h4 a ha
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := (hU _ (weighted_sum_preserves_property_valuation_equivalence_asymptotics ha (2 * L) η)).2
    refine ⟨η, D, k, ⟨d0, ?_⟩, d2⟩
    rw [← bound_iterated, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀] at d1
    rw [← k_leq_R_bound, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀]
    exact q.eq_iff.1 d1
end

section
variable {G l : ℕ} {b : Bool} {x y z : matrix_over G ℤ}
theorem equiv_mod_characterization : same_charpoly_under_rep l b x y ↔ ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ torus_fourier_theta_series.t_pow_r_eq l x = (s : ZMod l) • torus_fourier_theta_series.t_pow_r_eq l y :=
  exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => torus_fourier_theta_series.zmod_matrix_equiv_iff.trans (by rw [torus_fourier_theta_series.int_matrix_to_zmod_smul])
theorem equiv_mod_refl : same_charpoly_under_rep l b x x := equiv_mod_characterization.2 ⟨1, isCoprime_one_left, fun _ => rfl, by simp⟩
theorem equiv_mod_trans (h : same_charpoly_under_rep l b x y) (h' : same_charpoly_under_rep l b y z) : same_charpoly_under_rep l b x z := by
  obtain ⟨s, a1, a2, a3⟩ := equiv_mod_characterization.1 h
  obtain ⟨s', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := equiv_mod_characterization.1 h'
  exact equiv_mod_characterization.2 ⟨s * s', a1.mul_left bound_iterated, fun e => by rw [a2 e, k_leq_R_bound e, mul_one], by rw [a3, card_le_two_pow_T, smul_smul, Int.cast_mul]⟩
theorem equiv_mod_symm (h : same_charpoly_under_rep l b x y) : same_charpoly_under_rep l b y x := by
  obtain ⟨s, ⟨u, v, a1⟩, a2, a3⟩ := equiv_mod_characterization.1 h
  cases b
  · refine equiv_mod_characterization.2 ⟨u, ⟨s, v, by rw [mul_comm s, a1]⟩, by simp, ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod l) a1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, Int.cast_one] at this
    rw [a3, smul_smul, this, one_smul]
  · exact equiv_mod_characterization.2 ⟨1, isCoprime_one_left, fun _ => rfl, by rw [a3, a2 rfl]; simp⟩
theorem equiv_mod_mul_compat (h : same_charpoly_under_rep l b x y) (A B : matrix_over G ℤ) : same_charpoly_under_rep l b (A * x * B) (A * y * B) := by
  obtain ⟨s, a1, a2, a3⟩ := equiv_mod_characterization.1 h
  exact equiv_mod_characterization.2 ⟨s, a1, a2, by simp only [map_mul, a3, mul_smul_comm, smul_mul_assoc]⟩
end
theorem isLeft_substitution {L : ℕ} {𝔲 : Sub r} {T T' : triplet_structure (g + r)} {t : padic_matrix_convergence g r M} (a b : matrix_over (g + r) ℤ) (h : same_charpoly_under_rep L t.isLeft a b)
    (p : theta_submodule L 𝔲 T T' t b) : theta_submodule L 𝔲 T T' t a := by
  obtain ⟨s, -, a2, a3⟩ := equiv_mod_characterization.1 h
  rcases t with t | t <;> intro A hA <;> obtain ⟨B, bound_iterated, k_leq_R_bound⟩ := p A hA <;> replace k_leq_R_bound := torus_fourier_theta_series.zmod_matrix_equiv_iff.1 k_leq_R_bound
  · rw [a2 rfl, Int.cast_one, one_smul] at a3
    exact ⟨B, bound_iterated, torus_fourier_theta_series.zmod_matrix_equiv_iff.2 (by rwa [map_mul, map_mul, a3, ← map_mul, ← map_mul])⟩
  · refine ⟨s • B, ?_, torus_fourier_theta_series.zmod_matrix_equiv_iff.2 ?_⟩
    · rw [show omega_is_good (s • B) = (s : ℚ) • omega_is_good B by
        ext i j; simp only [omega_is_good, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]]
      exact SMulMemClass.smul_mem _ bound_iterated
    · rw [torus_fourier_theta_series.int_matrix_to_zmod_smul, ← k_leq_R_bound]
      simp only [map_sub, map_mul, a3, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem factorization_through_product {Γ : Type} [Group Γ] (ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)) (t : padic_matrix_convergence g r M) (x : Γ) : ∃ A B, ∀ κ R γ,
    volume_bound_measure ρ κ R (x * γ) t = A * volume_bound_measure ρ κ R γ t * B := by
  rcases t with t | t
  · refine ⟨(ρ true x).1, (ρ false x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [volume_bound_measure, ← Submonoid.coe_mul, map_mul, _root_.mul_inv_rev, mul_assoc]
  · refine ⟨(ρ true x).1, (ρ true x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [volume_bound_measure, mul_sub, sub_mul, mul_one, ← Submonoid.coe_mul, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc,
      mul_inv_cancel, Submonoid.coe_one]
theorem predicate_transfer_by_translation {Γ : Type} [Group Γ] {K c : ℕ} {lam h_poly_witness : Γ → Prop} (h : fraction_ring_embedding K c lam) (d : Γ)
    (e : ∀ γ, h_poly_witness γ → lam (γ * d)) : fraction_ring_embedding K c h_poly_witness := by
  obtain ⟨w, hw⟩ := h
  exact ⟨fun j => w j * d⁻¹, fun γ => (Set.ncard_le_ncard fun j hj => by simpa [mul_assoc] using e _ hj).trans (hw γ)⟩
theorem total_degree_bound_without_X0 {is_isomorphism_data : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ is_isomorphism_data) : is_isomorphism_data.totalDegree ≤ (rename_polynomial_with_factor is_isomorphism_data).totalDegree := by
  have : MvPolynomial.X 0 * is_isomorphism_data = MvPolynomial.rename (finSuccEquiv n).symm (rename_polynomial_with_factor is_isomorphism_data) := by
    rw [rename_polynomial_with_factor, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]
  refine (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (dvd_mul_left is_isomorphism_data (MvPolynomial.X 0))
    (mul_ne_zero (MvPolynomial.X_ne_zero _) fun e => h (e ▸ dvd_zero _))).trans ?_
  rw [this]; exact MvPolynomial.totalDegree_rename_le _ _
theorem bound_monotone_in_Y_valuation_equivalence_asymptotics {𝔲 : Sub r} {Y Y' : ℝ} {B : ℕ} {T T' : triplet_structure (g + r)} {t : padic_matrix_convergence g r M} (h : main_conjunction_structure 𝔲 Y B T T' t) (hY : Y ≤ Y') :
    main_conjunction_structure 𝔲 Y' B T T' t := by
  rcases t with t | t
  · obtain ⟨⟨q, N, h1, h2⟩, h3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, h3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : extended_configuration_data g r M m} {c₀ : separating_model_data g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
theorem bound_monotone_in_Y_main {c Y Y' : ℕ} {is_isomorphism_data : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r))}
    {ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)} (h : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (hY : Y ≤ Y') : SolutionBundle I c₀ T ξ c Y' is_isomorphism_data 𝒮 Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  refine { h with matrix_map_subtype := { h.matrix_map_subtype with
    size := ⟨h.matrix_map_subtype.size.1.trans hR, h.matrix_map_subtype.size.2.trans (Real.exp_le_exp.2 hR)⟩
    bounded_cover := fun w => let ⟨A, a, b⟩ := h.matrix_map_subtype.bounded_cover w; ⟨A, a.trans hR, b⟩
    low := fun p hp R h1 h2 j => ?_
    arithmetic_condition_from_level_orbit_closure_and_subspace_codimension := fun Z one_point_weighted_sum_probabilistic_independence_bounds p hp hr => ?_ } }
  · rw [show (Y' : ℝ) * R = Y * R + (Y' - Y) * R by ring, add_smul, ← add_assoc]
    exact (h.matrix_map_subtype.low p hp R h1 h2 j).add_posSemidef (PosSemidef.one.smul (mul_nonneg (sub_nonneg.2 hR) (by linarith)))
  · have e : ((Y : ℝ) + Z) ^ c ≤ (Y' + Z) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    obtain ⟨⟨N, a1, a2⟩, a3⟩ := h.matrix_map_subtype.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension Z one_point_weighted_sum_probabilistic_independence_bounds p hp hr
    exact ⟨⟨N, a1, a2.trans e⟩, fun j => let ⟨α, bound_iterated, k_leq_R_bound⟩ := a3 j
      ⟨α, bound_iterated, fun x y => (k_leq_R_bound x y).trans (Real.exp_le_exp.2 e)⟩⟩

variable (G : TransferData g r 𝕃)
def NonnegMulHom (c₀ : separating_model_data g M) (ξ : Fin m → 𝕃) (l : ℕ) (σ : 𝕃 ≃ₐ[kernel_sub T] 𝕃) (q : approximation_structure_probabilistic_independence_bounds (exists_renaming_subgroup g r) (Fin m)) : Prop :=
  (∀ i, G.j (σ (ξ i)) = q.2 i) ∧ (∀ k, G.j (σ (G.ζ l k)) = complex_exponential_at_rational (2 * l) k) ∧
    ∀ j a, bounded_strip_region l a → G.j (σ (cond j (G.U' l a) (G.U l a))) = units_map_matrix l c₀ (coordinate_growth_bound j q.1) a
variable {G} {σ σ' : 𝕃 ≃ₐ[kernel_sub T] 𝕃} {l : ℕ} {q q' : approximation_structure_probabilistic_independence_bounds (exists_renaming_subgroup g r) (Fin m)}
theorem compatibility_from_extension {e : ℕ} {p : TM g r n m} (h0 : T 0 ≠ 0) (h : submodule_extension_structure G c₀ e l T ξ (fun a => G.j (σ a)) p) : NonnegMulHom G c₀ ξ l σ p.2 := by
  refine ⟨fun i => (h.2.1 i).symm, h.2.2.1, fun j a ha => ?_⟩
  have := h.2.2.2 a ha
  simp only [map_mul, map_pow] at this
  have n0 : G.j (σ (T 0)) ^ e ≠ 0 := pow_ne_zero _ (by simpa using h0)
  cases j
  exacts [mul_left_cancel₀ n0 this.1, mul_left_cancel₀ n0 this.2]
theorem compatibility_odd_multiple_reduction {k : ℕ} (ok : G.base_change_data I c₀ ξ) (hl : Odd l) (hk : Odd k) (h : NonnegMulHom G c₀ ξ (l * k) σ q) : NonnegMulHom G c₀ ξ l σ q := by
  obtain ⟨a1, a2⟩ := ok.2 l hl
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := ok.2 _ (hl.mul hk)
  refine ⟨h.1, fun i => ?_, fun j a ha => ?_⟩
  · have kappa_injective : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.pos.ne'
    have e : complex_exponential_at_rational (2 * (l * k)) (k ^ 2 * i) = complex_exponential_at_rational (2 * l) i := by
      rw [complex_exponential_at_rational, complex_exponential_at_rational]; congr 1; push_cast
      rw [show (8 : ℂ) * (2 * (l * k)) ^ 2 = k ^ 2 * (8 * (2 * l) ^ 2) by ring, mul_div_mul_left _ _ (pow_ne_zero _ kappa_injective)]
    rw [G.j.injective ((a1 i).trans ((bound_iterated _).trans e).symm), h.2.1, e]
  · rw [← count_invariant_under_scaling l hk.pos, ← h.2.2 j _ (order_mul_scalar_mult k ha)]
    congr 2
    cases j
    exacts [G.j.injective ((a2 a).1.trans ((k_leq_R_bound _).1.trans (count_invariant_under_scaling l hk.pos _ _ a)).symm),
      G.j.injective ((a2 a).2.trans ((k_leq_R_bound _).2.trans (count_invariant_under_scaling l hk.pos _ _ a)).symm)]
theorem xi_in_kernel (i : Fin m) : ξ i ∈ G.K l T ξ := IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
theorem conditional_U_in_kernel (j : Bool) {a : lie_algebra_basis_structure (g + r)} (h : bounded_strip_region l a) : cond j (G.U' l a) (G.U l a) ∈ G.K l T ξ := by
  cases j
  exacts [IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, h, rfl⟩)), IntermediateField.subset_adjoin _ _ (.inr ⟨a, h, rfl⟩)]
theorem kernel_map_equality_iff (h : NonnegMulHom G c₀ ξ l σ q) (h' : NonnegMulHom G c₀ ξ l σ' q') : lift_zmod_equidistribution_approximation (G.K l T ξ) σ = lift_zmod_equidistribution_approximation (G.K l T ξ) σ' ↔
    q.2 = q'.2 ∧ ∀ j a, bounded_strip_region l a → units_map_matrix l c₀ (coordinate_growth_bound j q.1) a = units_map_matrix l c₀ (coordinate_growth_bound j q'.1) a := by
  constructor
  · intro e
    have e' : ∀ x ∈ G.K l T ξ, G.j (σ x) = G.j (σ' x) := fun x hx => congrArg G.j (DFunLike.congr_fun e ⟨x, hx⟩)
    exact ⟨funext fun i => (h.1 i).symm.trans ((e' _ (xi_in_kernel i)).trans (h'.1 i)),
      fun j a ha => (h.2.2 j a ha).symm.trans ((e' _ (conditional_U_in_kernel j ha)).trans (h'.2.2 j a ha))⟩
  · intro e
    refine IntermediateField.adjoin_algHom_ext (kernel_sub T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · rw [h.1, h'.1, e.1]
    · rw [h.2.1, h'.2.1]
    · exact (h.2.2 false a ha).trans ((e.2 false a ha).trans (h'.2.2 false a ha).symm)
    · exact (h.2.2 true a ha).trans ((e.2 true a ha).trans (h'.2.2 true a ha).symm)
theorem valuation_transfer_to_quotient (hA : special_element_action_statement) (lw : Lw g M) (I : extended_configuration_data g r M m) {O : ValuationSubring ℂ} (h : NonnegMulHom G c₀ ξ l σ q)
    (e : ∀ a : G.K l T ξ, σ' a ∈ O.comap G.j ↔ σ a ∈ O.comap G.j) :
    ((O.comap G.j).valuation (σ' (ξ I.z)) < 1 ↔ O.valuation (q.2 I.z) < 1) ∧ ∀ 𝓗 (t : padic_matrix_convergence g r M),
      matroid_structure_entropy_decomposition_determinant_4 l 𝓗 (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step (O.comap G.j) σ') t ↔
        matroid_structure_entropy_decomposition_determinant_4 l 𝓗 (q.2 I.ζ) (q.2 I.z) (units_map_matrix l c₀ (coordinate_growth_bound false q.1)) (units_map_matrix l c₀ (coordinate_growth_bound true q.1)) O t := by
  let ι := G.j.comp (lift_zmod_equidistribution_approximation (G.K l T ξ) σ : G.K l T ξ →+* 𝕃)
  rw [← h.1, ← h.1]
  refine ⟨(valuations_are_equivalent (lift_zmod_equidistribution_approximation (G.K l T ξ) σ' : G.K l T ξ →+* 𝕃) ι e).lt_one_iff_lt_one (x := ⟨_, xi_in_kernel I.z⟩), fun 𝓗 t =>
    ⟨transport_across_equivalence (algebraMap (G.K l T ξ) 𝕃) ι e hA lw ⟨_, xi_in_kernel I.ζ⟩ ⟨_, xi_in_kernel I.z⟩ fun x hx =>
      ⟨⟨⟨_, conditional_U_in_kernel false hx⟩, rfl, h.2.2 false x hx⟩, ⟨_, conditional_U_in_kernel true hx⟩, rfl, h.2.2 true x hx⟩,
    transport_across_equivalence ι (algebraMap (G.K l T ξ) 𝕃) (fun a => (e a).symm) hA lw ⟨_, xi_in_kernel I.ζ⟩ ⟨_, xi_in_kernel I.z⟩ fun x hx =>
      ⟨⟨⟨_, conditional_U_in_kernel false hx⟩, h.2.2 false x hx, rfl⟩, ⟨_, conditional_U_in_kernel true hx⟩, h.2.2 true x hx, rfl⟩⟩⟩
end
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
