import Proofs.matrix_cancellation_embedding
import Proofs.absorption_quadratic_forms
import Proofs.birational_pullback_chart

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec

variable {K : field_structure_def} [NumberField K] {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g q k m m' : ℕ} {F : abelian_variety_multiplicative_structure A e g}
  {F' : abelian_variety_multiplicative_structure B e g} {Y : analytic_cover_structure g q m (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (stabilizer_of_fixed_point (e '' K))}
  {Y' : analytic_cover_structure g q m' (valuation_ring_structure B (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (stabilizer_of_fixed_point (e '' K))}

omit [NumberField K] in
private theorem abelian_variety_multiplicative_structure.theta_span_condition_theta_galois_modular.action_commutes_with_map_matrix_quadratic_forms_3 (h : F.theta_span_condition_theta_galois_modular Y) {σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)} {s : stabilizer_of_intermediate_field K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) (P : main_structure_unitary_approximation_setup A) : Y.action σ (valuation_ring_structure.map A e rfl P) = valuation_ring_structure.map A e rfl (s • P) := by
  refine valuation_ring_structure.ext ((h.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_abelian_variety_classification e) P.additive_spec_hom_left_component) =
    CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_abelian_variety_classification e) (CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_abelian_variety_classification (s.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic)) P.additive_spec_hom_left_component)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (s.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z => (hs z).symm]

private theorem inverse_matrix_mul_vec_identity {N : Matrix (Fin g) (Fin g) ℂ} (hN : N.det ≠ 0) (z : Fin g → ℂ) :
    N⁻¹ *ᵥ N *ᵥ z = z := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hN.isUnit, one_mulVec]

theorem abelian_variety_multiplicative_structure.theta_span_condition_theta_galois_modular.implies_matrix_quadratic_forms_3 (h : F.theta_span_condition_theta_galois_modular Y) (h' : F'.theta_span_condition_theta_galois_modular Y') {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)}
    (u : Y.linear_map_compatibility_dense_set_cover_map Y' U) (u' : Y'.linear_map_compatibility_dense_set_cover_map Y U.symm) : isomorphic_divisor_classes A B := by
  obtain ⟨N, hN, map⟩ := h.1
  obtain ⟨N', hN', map'⟩ := h'.1
  obtain ⟨P, hP⟩ := Y.cover.symm_implies.lift_equiv_from_images
  obtain ⟨P', hP'⟩ := Y'.cover.symm_implies.lift_equiv_from_images
  obtain ⟨T, hT⟩ := u.linear
  have mvpoly_eq_sum_monomials_from_support (z) : ∃ a, N *ᵥ affine_transform Y.cover.Ω a = z := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ z)
    exact ⟨a, by rw [← hP, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]⟩
  have value (a) : toLin' (N' * T * N⁻¹) (N *ᵥ affine_transform Y.cover.Ω a) = N' *ᵥ affine_transform Y'.cover.Ω (U a) := by
    rw [toLin'_apply, ← mulVec_mulVec, inverse_matrix_mul_vec_identity hN, ← mulVec_mulVec, ← hT, LinearEquiv.coe_coe]
  have inj : Function.Injective (toLin' (N' * T * N⁻¹)) := fun z w hz => by
    obtain ⟨a, rfl⟩ := mvpoly_eq_sum_monomials_from_support z
    obtain ⟨b, rfl⟩ := mvpoly_eq_sum_monomials_from_support w
    have := congrArg (N'⁻¹ *ᵥ ·) hz
    simp only [value, inverse_matrix_mul_vec_identity hN', ← hP'] at this
    rw [U.injective (P'.injective this)]
  refine motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3.implies_matrix_quadratic_forms_3 F F' (.ofInjectiveEndo _ inj) (fun z => ?_) fun s Q Q' z w fin hQ hQ' hw => ?_
  · obtain ⟨a, rfl⟩ := mvpoly_eq_sum_monomials_from_support z
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map, ← map']
    exact ⟨fun o => by simpa using u'.kernel _ o, u.kernel a⟩
  · obtain ⟨a, rfl⟩ := mvpoly_eq_sum_monomials_from_support z
    obtain ⟨b, rfl⟩ := mvpoly_eq_sum_monomials_from_support w
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    obtain ⟨σ, hσ⟩ := group_action_lifting.T.over_morphism_nonempty e s.1
    let τ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hσ, s.2 x m]⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map'] at hQ' ⊢
    rw [← map] at hQ hw
    rw [← h'.action_commutes_with_map_matrix_quadratic_forms_3 (σ := τ) hσ, hQ']
    exact u.action τ n a b n₀.ne' (by rw [map_nsmul, ← hQ, ← map_nsmul, hn, map_zero])
      (by rw [← hQ, h.action_commutes_with_map_matrix_quadratic_forms_3 (σ := τ) hσ, hw])

variable {N N' : Matrix (Fin g) (Fin g) ℂ} {T T' : (frobenius_energy_measure g → ℝ) ≃ₗ[ℝ] V (Fin g)} {E E' a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ}
  {U : V (Fin g) →ₗ[ℝ] V (Fin g)}

omit [NumberField K] in
private theorem abelian_variety_multiplicative_structure.periodicity_data.divisibility_integral_coefficient (form : F.periodicity_data Y.cover.Ω N T E)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ affine_transform Y.cover.Ω x)) {x : frobenius_energy_measure g → ℝ} (hx : Y.cover.map (T x) = 0) :
    ∃ c : frobenius_energy_measure g → ℤ, x = fun i => (c i : ℝ) := by
  rw [map, form.linear, F.kernel] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, F.period_complex.2.1 (by simpa using hc)⟩

theorem abelian_variety_multiplicative_structure.theta_span_condition_theta_galois_modular.isomorphism_from_cover_maps_and_forms (h : F.theta_span_condition_theta_galois_modular Y) (h' : F'.theta_span_condition_theta_galois_modular Y') (hN : N.det ≠ 0) (hN' : N'.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ affine_transform Y.cover.Ω x))
    (map' : ∀ x, Y'.cover.map x = F'.exp (N' *ᵥ affine_transform Y'.cover.Ω x)) (form : F.periodicity_data Y.cover.Ω N T E)
    (root_string_dot_product_identity : F'.periodicity_data Y'.cover.Ω N' T' E') (linear : intertwining_matrix F.complex F'.complex a)
    (conjugate : ∀ s, galois_theta_compatibility (F.law s) (F'.law s) a a) (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) :
    Y.linear_map_compatibility_dense_set_cover_map Y' U := by
  have kernel (v) (ratio_le_sum_cross : Y.cover.map v = 0) : Y'.cover.map (U v) = 0 := by
    obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.divisibility_integral_coefficient map ratio_le_sum_cross
    rw [hU, map', root_string_dot_product_identity.linear, F'.kernel]
    exact ⟨a *ᵥ c, congrArg _ (funext fun i => by simp [mulVec, dotProduct])⟩
  refine ⟨?_, kernel, fun σ n v v' n₀ ratio_le_sum_cross hv' => ?_⟩
  · obtain ⟨M, hM⟩ := (equivalence_via_complex_matrix_factorization F.period_complex F'.period_complex).1 linear
    refine ⟨N'⁻¹ * M * N, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, ← mulVec_mulVec, form.linear, mulVec_mulVec _ M, hM, ← inverse_matrix_mul_vec_identity hN' (affine_transform _ _), hU,
      root_string_dot_product_identity.linear, ← mulVec_mulVec _ F'.period]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨φ, -, hφ⟩ := F.torsion_relation_gives_compatible_map F' linear
  have point (c : frobenius_energy_measure g → ℚ) : Y.cover.map (T fun i => c i) = valuation_ring_structure.map A e rfl (F.torsion c) := by
    rw [map, form.linear, F.map_torsion]
    simp
  have point' (c : frobenius_energy_measure g → ℚ) : Y'.cover.map (U (T fun i => c i)) = valuation_ring_structure.map B e rfl (φ (F.torsion c)) := by
    rw [hU, map', root_string_dot_product_identity.linear, hφ, F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨γ, hγ⟩ := lift_ring_aut_to_number_field e σ.1
  let s : stabilizer_of_intermediate_field K := ⟨γ, fun z hz => e.injective ((hγ z).trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
  have hs (z) : σ.1 (e z) = e (s.1 z) := (hγ z).symm
  obtain ⟨x, rfl⟩ := T.surjective v
  rw [← map_nsmul] at ratio_le_sum_cross
  obtain ⟨c, hc⟩ := form.divisibility_integral_coefficient map ratio_le_sum_cross
  lift n to ℕ+ using Nat.pos_of_ne_zero n₀
  obtain rfl : x = fun i => ((c i / n : ℚ) : ℝ) := funext fun i => by
    have := congrFun hc i
    rw [Pi.smul_apply, nsmul_eq_mul] at this
    push_cast
    rw [← this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n₀)]
  choose c' hc' using fun i => ZMod.intCast_surjective (((F.law s).map (· n) *ᵥ fun i => (c i : ZMod n)) i)
  have law := (F.frobenius_action s n c c').2 (funext hc').symm
  rw [point, h.action_commutes_with_map_matrix_quadratic_forms_3 hs, law, ← point, ← sub_eq_zero, ← map_sub] at hv'
  have := kernel _ hv'
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [point', h'.action_commutes_with_map_matrix_quadratic_forms_3 hs, (abelian_variety_multiplicative_structure.torsion_equiv_iff_torsion_agreement hφ hφ s).1 (conjugate s) n c, law, ← point', this]

omit [NumberField K] in
theorem analytic_cover_structure.linear_map_compatibility_dense_set_cover_map.existence_of_scaled_isomorphism (u : Y.linear_map_compatibility_dense_set_cover_map Y' U) (hN : N.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ affine_transform Y.cover.Ω x)) (form : F.periodicity_data Y.cover.Ω N T E)
    (root_string_dot_product_identity : F'.periodicity_data Y'.cover.Ω N' T' E') (hE : polarization_condition_matrix_quadratic_forms_2 F.complex E k) (alt : E'ᵀ = -E')
    (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) {H : ℕ}
    (small : (F.complexᵀ * (H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef) :
    ∃ G, Y.equivariant_ratio_condition Y' (4 ^ H) (Y.unit_graph_submodule Y' U) G := by
  have split : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
      ((4 ^ H - H : ℕ) : ℝ) • E.map (↑) + (H • E - aᵀ * E' * a).map (↑) := by
    ext i j
    rw [Nat.cast_sub (Nat.lt_pow_self (by norm_num)).le]
    simp [-nsmul_eq_mul]
    ring
  obtain ⟨Ω, M, S, sym_implies, hM, second⟩ := F.existence_of_omega_N_T_for_alt_matrix (E := 4 ^ H • E - aᵀ * E' * a)
    (by
      rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hE.alternating, alt, transpose_transpose]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm])
    (by
      rw [split, Matrix.mul_add, Matrix.mul_smul]
      exact (hE.positive.smul (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.lt_pow_self (by norm_num))))).add_posSemidef small)
  refine u.existence_of_G_from_sym_form (W := S.toLinearMap ∘ₗ T.symm.toLinearMap) (T := M⁻¹ * N) sym_implies (fun v => ?_) (fun v ratio_le_sum_cross => ?_)
    fun v w => ?_
  · obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, form.linear, ← second.linear, inverse_matrix_mul_vec_identity hM]
    simp
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.divisibility_integral_coefficient map ratio_le_sum_cross
    simpa using second.integral c
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨y, rfl⟩ := T.surjective w
    have cast : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
        (4 : ℝ) ^ H • E.map (↑) - (a.map (↑))ᵀ * E'.map (↑) * a.map (↑) := by
      ext i j
      simp [mul_apply, -nsmul_eq_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hU, hU, root_string_dot_product_identity.form, second.form, form.form, cast, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (a.map _)ᵀ, vecMul_transpose, smul_eq_mul]
    ring

end matrix_quadratic_forms_2
