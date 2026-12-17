import Proofs.shafarevich_lattice_norm
import Proofs.lattice_cover_lifting
import Proofs.eval_proportionality_doubling
import Proofs.hermitian_theta_galois_cover

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A B : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ}
    {g q k m m' : ℕ} {F : abelian_var_structure A e g}
  {F' : abelian_var_structure B e g} {Y : covering_data_structure_matrix_quadratic_forms g q m (points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)))
    (fixing_subgroup_galois_scheme_definitions (e '' K))}
  {Y' : covering_data_structure_matrix_quadratic_forms g q m' (points_over_algebra B (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))) (fixing_subgroup_galois_scheme_definitions (e '' K))}

omit [NumberField K] in
private theorem abelian_var_structure.theta_system.action_compatible_with_cover_map (h : F.theta_system Y) {σ : fixing_subgroup_galois_scheme_definitions (e '' K)}
    {s : intermediate_field_degree_as_set_function K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) (P : admissible_prime_spectrum A) :
      Y.action σ (points_over_algebra.points_map_galois_scheme_definitions A e rfl P) = points_over_algebra.points_map_galois_scheme_definitions A e rfl (s • P) := by
  refine points_over_algebra.ext ((h.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (spec_map_of_ring_hom_galois_scheme_definitions e) P.to_left_component) =
    CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_galois_scheme_definitions e) (CategoryTheory.CategoryStruct.comp
      (spec_map_of_ring_hom_galois_scheme_definitions (s.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions)) P.to_left_component)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (s.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z =>
    (hs z).symm]

private theorem gl_inverse_mul_vec {N : Matrix (Fin g) (Fin g) ℂ} (hN : N.det ≠ 0) (z : Fin g → ℂ) :
    N⁻¹ *ᵥ N *ᵥ z = z := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hN.isUnit, one_mulVec]

theorem abelian_var_structure.theta_system.isogeny_from_kernel_and_action (h : F.theta_system Y) (h' : F'.theta_system Y')
    {U : phase_space_pair (Fin g) ≃ₗ[ℝ] phase_space_pair (Fin g)}
    (u : Y.linear_map_compatibility_structure Y' U) (u' : Y'.linear_map_compatibility_structure Y U.symm) : isomorphic_modules_with_compatible_map A B := by
  obtain ⟨N, hN, map⟩ := h.1
  obtain ⟨N', hN', map'⟩ := h'.1
  obtain ⟨P, hP⟩ := Y.cover.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨P', hP'⟩ := Y'.cover.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨T, hT⟩ := u.linear
  have surjective_cover (z) : ∃ a, N *ᵥ shifted_momentum Y.cover.Ω a = z := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ z)
    exact ⟨a, by rw [← hP, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]⟩
  have value (a) :
    toLin' (N' * T * N⁻¹) (N *ᵥ shifted_momentum Y.cover.Ω a) = N' *ᵥ shifted_momentum Y'.cover.Ω (U a) := by
    rw [toLin'_apply, ← mulVec_mulVec, gl_inverse_mul_vec hN, ← mulVec_mulVec, ← hT,
      LinearEquiv.coe_coe]
  have inj : Function.Injective (toLin' (N' * T * N⁻¹)) := fun z w hz => by
    obtain ⟨a, rfl⟩ := surjective_cover z
    obtain ⟨b, rfl⟩ := surjective_cover w
    have := congrArg (N'⁻¹ *ᵥ ·) hz
    simp only [value, gl_inverse_mul_vec hN', ← hP'] at this
    rw [U.injective (P'.injective this)]
  refine abelian_variety_isomorphism_criterion.isogeny_from_kernel_and_action F F' (.ofInjectiveEndo _ inj) (fun z =>
    ?_) fun s Q Q' z w fin hQ hQ' hw => ?_
  · obtain ⟨a, rfl⟩ := surjective_cover z
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map, ← map']
    exact ⟨fun o => by simpa using u'.kernel _ o, u.kernel a⟩
  · obtain ⟨a, rfl⟩ := surjective_cover z
    obtain ⟨b, rfl⟩ := surjective_cover w
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    obtain ⟨σ, hσ⟩ := extend_ring_aut_to_complex e s.1
    let τ : fixing_subgroup_galois_scheme_definitions (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hσ, s.2 x m]⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map'] at hQ' ⊢
    rw [← map] at hQ hw
    rw [← h'.action_compatible_with_cover_map (σ := τ) hσ, hQ']
    exact u.action τ n a b n₀.ne' (by rw [map_nsmul, ← hQ, ← map_nsmul, hn, map_zero])
      (by rw [← hQ, h.action_compatible_with_cover_map (σ := τ) hσ, hw])

variable {N N' : Matrix (Fin g) (Fin g) ℂ} {T T' : (frobenius_energy_measure g → ℝ) ≃ₗ[ℝ] phase_space_pair (Fin g)}
    {E E' a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ}
  {U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)}

omit [NumberField K] in
private theorem abelian_var_structure.period_matrix_structure.kernel_is_integral_lattice (form : F.period_matrix_structure Y.cover.Ω N T E)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ shifted_momentum Y.cover.Ω x)) {x : frobenius_energy_measure g →
      ℝ} (hx : Y.cover.map (T x) = 0) :
    ∃ c : frobenius_energy_measure g → ℤ, x = fun i => (c i : ℝ) := by
  rw [map, form.linear, F.kernel] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, F.period_complex.2.1 (by simpa using hc)⟩

theorem abelian_var_structure.theta_system.isomorphism_from_covering_data (h : F.theta_system Y) (h' : F'.theta_system Y') (noetherian_threshold_3 : N.det ≠ 0)
    (hN' : N'.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ shifted_momentum Y.cover.Ω x))
    (map' : ∀ x, Y'.cover.map x = F'.exp (N' *ᵥ shifted_momentum Y'.cover.Ω x))
      (form : F.period_matrix_structure Y.cover.Ω N T E)
    (root_string_dot_product_identity : F'.period_matrix_structure Y'.cover.Ω N' T' E') (linear : intertwining_matrix F.complex F'.complex a)
    (conjugate : ∀ s, conjugation_compatibility_theta_galois_modular (F.law s) (F'.law s) a a) (hU : ∀ x,
      U (T x) = T' (a.map (↑) *ᵥ x)) :
    Y.linear_map_compatibility_structure Y' U := by
  have kernel (v) (boolean_component_weight : Y.cover.map v = 0) : Y'.cover.map (U v) = 0 := by
    obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.kernel_is_integral_lattice map boolean_component_weight
    rw [hU, map', root_string_dot_product_identity.linear, F'.kernel]
    exact ⟨a *ᵥ c, congrArg _ (funext fun i => by simp [mulVec, dotProduct])⟩
  refine ⟨?_, kernel, fun σ n v v' n₀ boolean_component_weight hv' => ?_⟩
  · obtain ⟨M, hM⟩ := (equivalence_via_complex_matrix F.period_complex F'.period_complex).1 linear
    refine ⟨N'⁻¹ * M * N, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, ← mulVec_mulVec, form.linear, mulVec_mulVec _ M, hM,
      ← gl_inverse_mul_vec hN' (shifted_momentum _ _), hU,
      root_string_dot_product_identity.linear, ← mulVec_mulVec _ F'.period]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨φ, -, hφ⟩ := F.torsion_relation_gives_compatible_map F' linear
  have point (c : frobenius_energy_measure g → ℚ) :
    Y.cover.map (T fun i => c i) = points_over_algebra.points_map_galois_scheme_definitions A e rfl (F.torsion c) := by
    rw [map, form.linear, F.map_torsion]
    simp
  have point' (c : frobenius_energy_measure g → ℚ) :
    Y'.cover.map (U (T fun i => c i)) = points_over_algebra.points_map_galois_scheme_definitions B e rfl (φ (F.torsion c)) := by
    rw [hU, map', root_string_dot_product_identity.linear, hφ, F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨γ, hγ⟩ := lift_ring_automorphism_through_embedding e σ.1
  let s : intermediate_field_degree_as_set_function K := ⟨γ, fun z hz => e.injective ((hγ z).trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
  have hs (z) : σ.1 (e z) = e (s.1 z) := (hγ z).symm
  obtain ⟨x, rfl⟩ := T.surjective v
  rw [← map_nsmul] at boolean_component_weight
  obtain ⟨c, hc⟩ := form.kernel_is_integral_lattice map boolean_component_weight
  lift n to ℕ+ using Nat.pos_of_ne_zero n₀
  obtain rfl : x = fun i => ((c i / n : ℚ) : ℝ) := funext fun i => by
    have := congrFun hc i
    rw [Pi.smul_apply, nsmul_eq_mul] at this
    push_cast
    rw [← this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n₀)]
  choose c' hc' using fun i => ZMod.intCast_surjective (((F.law s).map (· n) *ᵥ fun i =>
    (c i : ZMod n)) i)
  have law := (F.frobenius_action s n c c').2 (funext hc').symm
  rw [point, h.action_compatible_with_cover_map hs, law, ← point, ← sub_eq_zero, ← map_sub] at hv'
  have := kernel _ hv'
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [point', h'.action_compatible_with_cover_map hs, (abelian_var_structure.law_equivalence_via_torsion_action hφ hφ s).1 (conjugate s) n c, law,
    ← point', this]

omit [NumberField K] in
theorem covering_data_structure_matrix_quadratic_forms.linear_map_compatibility_structure.scaled_quasi_isometry_existence (u : Y.linear_map_compatibility_structure Y' U) (noetherian_threshold_3 : N.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ shifted_momentum Y.cover.Ω x))
      (form : F.period_matrix_structure Y.cover.Ω N T E)
    (root_string_dot_product_identity : F'.period_matrix_structure Y'.cover.Ω N' T' E') (hE : polarization_condition_matrix_quadratic_forms_2 F.complex E k) (alt : E'ᵀ = -E')
    (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) {H : ℕ}
    (small : (F.complexᵀ * (H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef) :
    ∃ G, Y.homogeneous_polynomial_relation Y' (4 ^ H) (Y.unit_graph_submodule Y' U) G := by
  have split : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
      ((4 ^ H - H : ℕ) : ℝ) • E.map (↑) + (H • E - aᵀ * E' * a).map (↑) := by
    ext i j
    rw [Nat.cast_sub (Nat.lt_pow_self (by norm_num)).le]
    simp [-nsmul_eq_mul]
    ring
  obtain ⟨Ω, M, S, sym_implies, hM, second⟩ := F.antisym_posdef_implies (E := 4 ^ H • E - aᵀ * E' * a)
    (by
      rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hE.alternating, alt,
        transpose_transpose]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm])
    (by
      rw [split, Matrix.mul_add, Matrix.mul_smul]
      exact (hE.positive.smul (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.lt_pow_self (by
        norm_num))))).add_posSemidef small)
  refine u.theta_cover_construction (W := S.toLinearMap ∘ₗ T.symm.toLinearMap) (T := M⁻¹ * N) sym_implies (fun v =>
    ?_) (fun v boolean_component_weight => ?_)
    fun v w => ?_
  · obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, form.linear, ← second.linear, gl_inverse_mul_vec hM]
    simp
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.kernel_is_integral_lattice map boolean_component_weight
    simpa using second.integral c
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨y, rfl⟩ := T.surjective w
    have cast : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
        (4 : ℝ) ^ H • E.map (↑) - (a.map (↑))ᵀ * E'.map (↑) * a.map (↑) := by
      ext i j
      simp [mul_apply, -nsmul_eq_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hU, hU, root_string_dot_product_identity.form, second.form, form.form, cast, sub_mulVec, dotProduct_sub, smul_mulVec,
      dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (a.map _)ᵀ, vecMul_transpose,
        smul_eq_mul]
    ring

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open Matrix

theorem construction_data_structure_matrix_quadratic_forms.character_origin_condition.isogeny_from_kernel_and_action {K : intermediate_field_Q_galois_scheme_definitions} {g k m : ℕ} {c : construction_data_structure_matrix_quadratic_forms g k m}
    {A B : proper_integral_group_obj K}
    (h : c.character_origin_condition A) (h' : c.character_origin_condition B) : isomorphic_modules_with_compatible_map A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  chart_equivalence_implies_module_isomorphism a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem main_implication_2 : main_implication_statement_matrix_quadratic_forms := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' setoid_ker_on_subset h_setoid_ker a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := setoid_ker_on_subset.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.exists_system_with_same_data setoid_ker_on_subset he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.exists_system_with_same_data h_setoid_ker he
  obtain ⟨U, u, u'⟩ := (link.product_density_from_components v setoid_ker_on_subset.dvd t t').lift_equiv_from_images (by
    convert link.symm.product_density_from_components v' setoid_ker_on_subset.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ =>
      ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.membership_sub_abelian_group (s.isogeny_from_kernel_and_action s' u u')).membership_sub_abelian_group (a.isogeny_from_kernel_and_action a₀)).isogeny_from_kernel_and_action b

theorem bounded_comparison_property.condition_implies_4pow_variant {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : bounded_comparison_property β H) :
    conditional_paired_set_existence β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg abbrev_polynomial_in_X hg good v v' setoid_ker_on_subset h_setoid_ker a b iso
  obtain ⟨e, -, -, he, -⟩ := setoid_ker_on_subset.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.exists_system_with_same_data setoid_ker_on_subset he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.exists_system_with_same_data h_setoid_ker he
  obtain ⟨χ, hχ⟩ := exists_character_with_property_matrix_quadratic_forms K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.exp_map_implies_T_E_existence Y.cover hN map
  obtain ⟨T', E', root_string_dot_product_identity, h_k_exists⟩ := F'.exp_map_implies_T_E_existence Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, valuation_bound_via_invertible_matrix⟩ :=
    h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), abbrev_polynomial_in_X⟩ (fun w D lt =>
      (a₀.isogeny_from_kernel_and_action a).shafarevich_isomorphism_invariance (good.2 w D lt)) B₀ F' χ E E' hχ hE h_k_exists
    (s.law_character_compatibility map form hχ) (s'.law_character_compatibility map' root_string_dot_product_identity hχ)
    (((b.membership_sub_abelian_group iso).membership_sub_abelian_group (a₀.isogeny_from_kernel_and_action a)).isogeny_from_kernel_and_action b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) S}
    (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p,
      ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.isomorphism_from_covering_data s' hN hN' map map' form root_string_dot_product_identity linear conjugate hU
  have u' := s'.isomorphism_from_covering_data s hN' hN map' map root_string_dot_product_identity form (swap linear) (fun γ =>
    (swap (conjugate γ).symm).symm) hU'
  refine construction_data_structure_matrix_quadratic_forms.bidirectional_cover_equiv v v' (((dvd_mul_right q q).mul_right _).trans setoid_ker_on_subset.dvd) t t' u
    u'
    (u.scaled_quasi_isometry_existence hN map form root_string_dot_product_identity hE h_k_exists.alternating hU small)
    (u'.scaled_quasi_isometry_existence hN' map' root_string_dot_product_identity form h_k_exists hE.alternating hU' ?_)
  convert valuation_bound_via_invertible_matrix.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear,
    transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul,
      Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end matrix_quadratic_forms

end
