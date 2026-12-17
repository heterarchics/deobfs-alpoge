import Proofs.galois_descent_criterion
import Proofs.galois_torsion_triviality
import Proofs.paired_set_isogeny

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : covering_data_structure_matrix_quadratic_forms g q m C Γ} {Y' : covering_data_structure_matrix_quadratic_forms g q m' C' Γ}

noncomputable def abelian_data.trivial_action_construction {Ω : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω) (q₀ : q ≠ 0)
    (j : phase_space_pair (Fin g) →+ C)
    (surjective_cover : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l,
      a = cast_integer_to_real_pair l) (exponent : ∀ l, j (q • cast_integer_to_real_pair l) = 0) :
    abelian_data g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  symmetric_implies := h
  ne_zero := q₀
  surjective := surjective_cover
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨gauss_sum_shifted Ω, h.theta_analytic_one, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • cast_integer_to_real_pair l = cast_integer_to_real_pair (16 • l) from (map_nsmul (pair_to_module_homomorphism g) 16 l).symm]
      refine (h.theta_shift_sign _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem proportional_iff_cross_product_zero {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem homogeneous_eval_scaling_matrix_quadratic_forms_3 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ)
    (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem coefficient_function_to_homogeneous_polynomial (w : (Fin d → Fin m) → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ =>
    IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _,
      fun x => by simp⟩

theorem derivation_linear_combination {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) :
    ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := homogeneous_vanishing_height.homogeneous_polynomial_coefficient_expansion _ Q h
  exact ⟨w, fun x => by simp⟩

theorem nonvanishing_of_nonzero_param (k₀ : k ≠ 0) : scaled_tower_exponent_bound g k ≠ 0 := by
  unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
  positivity

namespace covering_data_structure_matrix_quadratic_forms

theorem coordinate_nonzero (a : phase_space_pair (Fin g)) : Y.psi_eval_dense_set_cover_map a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.span_implies_invariant.existence_of_independence_data
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem cover_map_equality_characterization {a b : phase_space_pair (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.psi_eval_dense_set_cover_map a i = c * Y.psi_eval_dense_set_cover_map b i := by
  obtain ⟨f, Λ, h⟩ := Y.span_implies_invariant.existence_of_independence_data
  obtain ⟨P, hP⟩ := Y.cover.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i =>
    ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem action_cover_map_characterization {σ : Γ} {a b : phase_space_pair (Fin g)} :
    Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.psi_eval_dense_set_cover_map a i) = c * Y.psi_eval_dense_set_cover_map b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => coordinate_nonzero a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (cover_map_equality_characterization.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def scaled_lattice_element (l : indexed_function_space g k) : phase_space_pair (Fin g) :=
  (16 : ℝ)⁻¹ • scaled_lattice_vector_matrix_quadratic_forms_3 (scaled_tower_exponent_bound g k) (pair_nat_to_int_cast l)

theorem embedding_compatibility_dense_set_cover_map.psi_eval_dense_set_cover_map {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {c : construction_data_structure_matrix_quadratic_forms g k m} (h : Y.embedding_compatibility_dense_set_cover_map e c) (l i) :
    Y.psi_eval_dense_set_cover_map (scaled_lattice_element l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (smul_inv_smul_cancel_matrix_quadratic_forms_2 (n := 16) (by decide) _)).trans (h i l)

theorem cover_map_congruence_reduction (k₀ : k ≠ 0) (hq : q ∣ k) {l : indexed_function_space g k} {x t}
    (h : pair_nat_to_int_cast l = x + (16 * k * scaled_tower_exponent_bound g k) • t) :
    Y.cover.map (scaled_lattice_element l) = Y.cover.map (((16 * scaled_tower_exponent_bound g k : ℕ) : ℝ)⁻¹ • cast_integer_to_real_pair
      x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (scaled_tower_exponent_bound g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (nonvanishing_of_nonzero_param k₀)
  have e : scaled_lattice_element l = ((16 * scaled_tower_exponent_bound g (q * r) : ℕ) : ℝ)⁻¹ • cast_integer_to_real_pair x +
    r • q • cast_integer_to_real_pair t := by
    rw [scaled_lattice_element, scaled_lattice_vector_matrix_quadratic_forms_3, h, lattice_map_additive_gaussian_sum_identities,
      show cast_integer_to_real_pair (_ • t) = _ • cast_integer_to_real_pair t from map_nsmul (pair_to_module_homomorphism g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem existence_of_cover_preimage (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * scaled_tower_exponent_bound g k) • P = 0) :
    ∃ l : indexed_function_space g k, Y.cover.map (scaled_lattice_element l) = P := by
  have M₀ := nonvanishing_of_nonzero_param (g := g) k₀
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := shift_decomposition_mod_m (m := 16 * k * scaled_tower_exponent_bound g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show pair_nat_to_int_cast (0 : indexed_function_space g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (cover_map_congruence_reduction k₀ hq (x := x) (t := -t) (by
    rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end covering_data_structure_matrix_quadratic_forms

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_evaluation_ideal_2 multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

open CategoryTheory in
private theorem galois_action_on_module_endomorphism {K : intermediate_field_Q_galois_scheme_definitions} (A : proper_integral_group_obj K) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) :
    ∃ φ : fixing_subgroup_galois_scheme_definitions (e '' K) →* Module.End ℤ (points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))),
      ∀ σ P, (φ σ P).to_left_component = spec_map_of_ring_hom_galois_scheme_definitions (σ.1 : ℂ →+* ℂ) ≫ P.to_left_component :=
  ⟨{ toFun σ :=
    (points_over_algebra.points_map_galois_scheme_definitions A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z =>
    σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => additive_monoid_hom_to_obj.ext (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (by
       change spec_map_of_ring_hom_etale_derivations_galois_spectrum (RingHom.id ℂ) ≫ P.to_left_component = _
       simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => additive_monoid_hom_to_obj.ext (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (by
       change spec_map_of_ring_hom_etale_derivations_galois_spectrum ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.to_left_component =
         spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (τ.1 : ℂ →+* ℂ) ≫ P.to_left_component
       simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem exponential_function_characterization (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ}
    {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : analytic_theta_conditions e Λ f) (upper_range_set_is_closed : ∀ σ : fixing_subgroup_galois_scheme_definitions
      (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : proper_integral_group_obj K) (F : abelian_var_structure A e g) (c : chart_data_matrix_quadratic_forms A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, lifts_to_algebra_hom e y (f z) → ∃ P,
        points_over_algebra.points_map_galois_scheme_definitions A e rfl P = F.exp (T z)) ∧
        (∀ (P : admissible_prime_spectrum A) y z, points_over_algebra.points_map_galois_scheme_definitions A e rfl P = F.exp (T z) →
          (c.lifts_to_affine P.to_left_component y ↔ lifts_to_algebra_hom e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z',
          (F.exp (T z')).to_left_component = spec_map_of_ring_hom_galois_scheme_definitions σ ≫ (F.exp (T z)).to_left_component →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.main_existence_with_galois_condition K fun σ hσ => by
    let τ : fixing_subgroup_galois_scheme_definitions (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine additive_homomorphism_existence tor (upper_range_set_is_closed τ).2 (fun w => ?_) (upper_range_set_is_closed τ).1
    obtain ⟨z, a, q⟩ := (upper_range_set_is_closed τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (ring_aut_scalar_nonzero tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : topological_krull_dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_equals_index_count tor).trans (by simp)
  obtain ⟨F⟩ := ((main_conjecture_statement_matrix_quadratic_forms_7 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.continuous_equiv_from_sections tor (w := F.exp) ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.choose_integral_root, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.membership_iff_scalar_condition z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).chart_data_scalar_equiv.1 (affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.pair_growth_function c (algebraMap K algebraic_closure_Q_galois_scheme_definitions) e (P := (u z).to_monoid_hom)
      ((hu.co z).chart_data_scalar_equiv.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      evaluation_map_injective_galois_evaluation_ideal B e ((additive_monoid_hom_to_obj.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.map c σ (hu.co z)
    obtain ⟨a, ha⟩ :=
      (hu.co z').chart_data_scalar_equiv.1 (show c.G_property_transference_main_8 (u z').to_left_component _ from (congrArg
      (c.G_property_transference_main_8 · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem construction_data_structure_matrix_quadratic_forms.good_hypotheses.exists_system_with_same_data {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {g k m n q R : ℕ}
    {c : construction_data_structure_matrix_quadratic_forms g k m} {ζ : algebraic_closure_Q_galois_scheme_definitions}
    (v : c.good_hypotheses K n) (setoid_ker_on_subset : c.approximation_conditions_one_point_action_gl_transform ζ q R) {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ}
      (he : e ζ = complex_exponential_factor (1 / (scaled_tower_exponent_bound g k : ℂ) ^ 2)) :
    ∃ (A : proper_integral_group_obj K) (F : abelian_var_structure A e g) (Y : covering_data_structure_matrix_quadratic_forms g q m _ _),
      c.character_origin_condition A ∧ F.theta_system Y ∧ Y.embedding_compatibility_dense_set_cover_map e c := by
  have k₀ := v.ne_zero
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  obtain ⟨Ω, κ, sym_implies, infinite_place_coefficient_data, table⟩ :=
    setoid_ker_on_subset.table.lattice_basis_decomposition M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : scaled_lattice_vector_matrix_quadratic_forms_3 (scaled_tower_exponent_bound g k)
    (pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k))) = 0 :=
    (congrArg _ embedding_of_zero_is_zero).trans (smul_zero _)
  have hy (b) : matrix_quadratic_forms.eval_quadratic_form_on_lattice 8 Ω b = κ * e (c.eval_quadratic_form_on_lattice b) := by
    obtain ⟨b', q⟩ := lift_lattice_element_by_scaling (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, equals_matrix_quadratic_forms sym_implies, gauss_kernel_twist, bilinear_form_zero_right_gaussian_sum_identities,
      zero_add, canonical_rep_formula b', q,
      show cast_integer_to_real_pair ((2 * k) • pair_nat_to_int_cast b) = (2 * k) • cast_integer_to_real_pair
        (pair_nat_to_int_cast b) from map_nsmul (pair_to_module_homomorphism g) _ _, matrix_quadratic_forms.eval_quadratic_form_on_lattice,
        canonical_rep_formula]
    simp only [Complex.ofReal_zero, mul_zero, complex_exp_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotient_module_structure sym_implies k₀ (L := c.closure_subgroup_def) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.existence_of_algebraic_interpolating_functions infinite_place_coefficient_data M₀ (dvd_mul_right _ _) (fun b => by
    rw [show matrix_quadratic_forms.eval_quadratic_form_on_lattice 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinite_place_coefficient_data]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.y_bound_implies_integral.trans (by
      simp only [c.kernel_membership_equivalence k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.existence_of_independence_data
  have cone := @h.characterization_of_proportional_solutions _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := sym_implies.hermitian_positive_definite_diagonalization
  have indicator_prop_linear_zero : lifts_to_algebra_hom e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : fixing_subgroup_galois_scheme_definitions (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, is_isometric_embedding_convex_comb, coord, conj⟩ := exponential_function_characterization K tor
    fun σ => ⟨indicator_prop_linear_zero.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.bounded_degree_polynomial_representation_height_integrality_etale_results.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.bounded_degree_polynomial_representation_height_integrality_etale_results.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have surjective_cover : Function.Surjective j := F.schematization_data.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans setoid_ker_on_subset.dvd
  have exponent (l) : j (q • cast_integer_to_real_pair l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := shift_decomposition_mod_m (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) k) = 0 from rfl, zero_add, zero_add,
      natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, setoid_ker_on_subset.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (pair_to_module_homomorphism g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := abelian_data.trivial_action_construction sym_implies (left_ne_zero_of_mul (hr ▸ k₀)) j surjective_cover (fun a ha =>
    X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.is_theta_function G ↔ X.is_theta_function G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := galois_action_on_module_endomorphism A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i =>
    (theta.2 (s.isTheta i)).symmetry_of_relation_under_sigma σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.y_bound_implies_integral)
      (span_membership_property_holds _ _ _ _ X _ (theta.1 (abelian_data.eisenstein_is_modular b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 indicator_prop_linear_zero, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ :=
      conj σ.1 (P a) (P a') ((congrArg points_over_algebra.to_left_component q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (shifted_momentum Ω a) = _ from hb, show f (shifted_momentum Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have triple_from_pair (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.triple_from_pair, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := surjective_cover (points_over_algebra.points_map_galois_scheme_definitions A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (triple_from_pair y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (triple_from_pair y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : lifts_to_algebra_hom e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (is_isometric_embedding_convex_comb _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end matrix_quadratic_forms

end
