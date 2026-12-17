import Proofs.discriminant_log_bound
import Proofs.theta_function_system
import Proofs.hecke_character_lattice_forms
import Proofs.bounded_height_integer

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ}

open CategoryTheory in
theorem module_endomorphism_existence [NumberField K] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
    {j : phase_space_pair (Fin g) →+ hensel_lift_transcendence.abelian_variety_eval A e} (t : hensel_lift_transcendence.is_good_matrix_data A Ω j) :
    ∃ φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K) →* Module.End ℤ (hensel_lift_transcendence.abelian_variety_eval A e),
      galois_equivariance_lattice.motive_structure Ω j φ ∧
      (∀ σ P, (φ σ P).to_left_component = spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.1 : ℂ →+* ℂ) ≫ P.to_left_component) ∧
        ∀ (σ : RingAut ℂ) (γ : field_fixing_subgroup K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → galois_equivariance_lattice.galois_compatible_bilinear_form j φ B σ →
          compatibility_condition_matrix_quadratic_forms j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := additive_monoid_hom_to_obj.pair_data_map A (i := algebraMap K alg_closure_Q) e rfl
  have inj : Function.Injective io := base_change_map_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : hensel_lift_transcendence.abelian_variety_eval A e} (q : n • y = 0) : ∃ P, io P = y :=
    torsion_element_lifts_etale_derivations_galois_spectrum
      (conclusion_from_main_torsion_cardinality torsion_surjective_and_cardinality) rfl z q
  have fx (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K) →* Module.End ℤ (hensel_lift_transcendence.abelian_variety_eval A e) :=
    { toFun σ := (hensel_lift_transcendence.galois_twist_eval A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => additive_monoid_hom_to_obj.ext (by
        change spec_map_of_ring_hom_etale_derivations_galois_spectrum (RingHom.id ℂ) ≫ P.to_left_component = _
        simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum])
      map_mul' σ τ := LinearMap.ext fun P => additive_monoid_hom_to_obj.ext (by
        change spec_map_of_ring_hom_etale_derivations_galois_spectrum ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.to_left_component =
          spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (τ.1 : ℂ →+* ℂ) ≫ P.to_left_component
        simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum]) }
  have product_gaussian_measure (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) (ν : field_fixing_subgroup K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := additive_monoid_hom_to_obj.ext (by
    change spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum e ≫ _ =
      spec_map_of_ring_hom_etale_derivations_galois_spectrum e ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (ν.1 : alg_closure_Q →+* alg_closure_Q) ≫ _
    rw [← Category.assoc, ← Category.assoc, spec_map_comp_etale_derivations_galois_spectrum, spec_map_comp_etale_derivations_galois_spectrum]
    congr 2
    exact RingHom.ext q)
  have ga : galois_equivariance_lattice.motive_structure Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := finite_stabilizer_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := automorphism_descends_to_subfield e (fx σ)
      rw [product_gaussian_measure σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.ring_aut_action_preserves_structure (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have teichmuller_rep_eval : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by
        rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨galois_equivariance_lattice.fixes_image_implies_in_group teichmuller_rep_eval, by
        rw [← ha, ← ha']; exact product_gaussian_measure _ γ hσ P⟩ ⟨galois_equivariance_lattice.fixes_image_implies_in_group teichmuller_rep_eval, by
          rw [← hb, ← hb']; exact product_gaussian_measure _ γ hσ Q⟩

theorem matrix_scalar_multiple_identity_matrix_quadratic_forms_3 {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ modular_ring_type} {c : modular_ring_type}
    {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : modular_polarization_relation r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ,
      R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine modular_ring_type.map_injective_hahn_series_coefficients_and_embeddings (((isUnit_transpose _).2 hr).mul_left_cancel
    (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → modular_ring_type) = 16 • E.map (↑) from map_nsmul
    (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem arithmetic_transform_existence {A : proper_integral_group_obj K} {F : abelian_var_structure A e g} {χ E}
    (hχ : is_Hecke_character χ)
    (inv : ∀ s, modular_polarization_relation (F.law s) (χ s) E E) {j : phase_space_pair (Fin g) →+ hensel_lift_transcendence.abelian_variety_eval
      (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e} {φ} (ga : galois_equivariance_lattice.motive_structure Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : field_fixing_subgroup K) B, (∀ z, σ (e z) = e (γ.1 z)) →
      galois_equivariance_lattice.galois_compatible_bilinear_form j φ B σ →
      compatibility_condition_matrix_quadratic_forms j γ σ fun a b => B a b) {T : (frobenius_energy_measure g → ℝ) →ₗ[ℝ] phase_space_pair (Fin g)}
        (surjective_cover : Function.Surjective T)
    (h_j_not_mem_t : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : frobenius_energy_measure g → ℤ,
      j (T fun i => m i) = 0)
    (hsym : ∀ x y, symplectic_form_gaussian_sum_identities (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) :
    ∃ G, oscillatory_integrand_class Ω 1 G ∧ (∀ l, j l = 0 → gauss_kernel_twist 1 (16 • l) G = G) ∧ ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 →
        φ σ (j a) = j (U a) ∧
        σ.1 (gauss_sum_shifted Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a b)) = complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities
            (U a) (U b)) := by
  have teichmuller_rep_eval : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := automorphism_descends_to_subfield e teichmuller_rep_eval
  obtain ⟨B, G, int, V_smoothness_transfer, law⟩ := galois_equivariance_lattice.main_construction_theorem_galois_equivariance_lattice ga teichmuller_rep_eval
  have pair := key σ.1 s B hσ (galois_equivariance_lattice.existence_of_bilinear_form_under_conditions teichmuller_rep_eval int fun n n0 =>
    (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_,
      toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : frobenius_energy_measure g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have T_r_determine_point : of D = 16 • E := matrix_scalar_multiple_identity_matrix_quadratic_forms_3 ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (matrix_congruence_existence (s := ⟨s.1, s.2⟩) hχ hσ h_j_not_mem_t hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * symplectic_form_gaussian_sum_identities a b := by
    obtain ⟨x, rfl⟩ := surjective_cover a
    obtain ⟨y, rfl⟩ := surjective_cover b
    rw [hD, hsym, T_r_determine_point, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (V_smoothness_transfer eq).1, (V_smoothness_transfer eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem abelian_var_structure.surjective_onto_interval [NumberField K] {A : proper_integral_group_obj K} (F : abelian_var_structure A e g)
    {χ E k}
    (hχ : is_Hecke_character χ) (hE : polarization_condition_matrix_quadratic_forms_2 F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, modular_polarization_relation (F.law s) (χ s) E E) : ∃ X : abelian_data g k _ _, F.degree_d_covering X := by
  obtain ⟨Ω, N, C, sym_implies, hN, hP, hC⟩ := decompose_matrix_via_polarization F.period_complex hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) (R : Type) [CommRing R] :
    (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have f_z : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := sym_implies.hermitian_positive_definite_diagonalization
  let T : (frobenius_energy_measure g → ℝ) →ₗ[ℝ] phase_space_pair (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ shifted_momentum Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, shifted_momentum]
    congr 3 <;> exact funext fun i => by simp [T, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct]
  have h_det_bound_2 (m : frobenius_energy_measure g → ℤ) :
    T (fun i => m i) = cast_integer_to_real_pair ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, cast_integer_to_real_pair, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : phase_space_pair (Fin g) →+ hensel_lift_transcendence.abelian_variety_eval (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ shifted_momentum Ω a) := by rw [← hper]; rfl
  have h_j_not_mem_t (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : frobenius_energy_measure g → ℤ) : j (T fun i => m i) = 0 := (h_j_not_mem_t _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : hensel_lift_transcendence.is_good_matrix_data (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) Ω j := ⟨F.dim_eq, sym_implies, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact lattice_membership_characterization_differentiable_lattice_structure.2 ⟨_, (P.injective (by
        rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_det_bound_2 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 f_z, fun l hl => by
      obtain ⟨l, rfl⟩ := lattice_membership_characterization_differentiable_lattice_structure.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_det_bound_2, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        show cast_integer_to_real_pair _ = C.det • cast_integer_to_real_pair l by
        ext <;> simp [cast_integer_to_real_pair], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩, hN, hj⟩
  have hsym (x y) : symplectic_form_gaussian_sum_identities (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [T, symplectic_form_gaussian_sum_identities, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have surjective_cover : Function.Surjective T :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 f_z)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := module_endomorphism_existence t
  have exp (l) : j (k • cast_integer_to_real_pair l) = 0 := by
    obtain ⟨E', h_k_exists⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero f_z).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, h_k_exists, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [h_det_bound_2, mulVec_mulVec, q, smul_mulVec, one_mulVec,
      show cast_integer_to_real_pair _ = k • cast_integer_to_real_pair l by ext <;> simp [cast_integer_to_real_pair]] at this
  have height_with_iff := arithmetic_transform_existence hχ inv ga key surjective_cover h_j_not_mem_t zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, sym_implies, k₀, t.surjective, fun a z => lattice_membership_characterization_differentiable_lattice_structure.1 (t.ker.1 z), exp,
    height_with_iff⟩, ⟨N, hN, hj⟩, mor⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.algebraic_height_bounds_2
    multivariate_polynomial_homogeneous.gaussian_sum_identities multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open Matrix Module NumberField Height

theorem bounded_orbit_fixed_element_exists {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ}
    (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, bounded_log_height (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x,
        σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := integral_generator_with_bounded_conjugates hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl,
    (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((bounded_height_framework.height_bounds_product_formula.height_le_log_bound_height_bounds_product_formula int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_,
      fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem lift_ring_automorphism_through_embedding (e : alg_closure_Q →+* ℂ) (σ : RingAut ℂ) :
    ∃ γ : RingAut alg_closure_Q, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ alg_closure_Q := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ alg_closure_Q := IsAlgClosure.normal ℚ alg_closure_Q
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal alg_closure_Q).toRingEquiv, τ.restrictNormal_commutes alg_closure_Q⟩

variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_obj K} {e : alg_closure_Q →+* ℂ} {g k N M : ℕ}

theorem abelian_var_structure.ultraproduct_geodesic_existence (F : abelian_var_structure A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : admissible_prime_spectrum A, N • P = 0 ∧ points_over_algebra.pair_data_map A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.schematization_data.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_,
    (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.frobenius_action 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : frobenius_energy_measure g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem abelian_var_structure.existence_bounded_field_with_action_property [NumberField K] (F : abelian_var_structure A e g) {X : abelian_data g k _ _}
    (c : F.degree_d_covering X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), n < E.p → torsion_fixed_by_automorphism A w) :
    ∃ (L : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (discriminant_bound_number_field.discriminant_log_bound_coefficient D * (n * n.factorial + n + 1)) ∧
        ∀ σ : fixing_subgroup_galois_scheme_definitions (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := torsion_kernel_finite torsion_surjective_and_cardinality
    (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) N₀
  obtain ⟨L, _, -, deg, fix⟩ :=
    discriminant_bound_number_field.galois_fixed_field_existence_discriminant_bound_number_field (DistribMulAction.toAddMonoidEnd (field_fixing_subgroup K)
    (height_one_spectrum_adic (hensel_lift_transcendence.extract_abelian_variety_from_morphism A))) fin
    ((torsion_surjective_and_cardinality _ (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) _ N₀).2.le.trans
      (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (finite_set_stabilizer fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := existence_bounded_place_set K n
  refine ⟨L, ‹_›, deg, bound_integer_abs_via_log_inequality hK size (log_discriminant_upper_bound_discriminant_bound_number_field deg S fun w hw hf γ i =>
    (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.ultraproduct_geodesic_existence N₀ hy
  obtain ⟨γ, hγ⟩ := lift_ring_automorphism_through_embedding e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : intermediate_field_degree_as_set_function K) • P =
    P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine points_over_algebra.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (spec_map_of_ring_hom_galois_scheme_definitions e) P.to_left_component) =
    CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_galois_scheme_definitions e)
      (CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_galois_scheme_definitions (γ : alg_closure_Q →+* alg_closure_Q))
        P.to_left_component)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : alg_closure_Q →+* alg_closure_Q) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem abelian_data.torsion_value_decomposition {C : Type} [AddCommGroup C] {Γ} (X : abelian_data g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.torsion_theta_value b x = 0 ∨ ∃ (n : ℤ) (r : pair_of_fin_functions (Fin g) M),
      X.torsion_theta_value b x = complex_exponential_factor (1 / M ^ 2) ^ n * eval_quadratic_form_on_lattice M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = local_contribution_at_prime M l := by
    rw [local_contribution_at_prime, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold abelian_data.torsion_theta_value
  split_ifs
  · exact .inr (equals_matrix_quadratic_forms X.symmetric_implies _ b ▸ theta_level_divisibility X.symmetric_implies M₀ d l b)
  · exact .inl rfl

theorem abelian_data.height_bound_via_automorphic_form {C : Type} [AddCommGroup C] {Γ} (X : abelian_data g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : height_data_structure_matrix_quadratic_forms g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (eval_quadratic_form_on_lattice M X.Ω b₀)⁻¹ * X.torsion_theta_value a x = z.i y ∧
      logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  rw [eq] at hκ
  rcases X.torsion_value_decomposition M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← exp_int_mul_2,
      periodic_mod_two (t := 0) 1 (by push_cast; field_simp; ring), complex_exp_zero])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ infinite_place_coefficient_data, mul_left_comm,
      inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (ratio_mulHeight_bound _ _ _)

theorem abelian_data.algebraicity_of_normalized_torsion_value {C : Type} [AddCommGroup C] {Γ} (X : abelian_data g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {c ε θ} (half_dim_intersection : embedding_compatibility_gaussian_sum_identities e X.Ω c ε θ) {b₀} (n₀ : eval_quadratic_form_on_lattice M X.Ω b₀ ≠ 0) (a) {m : ℕ}
      (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((eval_quadratic_form_on_lattice M X.Ω b₀)⁻¹ • X.torsion_theta_value a) x) := by
  have alg (y : alg_closure_Q) : IsAlgebraic ℚ (e y) :=
    ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have coefficient_true_branch (j : ℕ) (r : pair_of_fin_functions (Fin g) j) : eval_quadratic_form_on_lattice j X.Ω r = c * e (θ (scale_lattice_point_rat r)) :=
    .trans (congrArg (gauss_sum_shifted X.Ω) (by
      ext <;> simp [scale_lattice_point, cast_rat_to_real_pair,
        scale_lattice_point_rat])) (half_dim_intersection.coefficient_true_branch (scale_lattice_point_rat r))
  have root (j : ℕ) : complex_exponential_factor (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) :=
    ((half_dim_intersection.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.torsion_value_decomposition (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [coefficient_true_branch] at n₀
  rw [v, coefficient_true_branch M, coefficient_true_branch (M * m), root, mul_left_comm, inv_mul_eq_div,
    mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

end matrix_quadratic_forms

end
