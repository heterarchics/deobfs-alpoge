import Proofs.root_of_unity_integral_matrix
import Proofs.theta_galois_modular_compatibility

namespace matrix_quadratic_forms

open Matrix galois_stabilizer_arithmetic group_action_lifting group_action_lifting.T vanishing_ideal_cone_geometry ring_automorphism_lifting.K sigma_decomposition_and_lattice sigma_decomposition_and_lattice.J sigma_decomposition_and_lattice.J.galois_orbit_integer_forms lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion
open polarization_lattice_span (prod_basis_fun_def generator_in_span_polarization_lattice_span scaled_symmetric_bilinear_form)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}

open CategoryTheory in
theorem existence_of_compatible_homomorphism [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e} (t : periodicity_data_structure A Ω j) :
    ∃ φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ (low_rank_decomposition_circuit_complexity_encoding_3 A e), J.galois_module_structure_galois_lattice_decomposition Ω j φ ∧
      (∀ σ P, (φ σ P).additive_spec_hom_left_component = kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component) ∧ ∀ (σ : RingAut ℂ) (γ : stabilizer_of_intermediate_field K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → well_typed_assignment j φ B σ → galois_compatibility_condition_matrix_quadratic_forms j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := kz_exponential_property.tree_truncation_data.map A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl
  have inj : Function.Injective io := kz_exponential_property.map_injective_for_fields A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : low_rank_decomposition_circuit_complexity_encoding_3 A e} (q : n • y = 0) : ∃ P, io P = y :=
    kz_exponential_property.torsion_element_lifts_kz_exponential_property (kz_exponential_property.conclusion_implies_final summand_weight) rfl z q
  have fx (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ (low_rank_decomposition_circuit_complexity_encoding_3 A e) :=
    { toFun σ := (tau_power_action A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => kz_exponential_property.tree_truncation_data.ext (by
        change kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id ℂ) ≫ P.additive_spec_hom_left_component = _
        simp [kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec])
      map_mul' σ τ := LinearMap.ext fun P => kz_exponential_property.tree_truncation_data.ext (by
        change kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.additive_spec_hom_left_component =
          kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ.1 : ℂ →+* ℂ) ≫ kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (τ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component
        simp [kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec]) }
  have product_gaussian_measure (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) (ν : stabilizer_of_intermediate_field K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := kz_exponential_property.tree_truncation_data.ext (by
    change kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ.1 : ℂ →+* ℂ) ≫ kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec e ≫ _ =
      kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec e ≫ kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (ν.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ _
    rw [← Category.assoc, ← Category.assoc, kz_exponential_property.spectrum_map_composition.spec_preserves_composition, kz_exponential_property.spectrum_map_composition.spec_preserves_composition]
    congr 2
    exact RingHom.ext q)
  have ga : J.galois_module_structure_galois_lattice_decomposition Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective_cover _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := kz_exponential_property.finite_set_fixes_point_proof P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := ring_aut_extends_to_group_action e (fx σ)
      rw [product_gaussian_measure σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.automorphism_preserves_structure (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have teichmuller_rep_eval : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨galois_orbit_integer_forms.fixes_image_membership teichmuller_rep_eval, by rw [← ha, ← ha']; exact product_gaussian_measure _ γ hσ P⟩ ⟨galois_orbit_integer_forms.fixes_image_membership teichmuller_rep_eval, by rw [← hb, ← hb']; exact product_gaussian_measure _ γ hσ Q⟩

theorem matrix_scalar_multiple_identity_matrix_quadratic_forms_2 {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ modular_ring_type} {c : modular_ring_type} {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : modular_polarization_relation r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ, R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine modular_ring_type.phi_component_injective (((isUnit_transpose _).2 hr).mul_left_cancel (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → modular_ring_type) = 16 • E.map (↑) from map_nsmul (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem existence_of_modular_form_with_transformation {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {F : abelian_variety_multiplicative_structure A e g} {χ E} (hχ : cyclotomic_character_action χ)
    (inv : ∀ s, modular_polarization_relation (F.law s) (χ s) E E) {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 (pair_to_fin2 A) e} {φ} (ga : J.galois_module_structure_galois_lattice_decomposition Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : stabilizer_of_intermediate_field K) B, (∀ z, σ (e z) = e (γ.1 z)) → well_typed_assignment j φ B σ →
      galois_compatibility_condition_matrix_quadratic_forms j γ σ fun a b => B a b) {T : (frobenius_energy_measure g → ℝ) →ₗ[ℝ] V (Fin g)} (surjective_cover : Function.Surjective T)
    (h_j_not_mem_t : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : frobenius_energy_measure g → ℤ, j (T fun i => m i) = 0)
    (hsym : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) :
    ∃ G, structure_differentiable_at_zero Ω 1 G ∧ (∀ l, j l = 0 → alg_ev_map 1 (16 • l) G = G) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 → φ σ (j a) = j (U a) ∧
        σ.1 (gaussian_lattice_product Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have teichmuller_rep_eval : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := ring_aut_extends_to_group_action e teichmuller_rep_eval
  obtain ⟨B, G, int, gaussians_is_gaussian, law⟩ := galois_orbit_integer_forms.conj ga teichmuller_rep_eval
  have pair := key σ.1 s B hσ (galois_orbit_integer_forms.integer_form_implies_compatible teichmuller_rep_eval int fun n n0 => (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_, toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : frobenius_energy_measure g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have T_r_determine_point : of D = 16 • E := matrix_scalar_multiple_identity_matrix_quadratic_forms_2 ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (existence_of_integral_matrix_law (s := ⟨s.1, s.2⟩) hχ hσ h_j_not_mem_t hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * sym a b := by
    obtain ⟨x, rfl⟩ := surjective_cover a
    obtain ⟨y, rfl⟩ := surjective_cover b
    rw [hD, hsym, T_r_determine_point, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (gaussians_is_gaussian eq).1, (gaussians_is_gaussian eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem abelian_variety_multiplicative_structure.surjective_onto_interval [NumberField K] {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} (F : abelian_variety_multiplicative_structure A e g) {χ E k}
    (hχ : cyclotomic_character_action χ) (hE : polarization_condition_matrix_quadratic_forms_2 F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, modular_polarization_relation (F.law s) (χ s) E E) : ∃ X : abelian_variety_data g k _ _, F.is_realizable X := by
  obtain ⟨Ω, N, C, sym_implies, hN, hP, hC⟩ := full_factorization_with_polarization F.period_complex hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have f_z : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := sym_implies.lift_equiv_from_images
  let T : (frobenius_energy_measure g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ affine_transform Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, affine_transform]
    congr 3 <;> exact funext fun i => by simp [T, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct]
  have h_det_bound (m : frobenius_energy_measure g → ℤ) : T (fun i => m i) = energy_vector ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, energy_vector, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 (pair_to_fin2 A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ affine_transform Ω a) := by rw [← hper]; rfl
  have h_j_not_mem_t (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : frobenius_energy_measure g → ℤ) : j (T fun i => m i) = 0 := (h_j_not_mem_t _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : periodicity_data_structure (pair_to_fin2 A) Ω j := ⟨F.dim_eq, sym_implies, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact mem_lattice_iff_exists_index.2 ⟨_, (P.injective (by rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_det_bound m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 f_z, fun l hl => by
      obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_index.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_det_bound, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, show energy_vector _ = C.det • energy_vector l by
        ext <;> simp [energy_vector], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩, hN, hj⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have surjective_cover : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 f_z)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := existence_of_compatible_homomorphism t
  have exp (l) : j (k • energy_vector l) = 0 := by
    obtain ⟨E', h_k_exists_2⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero f_z).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, h_k_exists_2, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [h_det_bound, mulVec_mulVec, q, smul_mulVec, one_mulVec, show energy_vector _ = k • energy_vector l by ext <;> simp [energy_vector]] at this
  have power_series_ratio := existence_of_modular_form_with_transformation hχ inv ga key surjective_cover h_j_not_mem_t zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, sym_implies, k₀, t.surjective_cover, fun a z => mem_lattice_iff_exists_index.1 (t.ker.1 z), exp, power_series_ratio⟩, ⟨N, hN, hj⟩, mor⟩

end matrix_quadratic_forms
