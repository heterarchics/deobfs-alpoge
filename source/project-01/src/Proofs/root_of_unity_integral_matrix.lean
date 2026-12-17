import Proofs.galois_bilinear_form
import Proofs.matrix_quadratic_forms
import Proofs.alternating_decomposition

namespace matrix_quadratic_forms_2

open Matrix galois_stabilizer_arithmetic group_action_lifting group_action_lifting.T ring_automorphism_lifting.K generic_point_structure lattice_reindexing_linear_maps.finite_cover_structure
open scoped ComplexOrder

variable {K : field_structure_def} {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g : ℕ} {F : abelian_variety_multiplicative_structure A e g} {χ : galois_stabilizer_spec.stabilizer_of_intermediate_field K →* modular_ring_type}
  {s : galois_stabilizer_spec.stabilizer_of_intermediate_field K} {σ : RingAut ℂ} {E D : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ}

private theorem cyclotomic_character_action.sigma_root_of_unity_action (h : cyclotomic_character_action χ) (hσ : ∀ z, σ (e z) = e (s.1 z)) (N : ℕ+) {w : ℂ}
    (hw : w ^ (N : ℕ) = 1) : σ w = w ^ (χ s N).val := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot algebraic_closure_Q_galois_stabilizer_arithmetic N
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective e.injective).eq_pow_of_pow_eq_one hw
  rw [map_pow, hσ, h s N ζ hζ.pow_eq_one, map_pow, pow_right_comm]

theorem existence_of_integral_matrix_law (h : cyclotomic_character_action χ) (hσ : ∀ z, σ (e z) = e (s.1 z)) {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 (embed_real_vector A) e}
    {T : (frobenius_energy_measure g → ℝ) →ₗ[ℝ] V (Fin g)} (hj : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)))
    (hE : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) {B} (hD : ∀ x y, B (T x) (T y) = x ⬝ᵥ D.map (↑) *ᵥ y)
    (pair : galois_compatibility_condition_matrix_quadratic_forms (A := embed_real_vector A) j ⟨s.1, s.2⟩ σ B) (N : ℕ+) : ∃ R : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ,
      R.map (↑) = (F.law s).map (· (16 * N)) ∧ R.map (↑) = (F.law s).map (· N) ∧
        ∀ i k, (16 * N : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((χ s N).val * E i k) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ+, n = 16 * N := ⟨_, rfl⟩
  have cast : (n : ℕ) = 16 * N := by rw [hn]; rfl
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  obtain ⟨R, hR⟩ : ∃ R : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, R.map (↑) = (F.law s).map (· n) :=
    ⟨of fun i k => (F.law s i k n).val, by ext; simp⟩
  have col (M : ℕ+) : R.map (↑) = (F.law s).map (· M) ↔ ∀ k, s • F.torsion (fun i => (1 : Matrix _ _ ℤ) i k / M) =
      F.torsion fun i => R i k / M := by
    simp only [F.frobenius_action, ← ext_iff, funext_iff]
    exact forall_comm.trans (forall₂_congr fun k i => by simp [mulVec, dotProduct, one_apply, eq_comm])
  have law := (col n).1 hR
  have pt (m : frobenius_energy_measure g → ℤ) : axiom_bundle.valuation_ring_structure.map (embed_real_vector A) e rfl (F.torsion fun i => m i / n) =
      j (T ((n : ℝ)⁻¹ • fun i => (m i : ℝ))) :=
    (F.map_torsion _).trans ((hj _).trans (congrArg (fun v => F.exp (F.period *ᵥ v)) (funext fun i => by
      simp [div_eq_inv_mul]))).symm
  have kill (m : frobenius_energy_measure g → ℤ) : (n : ℕ) • F.torsion (fun i => m i / n) = 0 :=
    axiom_bundle.map_injective_for_fields (embed_real_vector A) e rfl (((congrArg _ (map_nsmul F.torsion _ _).symm).trans
      ((F.map_torsion _).trans ((F.kernel _).2 ⟨m, congrArg _ (funext fun i => by
        simp [mul_div_cancel₀])⟩))).trans (map_zero _).symm)
  refine ⟨R, hn ▸ hR, (col N).2 fun k => ?_, fun i k => ?_⟩
  · have up (m : frobenius_energy_measure g → ℤ) : (fun i => (m i / N : ℚ)) = 16 • fun i => (m i / n : ℚ) := funext fun i => by
      simp only [cast, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      field_simp
    rw [up fun i => R i k, up fun i => (1 : Matrix _ _ ℤ) i k, map_nsmul, map_nsmul, smul_comm, law]
  have root := Complex.isPrimitiveRoot_exp n n.ne_zero
  have value (c z : ℤ) : ex (c * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * z) : ℝ)) ^ (2 * n : ℕ) =
      (Complex.exp (2 * Real.pi * Complex.I / n) ^ c) ^ z := by
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul, cast]
    congr 1
    push_cast
    field_simp
  have := pair n _ _ _ _ _ _ n.ne_zero (kill _) (kill _) (pt _) (pt _) ((congrArg _ (law i)).trans (pt _))
    ((congrArg _ (law k)).trans (pt _))
  have entry (X Y : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) : (fun a => (X a i : ℝ)) ⬝ᵥ Y.map (↑) *ᵥ (fun a => (X a k : ℝ)) =
      (Xᵀ * Y * X) i k := by
    rw [Matrix.mul_assoc]
    simp only [mul_apply, dotProduct, mulVec, map_apply, transpose_apply, Int.cast_sum, Int.cast_mul]
  simp only [hE, hD, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, entry, transpose_one, Matrix.one_mul,
    Matrix.mul_one] at this
  replace this := ((congrArg σ (value 16 _)).symm.trans this).trans ((congrArg (ex · ^ _) (by simp)).trans
    (value 1 ((Rᵀ * D * R) i k)))
  generalize Complex.exp _ = ζ at root this
  rw [map_zpow₀, h.sigma_root_of_unity_action hσ N (by rw [← root.pow_eq_one, cast, pow_mul]; rfl), ← zpow_natCast, ← _root_.zpow_mul,
    ← _root_.zpow_mul, zpow_one] at this
  have := (root.zpow_eq_one_iff_dvd _).1 ((zpow_sub₀ (root.ne_zero n.ne_zero) _ _).trans
    ((div_eq_one_iff_eq (zpow_ne_zero _ (root.ne_zero n.ne_zero))).2 this.symm))
  rwa [cast] at this

private theorem law_implies_diophantine_condition (h : ∀ N : ℕ+, ∃ R : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ,
    R.map (↑) = (F.law s).map (· N) ∧ ∀ i k, (16 * N : ℤ) ∣ (Rᵀ * (16 • D) * R) i k - 16 * ((χ s N).val * E i k)) :
    modular_polarization_relation (F.law s) (χ s) E D := by
  ext i k N
  obtain ⟨R, hR, h⟩ := h N
  have := h i k
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sub,
    mul_dvd_mul_iff_left (by norm_num), ← ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  replace hR (a b) : F.law s a b N = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using this.symm

theorem unconditional_trivial_conclusion : motive_character_law_compatibility := fun K _ A e g F χ hχ E k hE => by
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
    congr 3 <;> exact funext fun i => by simp [T, cast_to_complex, mulVec, dotProduct]
  have h_det_bound (m : frobenius_energy_measure g → ℤ) : T (fun i => m i) = lattice_span ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, lattice_span, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 (embed_real_vector A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ affine_transform Ω a) := by rw [← hper]; rfl
  have h_j_not_mem_t (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : frobenius_energy_measure g → ℤ) : j (T fun i => m i) = 0 := (h_j_not_mem_t _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : periodicity_data_structure (embed_real_vector A) Ω j := ⟨F.dim_eq, sym_implies, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact mem_lattice_iff_exists_index.2 ⟨_, (P.injective (by rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_det_bound m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 f_z, fun l hl => by
      obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_index.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_det_bound, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, show lattice_span _ = C.det • lattice_span l by
        ext <;> simp [lattice_span], map_zsmul] at this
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
  have scale (X : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) : (16 • X).map ((↑) : ℤ → ℝ) = (16 : ℝ) • X.map (↑) :=
    ext fun a b => Int.cast_mul 16 (X a b)
  refine ⟨fun s => ?_, fun s h₁ h₂ => ?_⟩
  · obtain ⟨σ, hσ, ⟨H, B, ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling, hB, int, pair⟩, -⟩ := galois_equivariance_of_bilinear_form t ⟨s.1, s.2⟩
    choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
    replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
      rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_, toBilin'_toMatrix']
      · rfl
      ext a b
      have u (a : frobenius_energy_measure g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
        funext fun i => by simp [Pi.single_apply]
      simp [← hD, u]
    have lift := existence_of_integral_matrix_law hχ hσ h_j_not_mem_t hsym hD pair
    obtain ⟨E', h_k_exists_2⟩ : ∃ E', of D = 16 • E' := by
      obtain ⟨R, hR, -, h⟩ := lift 1
      have unit : IsUnit (R.map ((↑) : ℤ → ZMod 16)) :=
        (show _ = _ from hR) ▸ ((Group.isUnit s).map F.law).map (Pi.evalRingHom _ (16 * 1)).mapMatrix
      have : (R.map (↑))ᵀ * (of D).map ((↑) : ℤ → ZMod 16) * R.map (↑) = 0 := by
        ext a b
        simpa [mul_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).2
          ((dvd_sub_left (dvd_mul_right _ _)).1 (h a b))
      rw [unit.mul_left_eq_zero, ((isUnit_transpose _).2 unit).mul_right_eq_zero] at this
      choose E' h_k_exists_2 using fun a b => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 (congrFun₂ this a b)
      exact ⟨of E', ext fun a b => (h_k_exists_2 a b).trans (nsmul_eq_mul _ _).symm⟩
    rw [h_k_exists_2] at lift hD
    have conj := law_implies_diophantine_condition (s := s) fun N => (lift N).imp fun _ h => h.2
    replace hD (x y) : 16 * (x ⬝ᵥ E'.map (↑) *ᵥ y) = (subfield_bounded_by_D_w H (affine_transform Ω (T x)) (affine_transform Ω (T y))).im := by
      rw [← hB, hD, scale, smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have re (x y) : 16 * (x ⬝ᵥ (F.complexᵀ * E'.map (↑)) *ᵥ y) = (subfield_bounded_by_D_w H (affine_transform Ω (T x)) (affine_transform Ω (T y))).re := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hD, show affine_transform Ω (T (F.complex *ᵥ x)) =
        Complex.I • affine_transform Ω (T x) from inj (by
          rw [mulVec_smul, hT, hT, ← smul_mulVec, ← F.period_complex.1, ← mulVec_mulVec]
          exact congrArg _ (funext fun i => by simp [mulVec, dotProduct]))]
      simp [subfield_bounded_by_D_w, mulVec_smul]
    have single (X : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ) (a b) : X a b = Pi.single a 1 ⬝ᵥ X *ᵥ Pi.single b 1 := by simp
    refine ⟨E', ext fun a b => Int.cast_injective (α := ℝ) (mul_left_cancel₀ (by norm_num : (16 : ℝ) ≠ 0) ?_),
      (PosSemidef.of_dotProduct_mulVec_nonneg (ext fun a b => mul_left_cancel₀ (by norm_num : (16 : ℝ) ≠ 0) ?_)
        fun x => nonneg_of_mul_nonneg_right ((Complex.nonneg_iff.1 (ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling.dotProduct_mulVec_nonneg _)).1.trans_eq
          (re x x).symm) (by norm_num)).posDef_iff_det_ne_zero.2 ?_, conj⟩
    · have := (congrArg (16 * ·) (single (E'.map (↑)) b a)).trans (hD _ _)
      rw [c_function_identities.hermitian_symmetry_c_function_identities ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling.1, Complex.conj_im, ← hD, ← single] at this
      simpa using this
    · rw [conjTranspose_apply, star_trivial, single (_ * _) a b, single (_ * _) b a, re, re,
        c_function_identities.hermitian_symmetry_c_function_identities ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling.1, Complex.conj_re]
    rw [det_mul, cast]
    refine mul_ne_zero det.1 (Int.cast_ne_zero.2 fun z => det.2 (zero_dvd_iff.1 (modular_ring_type.dvd_eventually ?_)))
    have := congrArg Matrix.det conj
    rw [det_mul, det_mul, det_smul, cast, cast, z, Int.cast_zero, mul_zero, zero_mul, eq_comm,
      (((Group.isUnit s).map χ).pow _).mul_right_eq_zero] at this
    simp [this]
  obtain ⟨σ, hσ, -, pair⟩ := galois_equivariance_of_bilinear_form t ⟨s.1, s.2⟩
  refine law_implies_diophantine_condition fun N => (existence_of_integral_matrix_law hχ hσ h_j_not_mem_t hsym (fun x y => ?_)
    (pair (fun Q hQ => ?_) ?_) N).imp fun _ h => h.2
  · rw [hsym, scale, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  · obtain ⟨z, hz⟩ := F.schematization_data_2.surj (axiom_bundle.valuation_ring_structure.map (embed_real_vector A) e rfl Q)
    obtain ⟨m, hm⟩ := (F.kernel (16 • z)).1 ((map_nsmul _ _ _).trans ((congrArg _ hz).trans
      (((map_nsmul (axiom_bundle.valuation_ring_structure.map (embed_real_vector A) e rfl) 16 Q).symm.trans (by
        rw [show 16 = 2 * 8 from rfl, mul_smul, hQ, smul_zero, map_zero]
        rfl)))))
    obtain rfl : F.torsion (fun i => m i / (16 : ℕ+)) = Q := axiom_bundle.map_injective_for_fields (embed_real_vector A) e rfl
      ((F.map_torsion _).trans ((congrArg _ (nsmul_right_injective (show 16 ≠ 0 by norm_num) (by
        beta_reduce
        rw [hm, ← mulVec_smul]
        exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])))).trans hz))
    exact (F.frobenius_action s 16 m m).2 (by rw [h₁, one_mulVec])
  · rw [hχ.sigma_root_of_unity_action (s := s) hσ 16 (by
      rw [show ((16 : ℕ+) : ℕ) = 4 * 4 from rfl, pow_mul, Complex.I_pow_four, one_pow]), h₂]
    exact pow_one _

end matrix_quadratic_forms_2
