import Mathlib
import Proofs.galois_subgroup_conditions
import Proofs.complex_automorphism_extension
import Proofs.countable_field_automorphism
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix
open lie_adjugation_intertwining (unitary_condition abs_val_le_pow)

theorem matrix_congruence_mod_n_iff_valuation_integrality_spectral {n : ℕ} (N : ℕ) (A B : sq_matrix n ℤ) :
    congruent_mod_n N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]; simpa [Matrix.sub_apply] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm] at this; simpa [Matrix.sub_apply] using this

theorem gamma_adjoint_congruence (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (γ : gl_int D.n) (h : γ ∈ D.tag_of M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ congruent_mod_n M γ.1 1 := by
  unfold data_bundle_almost_complex_lattice_automorphic.tag_of at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1.1, hx.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun a => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, hy.1 a, ← Matrix.mul_assoc, hx.1, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rw [matrix_congruence_mod_n_iff_valuation_integrality_spectral] at hx hy ⊢
      rw [Units.val_mul, map_mul, hx.2, hy.2, map_one, mul_one]
  | inv x _ hx =>
    refine ⟨fun a => ?_, ?_⟩
    · have h1 := hx.1 ((x⁻¹).1 *ᵥ a)
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h1
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h3 : x.1 * (x⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (x⁻¹).1 * ad D.L ℤ a = (x⁻¹).1 * (ad D.L ℤ a * x.1) * (x⁻¹).1 := by
            rw [Matrix.mul_assoc (x⁻¹).1, Matrix.mul_assoc (ad D.L ℤ a), h3, Matrix.mul_one]
        _ = (x⁻¹).1 * (x.1 * ad D.L ℤ ((x⁻¹).1 *ᵥ a)) * (x⁻¹).1 := by rw [h1]
        _ = ad D.L ℤ ((x⁻¹).1 *ᵥ a) * (x⁻¹).1 := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    · rw [matrix_congruence_mod_n_iff_valuation_integrality_spectral] at hx ⊢
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have := congrArg (Int.castRingHom (ZMod M)).mapMatrix h2
      rw [map_mul, hx.2, map_one, mul_one] at this; rw [map_one]; exact this

theorem nonsingular_mod3_determinant {n : ℕ} (S : sq_matrix n ℤ) (m : ℕ) (h3 : ¬ 3 ∣ m)
    (hS : (Int.castRingHom (ZMod 3)).mapMatrix S = (m : ZMod 3) • (1 : sq_matrix n (ZMod 3))) : S.det ≠ 0 := by
  intro h0
  have h1 : ((S.det : ℤ) : ZMod 3) = ((m : ZMod 3)) ^ n := by
    have := RingHom.map_det (Int.castRingHom (ZMod 3)) S
    rw [hS, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
    simpa using this
  rw [h0, Int.cast_zero] at h1
  have hm : (m : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact h3
  exact pow_ne_zero n hm h1.symm

theorem right_cancellation_integer_matrix {n : ℕ} (A S : sq_matrix n ℤ) (hd : S.det ≠ 0) (h : A * S = 0) : A = 0 := by
  have : A * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at this
  exact (smul_eq_zero.mp this).resolve_left hd

theorem three_smul_zero_mod_three {n : ℕ} (Y : sq_matrix n (ZMod 3)) : (3 : ℤ) • Y = 0 := by
  have h : (3 : ZMod 3) = 0 := rfl
  ext i j; simp [zsmul_eq_mul, h]

theorem cube_root_one_implies_one {n : ℕ} (δ : gl_int n) (h1 : congruent_mod_n 3 δ.1 1) (h3 : δ ^ 3 = 1) : δ = 1 := by
  obtain ⟨B, hB⟩ : ∃ B : sq_matrix n ℤ, δ.1 = 1 + (3 : ℤ) • B := by
    refine ⟨Matrix.of fun i j => (δ.1 - 1) i j / 3, ?_⟩
    ext i j
    have := Int.mul_ediv_cancel' (h1 i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Nat.cast_ofNat] at this ⊢
    rw [this, Matrix.sub_apply]; ring
  have boolean_component_weight : δ.1 ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
  rw [hB] at boolean_component_weight
  have hE : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
    have h_sub_ne_zero : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = (1 + (3 : ℤ) • B) ^ 3 - 1 := by noncomm_ring
    rw [boolean_component_weight, sub_self] at h_sub_ne_zero
    exact (smul_eq_zero.mp h_sub_ne_zero).resolve_left (by norm_num)
  have hd : (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2 : sq_matrix n ℤ).det ≠ 0 := by
    apply nonsingular_mod3_determinant _ 1 (by norm_num)
    rw [map_add, map_add, map_zsmul, map_zsmul, three_smul_zero_mod_three, three_smul_zero_mod_three, map_one]; simp
  have hB0 := right_cancellation_integer_matrix _ _ hd hE
  apply Units.ext; rw [hB, hB0]; simp

theorem any_root_one_cong_one_implies_one {n : ℕ} (γ : gl_int n) (h1 : congruent_mod_n 3 γ.1 1) : ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hγ
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hδ : γ ^ m' = 1 := by
        apply cube_root_one_implies_one
        · rw [matrix_congruence_mod_n_iff_valuation_integrality_spectral] at h1 ⊢; rw [Units.val_pow_eq_pow_val, map_pow, h1, map_one, one_pow]
        · rw [← pow_mul, mul_comm]; exact hγ
      exact ih m' (by omega) (by omega) hδ
    · have hS := mul_geom_sum γ.1 m
      rw [← Units.val_pow_eq_pow_val, hγ, Units.val_one, sub_self] at hS
      have hd := nonsingular_mod3_determinant (∑ i ∈ Finset.range m, γ.1 ^ i) m h3 (by
        rw [matrix_congruence_mod_n_iff_valuation_integrality_spectral, map_one] at h1
        rw [map_sum]; simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul])
      exact Units.ext (sub_eq_zero.mp (right_cancellation_integer_matrix _ _ hd hS))

theorem ad_additive_valuation_integrality_spectral_2 {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (x z : vec_2 n R) :
    ad L R (x + z) = ad L R x + ad L R z := by
  unfold ad; simp [add_smul, Finset.sum_add_distrib]

theorem ad_smul_linear_valuation_integrality_spectral_2 {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (t : R) (x : vec_2 n R) :
    ad L R (t • x) = t • ad L R x := by
  unfold ad; simp [Finset.smul_sum, smul_smul]

theorem ad_commutes_with_ring_hom_valuation_integrality_spectral_2 {n : ℕ} (L : structure_alt_jac n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : vec_2 n R) :
    ad L S (f ∘ a) = f.mapMatrix (ad L R a) := by
  unfold ad; ext i j
  simp [Matrix.sum_apply, map_sum, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply]

def ad_linear_map_valuation_integrality_spectral_2 {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] : vec_2 n R →ₗ[R] sq_matrix n R where
  toFun := ad L R
  map_add' := ad_additive_valuation_integrality_spectral_2 L R
  map_smul' := ad_smul_linear_valuation_integrality_spectral_2 L R

theorem ad_int_to_ring_transfer_valuation_integrality_spectral {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (γ : sq_matrix n ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : vec_2 n R) :
    (Int.castRingHom R).mapMatrix γ * ad L R x =
      ad L R ((Int.castRingHom R).mapMatrix γ *ᵥ x) * (Int.castRingHom R).mapMatrix γ := by
  set g := (Int.castRingHom R).mapMatrix γ with hg
  have key : (LinearMap.mulLeft R g).comp (ad_linear_map_valuation_integrality_spectral_2 L R) =
      (LinearMap.mulRight R g).comp ((ad_linear_map_valuation_integrality_spectral_2 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, ad_linear_map_valuation_integrality_spectral_2, LinearMap.coe_mk, AddHom.coe_mk]
    have e : (Pi.single i 1 : vec_2 n R) = (Int.castRingHom R) ∘ (Pi.single i 1 : vec_2 n ℤ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    have e2 : g *ᵥ ((Int.castRingHom R) ∘ (Pi.single i 1 : vec_2 n ℤ)) = (Int.castRingHom R) ∘ (γ *ᵥ Pi.single i 1) := by
      ext j; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
    rw [e, e2, ad_commutes_with_ring_hom_valuation_integrality_spectral_2, ad_commutes_with_ring_hom_valuation_integrality_spectral_2, hg, ← map_mul, h, map_mul]
  have := congrArg (fun φ => φ x) key
  simpa [ad_linear_map_valuation_integrality_spectral_2] using this

theorem dot_product_ad_trace_identity_valuation_integrality_spectral {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (x z : vec_2 n R) :
    x ⬝ᵥ (transpose_relation L R *ᵥ z) = (ad L R x * ad L R z).trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast).trace = ((L.c i * L.c j).trace : R) := by
    intro i j
    change ((Int.castRingHom R).mapMatrix (L.c i) * (Int.castRingHom R).mapMatrix (L.c j)).trace = _
    rw [← map_mul]; simp [Matrix.trace, Matrix.diag, map_sum, RingHom.mapMatrix_apply]
  unfold transpose_relation ad
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ht]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem invariant_form_under_unit (D : data_bundle_almost_complex_lattice_automorphic) (δ : gl_int D.n) (hA : ∀ x, δ.1 * ad D.L ℤ x = ad D.L ℤ (δ.1 *ᵥ x) * δ.1)
    (y : vec_2 D.n ℝ) (hy : multiplicative_action_instance δ y = y) (x : vec_2 D.n ℝ) :
    ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x) ⬝ᵥ (D.real_quadratic_operator y *ᵥ ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x)) =
      x ⬝ᵥ (D.real_quadratic_operator y *ᵥ x) := by
  set g := (Int.castRingHom ℝ).mapMatrix δ.1 with hg
  set gi := (Int.castRingHom ℝ).mapMatrix (δ⁻¹).1 with hgi
  have h1 : g * gi = 1 := by rw [hg, hgi, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have h_coeff_bounded_2 := ad_int_to_ring_transfer_valuation_integrality_spectral D.L ℝ δ.1 hA
  have hgy : g *ᵥ y = y := hy
  have hcomm : g * ad D.L ℝ y = ad D.L ℝ y * g := by rw [h_coeff_bounded_2, hgy]
  have hconj : ∀ v, ad D.L ℝ (g *ᵥ v) = g * ad D.L ℝ v * gi := by
    intro v; rw [h_coeff_bounded_2, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hB : ∀ u v, (g *ᵥ u) ⬝ᵥ (transpose_relation D.L ℝ *ᵥ (g *ᵥ v)) = u ⬝ᵥ (transpose_relation D.L ℝ *ᵥ v) := by
    intro u v
    rw [dot_product_ad_trace_identity_valuation_integrality_spectral, dot_product_ad_trace_identity_valuation_integrality_spectral, hconj, hconj]
    have : g * ad D.L ℝ u * gi * (g * ad D.L ℝ v * gi) = g * (ad D.L ℝ u * ad D.L ℝ v * gi) := by
      have h2 : gi * g = 1 := mul_eq_one_comm.mp h1
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc (ad D.L ℝ u * ad D.L ℝ v) gi g, mul_eq_one_comm.mp h1, Matrix.mul_one]
  have norm_inv_two_complex_le_one : g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  unfold data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show (1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ (g *ᵥ x) = g *ᵥ ((1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ x) by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, norm_inv_two_complex_le_one], hB]

theorem posdef_lower_bound_valuation_integrality_spectral_2 {n : ℕ} (P : sq_matrix n ℝ) (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : vec_2 n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) := by
  have one_minus_eps_commutes_with_ad : Continuous fun x : vec_2 n ℝ => x ⬝ᵥ (P *ᵥ x) := by fun_prop
  have hpos : ∀ x : vec_2 n ℝ, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x) := fun x hx => by
    simpa using hP.dotProduct_mulVec_pos hx
  have hhom : ∀ (t : ℝ) (x : vec_2 n ℝ), (t • x) ⬝ᵥ (P *ᵥ (t • x)) = t ^ 2 * (x ⬝ᵥ (P *ᵥ x)) := by
    intro t x; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  by_cases kernel_nonzero : (Metric.sphere (0 : vec_2 n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, exists_orthogonal_nilpotent_element⟩ := (isCompact_sphere (0 : vec_2 n ℝ) 1).exists_isMinOn kernel_nonzero one_minus_eps_commutes_with_ad.continuousOn
    have h_x0_ne_zero : x₀ ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀; norm_num at hx₀
    refine ⟨_, hpos x₀ h_x0_ne_zero, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : vec_2 n ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have := exists_orthogonal_nilpotent_element hu
      simp only [Set.mem_setOf_eq] at this
      rw [hhom] at this
      have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      calc x₀ ⬝ᵥ (P *ᵥ x₀) * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * (x ⬝ᵥ (P *ᵥ x))) * ‖x‖ ^ 2 := by gcongr
        _ = x ⬝ᵥ (P *ᵥ x) := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · exfalso; apply kernel_nonzero; refine ⟨‖x‖⁻¹ • x, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

theorem bounded_powers_implies_torsion {n : ℕ} (γ : gl_int n) (B : ℕ) (hB : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ B) :
    ∃ m, 0 < m ∧ γ ^ m = 1 := by
  have hS : (Set.range (fun f : Fin n → Fin n → Finset.Icc (-(B : ℤ)) B => (Matrix.of fun i j => (f i j : ℤ) : sq_matrix n ℤ))).Finite :=
    Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (γ ^ k).1)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨(γ ^ k).1 i j, Finset.mem_Icc.mpr (abs_le.mp (hB k i j))⟩, by ext; simp⟩)
  refine ⟨b - a, by omega, ?_⟩
  have h : γ ^ a = γ ^ b := Units.ext he
  rw [← Nat.add_sub_cancel' hab.le, pow_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem fixing_vector_in_domain_implies_identity (D : data_bundle_almost_complex_lattice_automorphic) (γ : gl_int D.n) (hγ : γ ∈ D.tag_of 3) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) (h : multiplicative_action_instance γ y = y) :
    γ = 1 := by
  have h3 := (gamma_adjoint_congruence D 3 γ hγ).2
  have h_cone_admissibility : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨c, hc, hQ⟩ := posdef_lower_bound_valuation_integrality_spectral_2 (D.real_quadratic_operator y) h_cone_admissibility.2
  have house_pow_le_pow_house : ∀ k : ℕ, multiplicative_action_instance (γ ^ k) y = y := by
    intro k; induction k with
    | zero => simp [multiplicative_action_instance]
    | succ k ih =>
      have h' : γ.1.map (Int.castRingHom ℝ) *ᵥ y = y := h
      have ih' : (γ ^ k).1.map (Int.castRingHom ℝ) *ᵥ y = y := ih
      rw [pow_succ]; unfold multiplicative_action_instance
      show ((γ ^ k).1 * γ.1).map (Int.castRingHom ℝ) *ᵥ y = y
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, h', ih']
  set T : ℝ := ∑ j, (Pi.single j 1 : vec_2 D.n ℝ) ⬝ᵥ (D.real_quadratic_operator y *ᵥ Pi.single j 1) / c
  have hb : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ ⌈T⌉₊ := by
    intro k i j
    have hl := (gamma_adjoint_congruence D 3 (γ ^ k) (Subgroup.pow_mem _ hγ k)).1
    have hq := invariant_form_under_unit D (γ ^ k) hl y (house_pow_le_pow_house k) (Pi.single j 1)
    set v := (Int.castRingHom ℝ).mapMatrix (γ ^ k).1 *ᵥ Pi.single j 1
    have tendsto_v : v i = ((γ ^ k).1 i j : ℝ) := by simp [v, Matrix.mulVec_single, RingHom.mapMatrix_apply]
    have h1 := hQ v
    rw [hq] at h1
    have v_none_eq_x : |v i| ≤ ‖v‖ := by have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this
    have hj : (Pi.single j 1 : vec_2 D.n ℝ) ⬝ᵥ (D.real_quadratic_operator y *ᵥ Pi.single j 1) / c ≤ T := by
      apply Finset.single_le_sum (f := fun j => (Pi.single j 1 : vec_2 D.n ℝ) ⬝ᵥ (D.real_quadratic_operator y *ᵥ Pi.single j 1) / c)
        (fun j _ => div_nonneg (le_of_lt (by
          have := hQ (Pi.single j 1); have hp := posdef_lower_bound_valuation_integrality_spectral_2 (D.real_quadratic_operator y) h_cone_admissibility.2
          exact lt_of_lt_of_le (mul_pos hc (by simp)) this)) hc.le) (Finset.mem_univ j)
    have hsq : ((γ ^ k).1 i j : ℝ) ^ 2 ≤ T := by
      rw [← tendsto_v]
      calc v i ^ 2 = |v i| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := by gcongr
        _ ≤ _ := by rw [le_div_iff₀ hc]; linarith
        _ ≤ T := hj
    have hz : |((γ ^ k).1 i j)| ≤ ((γ ^ k).1 i j) ^ 2 := by
      by_cases ha : (γ ^ k).1 i j = 0
      · simp [ha]
      · have := Int.one_le_abs ha; nlinarith [sq_abs ((γ ^ k).1 i j)]
    have h_coord_2 : (|((γ ^ k).1 i j)| : ℝ) ≤ ⌈T⌉₊ := by
      calc (|((γ ^ k).1 i j)| : ℝ) ≤ (((γ ^ k).1 i j) ^ 2 : ℤ) := by exact_mod_cast hz
        _ ≤ T := by push_cast; exact hsq
        _ ≤ ⌈T⌉₊ := Nat.le_ceil T
    exact_mod_cast h_coord_2
  obtain ⟨m, hm, h_card_sum_2⟩ := bounded_powers_implies_torsion γ _ hb
  exact any_root_one_cong_one_implies_one γ h3 m hm h_card_sum_2

section canon
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility)

theorem congruence_mul_closed {n : ℕ} (N : ℕ) (A B : sq_matrix n ℤ) (hA : congruent_mod_n N A 1) (hB : congruent_mod_n N B 1) : congruent_mod_n N (A * B) 1 := by
  rw [matrix_congruence_mod_n_iff_valuation_integrality_spectral] at *; rw [map_mul, hA, hB, map_one, mul_one]

theorem congruence_divisor_transfer {n : ℕ} (N M : ℕ) (h : N ∣ M) (A B : sq_matrix n ℤ) (hA : congruent_mod_n M A B) : congruent_mod_n N A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.mpr h) (hA i j)

theorem relation_trans_valuation_integrality_spectral {n : ℕ} (N : ℕ) (A B E : sq_matrix n ℤ) (h1 : congruent_mod_n N A B) (h2 : congruent_mod_n N B E) : congruent_mod_n N A E := by
  rw [matrix_congruence_mod_n_iff_valuation_integrality_spectral] at *; rw [h1, h2]

theorem relation_symm_valuation_integrality_spectral {n : ℕ} (N : ℕ) (A B : sq_matrix n ℤ) (h1 : congruent_mod_n N A B) : congruent_mod_n N B A := by
  rw [matrix_congruence_mod_n_iff_valuation_integrality_spectral] at *; rw [h1]

theorem divisibility_three_bound_on_D (M : ℕ) (h : 3 ∣ M) : D.tag_of M ≤ D.tag_of 3 := by
  unfold data_bundle_almost_complex_lattice_automorphic.tag_of; apply Subgroup.closure_mono
  intro γ hγ; exact ⟨hγ.1, congruence_divisor_transfer 3 M h _ _ hγ.2⟩

theorem inverse_action_left_valuation_integrality_spectral (γ : gl_int D.n) (y : vec_2 D.n ℝ) : multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := by
  unfold multiplicative_action_instance
  show (γ⁻¹).1.map (Int.castRingHom ℝ) *ᵥ (γ.1.map (Int.castRingHom ℝ) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one] <;> simp

theorem ratio_preserving_ring_equiv {κ : Type} (x : κ → ℂ) (hx : x ≠ 0) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ i j, σ (x i / x j) = x i / x j) : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds x (fun i => σ (x i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have h_sigma_ne_zero : σ (x j) ≠ 0 := by simpa using hj
  refine ⟨σ (x j) / x j, div_ne_zero h_sigma_ne_zero hj, ?_⟩
  funext i
  have h := hσ i j
  rw [map_div₀] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at h ⊢
  linear_combination h

theorem ratio_equiv_trans {κ : Type} (x y z : κ → ℂ) (h1 : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds x y) (h2 : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds y z) : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds x z := by
  obtain ⟨s, hs, rfl⟩ := h1; obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

theorem constrained_sequence_relation (σ : ℂ ≃+* ℂ) (y : vec_2 D.n ℝ) (u u' : ℕ → sq_matrix D.n ℤ) (hu : C.is_Galois_equivariant_pair σ y y u)
    (hu' : C.is_Galois_equivariant_pair σ y y u') (N : ℕ) (hN : 0 < N) : congruent_mod_n N (u N) (u' N) := by
  obtain ⟨u'', h'', hinv⟩ := C.inv σ y y u' hu'
  have hm := C.mul σ σ.symm y y y u u'' hu h''
  rw [RingEquiv.self_trans_symm] at hm
  have hy := (C.wf _ _ _ _ hu).1
  obtain ⟨γ, hγ, h_dist_bound_5, hcg⟩ := (C.one y hy y _).mp hm
  have h1 : γ = 1 := fixing_vector_in_domain_implies_identity D γ hγ y hy h_dist_bound_5.symm
  subst h1
  have e1 := hcg N hN; have e2 := hinv N hN
  rw [matrix_congruence_mod_n_iff_valuation_integrality_spectral] at e1 e2 ⊢
  rw [map_mul, Units.val_one] at e1; rw [map_mul, map_one] at e2
  have g_inverse_lipschitz := mul_eq_one_comm.mp e2
  calc (Int.castRingHom (ZMod N)).mapMatrix (u N) = (Int.castRingHom (ZMod N)).mapMatrix (u' N) *
        ((Int.castRingHom (ZMod N)).mapMatrix (u'' N) * (Int.castRingHom (ZMod N)).mapMatrix (u N)) := by
          rw [← mul_assoc, g_inverse_lipschitz, one_mul]
    _ = _ := by rw [e1, map_one, mul_one]

theorem existence_unit_mod_three (σ : ℂ ≃+* ℂ) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) (M : ℕ) (hM : 0 < M) (h3 : 3 ∣ M)
    (hζ : σ (C.ζ M) = C.ζ M) (hr : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) :
    ∃ u, C.is_Galois_equivariant_pair σ y y u ∧ congruent_mod_n M (u M) 1 := by
  obtain ⟨hex, hconj⟩ := C.ex M σ hM h3 hζ
  obtain ⟨y', u, hu, hcg⟩ := hex y hy
  have hc := hconj y y' u hu hcg
  have hb := (C.base M hM h3).1
  have hθ : C.θ M y ≠ 0 := hb.model.ne y hy
  have hp : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ M y) (C.θ M y') := ratio_equiv_trans _ _ _ (ratio_preserving_ring_equiv _ hθ σ hr) hc.2.2
  obtain ⟨γ, hγ, hy'⟩ := (hb.sep y hy y' hc.2.1).mp hp
  have h_gamma_mem : γ⁻¹ ∈ D.tag_of 3 := divisibility_three_bound_on_D M h3 (Subgroup.inv_mem _ hγ)
  have hr' : C.is_Galois_equivariant_pair (RingEquiv.refl ℂ) y' y (fun _ => (γ⁻¹).1) :=
    (C.one y' hc.2.1 y _).mpr ⟨γ⁻¹, h_gamma_mem, by rw [hy', inverse_action_left_valuation_integrality_spectral], fun N _ => fun i j => by simp⟩
  have hm := C.mul σ (RingEquiv.refl ℂ) y y' y u _ hu hr'
  have e : σ.trans (RingEquiv.refl ℂ) = σ := RingEquiv.ext fun _ => rfl
  rw [e] at hm
  exact ⟨_, hm, congruence_mul_closed M _ _ (gamma_adjoint_congruence D M _ (Subgroup.inv_mem _ hγ)).2 hcg⟩

theorem field_aut_fixes_elements (k : E.vector_field_and_frame_conditions) (σ : bounded_chart_structure k) (a : ℂ) (ha : a ∈ k) : σ.1 a = a := by
  have := (mem_fixingSubgroup_iff fixed_weight_structure).mp σ.2 a ha
  exact this

theorem existence_unit_mod_three_field (k : E.vector_field_and_frame_conditions) (y : vec_2 D.n ℝ) (hk : C.monotone_predicate_le k y) (σ : bounded_chart_structure k) : ∃ u, C.is_Galois_equivariant_pair σ.1 y y u ∧ congruent_mod_n 3 (u 3) 1 :=
  existence_unit_mod_three C σ.1 y hk.1 3 (by norm_num) dvd_rfl (field_aut_fixes_elements k σ _ hk.2.2.1)
    (fun i j => field_aut_fixes_elements k σ _ (hk.2.2.2 i j))

end canon

section padic
variable {l : ℕ} [Fact l.Prime]

abbrev p_adic_reduction_map_valuation_integrality_spectral_2 (l : ℕ) [Fact l.Prime] (j : ℕ) : ℤ_[l] →+* ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ j} :=
  Ideal.Quotient.mk _

theorem p_adic_reduction_eq_iff_norm (j : ℕ) (a b : ℤ_[l]) : p_adic_reduction_map_valuation_integrality_spectral_2 l j a = p_adic_reduction_map_valuation_integrality_spectral_2 l j b ↔ ‖a - b‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Ideal.Quotient.eq, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem int_reduction_divisibility (j : ℕ) (a b : ℤ) (h : ((l ^ j : ℕ) : ℤ) ∣ a - b) : p_adic_reduction_map_valuation_integrality_spectral_2 l j (a : ℤ_[l]) = p_adic_reduction_map_valuation_integrality_spectral_2 l j b := by
  rw [p_adic_reduction_eq_iff_norm, ← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd]; exact_mod_cast h

theorem prime_l_gt_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt

theorem p_adic_zero_detection_valuation_integrality_spectral_2 (a : ℤ_[l]) (h : ∀ j, p_adic_reduction_map_valuation_integrality_spectral_2 l j a = p_adic_reduction_map_valuation_integrality_spectral_2 l j 0) : a = 0 := by
  have hb : ∀ j : ℕ, ‖a‖ ≤ ((l : ℝ)⁻¹) ^ j := fun j => by
    have := (p_adic_reduction_eq_iff_norm j a 0).mp (h j); rw [sub_zero] at this; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  have ht : Filter.Tendsto (fun j : ℕ => ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ prime_l_gt_one)
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem matrix_p_adic_injectivity_valuation_integrality_spectral_2 {n : ℕ} (A B : sq_matrix n ℤ_[l]) (h : ∀ j, (p_adic_reduction_map_valuation_integrality_spectral_2 l j).mapMatrix A = (p_adic_reduction_map_valuation_integrality_spectral_2 l j).mapMatrix B) :
    A = B := by
  ext a b; rw [← sub_eq_zero]; apply p_adic_zero_detection_valuation_integrality_spectral_2; intro j; rw [map_sub, map_zero, sub_eq_zero]
  exact congrFun (congrFun (h j) a) b

theorem congruent_matrices_map_compatible {n : ℕ} (j : ℕ) (A B : sq_matrix n ℤ) (h : congruent_mod_n (l ^ j) A B) :
    (p_adic_reduction_map_valuation_integrality_spectral_2 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      (p_adic_reduction_map_valuation_integrality_spectral_2 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix B) := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  apply int_reduction_divisibility; simpa [Matrix.sub_apply] using h a b

theorem exists_lifting_integer_sequence (s : ℕ → ℤ) (hs : ∀ j j', j ≤ j' → ((l ^ j : ℕ) : ℤ) ∣ s j' - s j) :
    ∃ z : ℤ_[l], ∀ j, p_adic_reduction_map_valuation_integrality_spectral_2 l j z = p_adic_reduction_map_valuation_integrality_spectral_2 l j (s j) := by
  have hc : CauchySeq (fun j => (s j : ℤ_[l])) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (prime_l_gt_one (l := l)))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, ← Int.cast_sub]
    have : ‖((s m - s N : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs N m hm)
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this; linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun j => (p_adic_reduction_eq_iff_norm j _ _).mpr ?_⟩
  have ht : Filter.Tendsto (fun m => ‖(s m : ℤ_[l]) - s j‖) Filter.atTop (nhds ‖z - s j‖) :=
    (hz.sub_const _).norm
  apply le_of_tendsto ht
  rw [Filter.eventually_atTop]; refine ⟨j, fun m hm => ?_⟩
  rw [← Int.cast_sub]; exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs j m hm)

theorem exists_lifting_matrix_sequence {n : ℕ} (v : ℕ → sq_matrix n ℤ) (boolean_component_weight : ∀ j j', j ≤ j' → congruent_mod_n (l ^ j) (v j) (v j')) :
    ∃ Z : sq_matrix n ℤ_[l], ∀ j, (p_adic_reduction_map_valuation_integrality_spectral_2 l j).mapMatrix Z = (p_adic_reduction_map_valuation_integrality_spectral_2 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (v j)) := by
  have H : ∀ a b, ∃ z : ℤ_[l], ∀ j, p_adic_reduction_map_valuation_integrality_spectral_2 l j z = p_adic_reduction_map_valuation_integrality_spectral_2 l j (v j a b) := fun a b =>
    exists_lifting_integer_sequence (fun j => v j a b) (fun j j' h => by
      have := boolean_component_weight j j' h a b; rw [Matrix.sub_apply] at this; rw [dvd_sub_comm]; exact this)
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using H
  refine ⟨Matrix.of Z, fun j => ?_⟩
  ext a b; simpa [RingHom.mapMatrix_apply] using one_point_weighted_sum_probabilistic_independence_bounds a b j

theorem norm_bound_from_power (N : ℕ) (hN : 0 < N) : ∃ e : ℕ, e ∣ e ∧ l ^ e ∣ N ∧
    ∀ x : ℤ_[l], ‖x‖ ≤ (l : ℝ) ^ (-(e : ℤ)) → ‖(x : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨e, t, ht, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l (Fact.out : l.Prime).ne_one
  refine ⟨e, dvd_rfl, ⟨t, hNe⟩, fun x hx => ?_⟩
  have alternative_bound_from_bundle_holds : ‖(t : ℤ_[l])‖ = 1 := by
    have h1 : ¬ ‖((t : ℤ) : ℤ_[l])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast ht
    have h2 := PadicInt.norm_le_one (t : ℤ_[l])
    rw [Int.cast_natCast] at h1; linarith [not_lt.mp h1]
  have : ‖(N : ℤ_[l])‖ = (l : ℝ) ^ (-(e : ℤ)) := by
    rw [hNe, Nat.cast_mul, norm_mul, alternative_bound_from_bundle_holds, mul_one, Nat.cast_pow, PadicInt.norm_p_pow]
  rw [← PadicInt.norm_def, ← PadicInt.coe_natCast, ← PadicInt.norm_def, this]; exact hx

end padic

section commutator_span
variable {n : ℕ} (L : structure_alt_jac n)

def commutes_with_adjoint_action (R : Type) [CommRing R] (g : sq_matrix n R) (i : Fin n) : Prop :=
  g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g

theorem ring_hom_preserves_single {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin n) :
    f ∘ (Pi.single i 1 : vec_2 n R) = Pi.single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem ring_hom_preserves_matvec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : sq_matrix n R) (v : vec_2 n R) :
    f ∘ (M *ᵥ v) = f.mapMatrix M *ᵥ (f ∘ v) := funext fun i => RingHom.map_mulVec f M v i

theorem commutation_property_iff_mapped {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : sq_matrix n R) (i : Fin n) :
    f.mapMatrix (g * ad L R (Pi.single i 1)) = f.mapMatrix (ad L R (g *ᵥ Pi.single i 1) * g) ↔
      commutes_with_adjoint_action L S (f.mapMatrix g) i := by
  unfold commutes_with_adjoint_action
  rw [map_mul, map_mul, ← ad_commutes_with_ring_hom_valuation_integrality_spectral_2, ← ad_commutes_with_ring_hom_valuation_integrality_spectral_2, ring_hom_preserves_matvec, ring_hom_preserves_single]

theorem commutation_extends_to_all_vectors (R : Type) [CommRing R] (g : sq_matrix n R) (hb : ∀ i, commutes_with_adjoint_action L R g i) (x : vec_2 n R) :
    g * ad L R x = ad L R (g *ᵥ x) * g := by
  have key : (LinearMap.mulLeft R g).comp (ad_linear_map_valuation_integrality_spectral_2 L R) =
      (LinearMap.mulRight R g).comp ((ad_linear_map_valuation_integrality_spectral_2 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, ad_linear_map_valuation_integrality_spectral_2, LinearMap.coe_mk, AddHom.coe_mk]
    exact hb i
  have := congrArg (fun φ => φ x) key
  simpa [ad_linear_map_valuation_integrality_spectral_2] using this
end commutator_span

section build
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (k : E.vector_field_and_frame_conditions) (y : vec_2 D.n ℝ) (hk : C.monotone_predicate_le k y)

def choose_approximate_solution (σ : bounded_chart_structure k) : ℕ → sq_matrix D.n ℤ := Classical.choose (existence_unit_mod_three_field C k y hk σ)

theorem chosen_satisfies_condition (σ : bounded_chart_structure k) : C.is_Galois_equivariant_pair σ.1 y y (choose_approximate_solution C k y hk σ) :=
  (Classical.choose_spec (existence_unit_mod_three_field C k y hk σ)).1

theorem chosen_sequence_is_coherent (l : ℕ) [Fact l.Prime] (σ : bounded_chart_structure k) :
    ∀ j j', j ≤ j' → congruent_mod_n (l ^ j) (choose_approximate_solution C k y hk σ (l ^ j)) (choose_approximate_solution C k y hk σ (l ^ j')) := fun j j' h =>
  (C.wf _ _ _ _ (chosen_satisfies_condition C k y hk σ)).2.2.2.1 (l ^ j) (l ^ j')
    (pow_pos (Fact.out : l.Prime).pos _) (pow_dvd_pow l h)

def lift_to_p_adic_matrix (l : ℕ) [Fact l.Prime] (σ : bounded_chart_structure k) : sq_matrix D.n ℤ_[l] :=
  Classical.choose (exists_lifting_matrix_sequence (fun j => choose_approximate_solution C k y hk σ (l ^ j)) (chosen_sequence_is_coherent C k y hk l σ))

theorem map_truncation_commutes {n : ℕ} (l j : ℕ) [Fact l.Prime] (A : sq_matrix n ℤ) :
    (p_adic_reduction_map_valuation_integrality_spectral_2 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      ((p_adic_reduction_map_valuation_integrality_spectral_2 l j).comp (Int.castRingHom ℤ_[l])).mapMatrix A := by
  ext a b; rfl

theorem lift_matches_approximation (l : ℕ) [Fact l.Prime] (σ : bounded_chart_structure k) (u : ℕ → sq_matrix D.n ℤ) (hu : C.is_Galois_equivariant_pair σ.1 y y u) (j : ℕ) :
    (p_adic_reduction_map_valuation_integrality_spectral_2 l j).mapMatrix (lift_to_p_adic_matrix C k y hk l σ) = (p_adic_reduction_map_valuation_integrality_spectral_2 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (u (l ^ j))) := by
  have hs := (Classical.choose_spec (exists_lifting_matrix_sequence (fun j => choose_approximate_solution C k y hk σ (l ^ j)) (chosen_sequence_is_coherent C k y hk l σ))) j
  exact hs.trans (congruent_matrices_map_compatible j _ _ (constrained_sequence_relation C σ.1 y _ _ (chosen_satisfies_condition C k y hk σ) hu (l ^ j) (pow_pos (Fact.out : l.Prime).pos _)))

theorem lift_is_multiplicative (l : ℕ) [Fact l.Prime] (σ τ : bounded_chart_structure k) :
    lift_to_p_adic_matrix C k y hk l (σ * τ) = lift_to_p_adic_matrix C k y hk l σ * lift_to_p_adic_matrix C k y hk l τ := by
  have hm : C.is_Galois_equivariant_pair (σ * τ).1 y y (fun N => choose_approximate_solution C k y hk σ N * choose_approximate_solution C k y hk τ N) :=
    C.mul τ.1 σ.1 y y y _ _ (chosen_satisfies_condition C k y hk τ) (chosen_satisfies_condition C k y hk σ)
  apply matrix_p_adic_injectivity_valuation_integrality_spectral_2; intro j
  rw [lift_matches_approximation C k y hk l _ _ hm j]; simp only [map_mul]
  rw [lift_matches_approximation C k y hk l σ _ (chosen_satisfies_condition C k y hk σ) j, lift_matches_approximation C k y hk l τ _ (chosen_satisfies_condition C k y hk τ) j]

theorem galois_rep_identity_on_one (l : ℕ) [Fact l.Prime] : lift_to_p_adic_matrix C k y hk l 1 = 1 := by
  have hm : C.is_Galois_equivariant_pair (1 : bounded_chart_structure k).1 y y (fun _ => 1) :=
    (C.one y hk.1 y _).mpr ⟨1, Subgroup.one_mem _, by simp [multiplicative_action_instance], fun N _ => fun i j => by simp⟩
  apply matrix_p_adic_injectivity_valuation_integrality_spectral_2; intro j
  rw [lift_matches_approximation C k y hk l _ _ hm j]; simp

theorem galois_rep_padic_integrality (l : ℕ) [Fact l.Prime] (σ : bounded_chart_structure k) (i : Fin D.n) : commutes_with_adjoint_action D.L ℤ_[l] (lift_to_p_adic_matrix C k y hk l σ) i := by
  unfold commutes_with_adjoint_action
  apply matrix_p_adic_injectivity_valuation_integrality_spectral_2; intro j
  rw [commutation_property_iff_mapped, lift_matches_approximation C k y hk l σ _ (chosen_satisfies_condition C k y hk σ) j, map_truncation_commutes, ← commutation_property_iff_mapped, ← map_truncation_commutes,
    ← map_truncation_commutes]
  exact congruent_matrices_map_compatible j _ _ ((C.wf _ _ _ _ (chosen_satisfies_condition C k y hk σ)).2.2.2.2 (l ^ j)
    (pow_pos (Fact.out : l.Prime).pos _) (Pi.single i 1)).1

def galois_rep_padic_hom (l : ℕ) [Fact l.Prime] : bounded_chart_structure k →* sq_matrix D.n ℚ_[l] where
  toFun σ := (PadicInt.Coe.ringHom).mapMatrix (lift_to_p_adic_matrix C k y hk l σ)
  map_one' := by simp only [galois_rep_identity_on_one, map_one]
  map_mul' σ τ := by simp only [lift_is_multiplicative, map_mul]

theorem galois_rep_coeq_padic_int (l : ℕ) [Fact l.Prime] (σ : bounded_chart_structure k) (a b : Fin D.n) :
    galois_rep_padic_hom C k y hk l σ a b = ((lift_to_p_adic_matrix C k y hk l σ a b : ℤ_[l]) : ℚ_[l]) := rfl

theorem galois_rep_padic_int_valued (l : ℕ) [Fact l.Prime] (σ : bounded_chart_structure k) : unitary_condition D.L (galois_rep_padic_hom C k y hk l σ) := by
  have h1 : galois_rep_padic_hom C k y hk l σ * galois_rep_padic_hom C k y hk l σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : galois_rep_padic_hom C k y hk l σ⁻¹ * galois_rep_padic_hom C k y hk l σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨⟨⟨⟨_, _, h1, h2⟩, rfl⟩, fun x => ?_⟩, fun a b => ?_, fun a b => ?_⟩
  · apply commutation_extends_to_all_vectors
    intro i
    exact (commutation_property_iff_mapped D.L PadicInt.Coe.ringHom _ i).mp (congrArg _ (galois_rep_padic_integrality C k y hk l σ i))
  · rw [galois_rep_coeq_padic_int, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  · rw [Matrix.inv_eq_right_inv h1, galois_rep_coeq_padic_int, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _

theorem galois_rep_approximation_bound (l : ℕ) [Fact l.Prime] (σ : bounded_chart_structure k) (u : ℕ → sq_matrix D.n ℤ) (hu : C.is_Galois_equivariant_pair σ.1 y y u) (N : ℕ) (hN : 0 < N) :
    abs_val_le_pow ‖(N : ℚ_[l])‖ (galois_rep_padic_hom C k y hk l σ - E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat (u N))) := by
  obtain ⟨e, -, hle, hnorm⟩ := norm_bound_from_power (l := l) N hN
  intro a b
  have h_p_divides : (galois_rep_padic_hom C k y hk l σ - E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat (u N)) : sq_matrix D.n ℚ_[l]) a b =
      ((lift_to_p_adic_matrix C k y hk l σ a b - ((u N a b : ℤ) : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
    rw [Matrix.sub_apply, galois_rep_coeq_padic_int]
    simp [E.theta_linear_map, frobenius_lift_framework.map_int_to_rat, Matrix.map_apply]
  rw [h_p_divides]
  apply hnorm
  have h1 : ‖lift_to_p_adic_matrix C k y hk l σ a b - ((u (l ^ e) a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e : ℤ)) := by
    have := congrFun (congrFun (lift_matches_approximation C k y hk l σ u hu e) a) b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    exact (p_adic_reduction_eq_iff_norm e _ _).mp this
  have h2 : ‖((u (l ^ e) a b - u N a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e : ℤ)) := by
    rw [PadicInt.norm_int_le_pow_iff_dvd]
    have := (C.wf _ _ _ _ hu).2.2.2.1 (l ^ e) N hN hle a b
    rw [Matrix.sub_apply] at this; exact_mod_cast this
  have : lift_to_p_adic_matrix C k y hk l σ a b - ((u N a b : ℤ) : ℤ_[l]) =
      (lift_to_p_adic_matrix C k y hk l σ a b - ((u (l ^ e) a b : ℤ) : ℤ_[l])) + ((u (l ^ e) a b - u N a b : ℤ) : ℤ_[l]) := by
    push_cast; ring
  rw [this]
  exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)

end build

section cocycle_ray_open

theorem galois_group_countable {D : data_bundle_almost_complex_lattice_automorphic} : Countable (gl_int D.n) := by
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  exact Function.Injective.countable (f := Units.val) fun a b h => Units.ext h

theorem fixes_element_in_galois_subgroup (k : E.vector_field_and_frame_conditions) (σ : fixed_weight_structure) (h : ∀ a ∈ k, σ a = a) : σ ∈ bounded_chart_structure k :=
  (mem_fixingSubgroup_iff fixed_weight_structure).mpr fun a ha => h a ha

theorem exists_finite_dim_subfield_approx {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (k : E.vector_field_and_frame_conditions) (y : vec_2 D.n ℝ) (hk : C.monotone_predicate_le k y) (N : ℕ) (hN : 0 < N) :
    ∃ k' : E.vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ ∀ σ ∈ bounded_chart_structure k', ∃ u, C.is_Galois_equivariant_pair σ y y u ∧ congruent_mod_n N (u N) 1 := by
  have hM : 0 < 3 * N := by omega
  have h3 : 3 ∣ 3 * N := dvd_mul_right 3 N
  have hy := hk.1
  have hb := C.base (3 * N) hM h3
  have hx : C.θ (3 * N) y ≠ 0 := hb.1.model.ne y hy
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx
  replace hc₀ : C.θ (3 * N) y c₀ ≠ 0 := hc₀
  haveI : FiniteDimensional ℚ k := hk.2.1
  have h_root_of_unity_2 : IsIntegral ℚ (C.ζ (3 * N)) := hb.2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact h_root_of_unity_2)
  set E' : E.vector_field_and_frame_conditions := k ⊔ IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ) with h_k_exists_3
  haveI inst_finite_dim : FiniteDimensional ℚ E' := IntermediateField.finiteDimensional_sup _ _
  have h_k_le_card : ∀ a ∈ k, a ∈ E' := fun a ha => (le_sup_left : k ≤ E') ha
  have h_prim_root : C.ζ (3 * N) ∈ E' :=
    (le_sup_right : IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ) ≤ E') (IntermediateField.subset_adjoin _ _ rfl)
  haveI h_ce_upper : Countable E' := (Module.finBasis ℚ E').equivFun.injective.countable
  have h_factorization_13 : Countable E'.toSubfield := h_ce_upper
  haveI := galois_group_countable (D := D)
  have h_intro := matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main
  set ρ : Fin (C.r (3 * N)) → ℂ := fun c => C.θ (3 * N) y c / C.θ (3 * N) y c₀ with hρ
  have h_stability : ∀ c, {z | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E'.toSubfield, σ e = e) ∧ z = σ (ρ c)}.Countable := by
    intro c
    apply (Set.countable_range (fun γ : gl_int D.n => C.θ (3 * N) (multiplicative_action_instance γ y) c / C.θ (3 * N) (multiplicative_action_instance γ y) c₀)).mono
    rintro z ⟨σ, hσ, rfl⟩
    have h_sigma_lower_bound_2 : (σ : fixed_weight_structure) ∈ bounded_chart_structure k := fixes_element_in_galois_subgroup k σ fun a ha => hσ a (h_k_le_card a ha)
    obtain ⟨u₀, h_u0_le_u, -⟩ := existence_unit_mod_three_field C k y hk ⟨σ, h_sigma_lower_bound_2⟩
    have hζ : σ (C.ζ (3 * N)) = C.ζ (3 * N) := hσ _ h_prim_root
    obtain ⟨hex, hconj⟩ := C.ex (3 * N) σ hM h3 hζ
    obtain ⟨y', u, hu, hcg⟩ := hex y hy
    have hc := hconj y y' u hu hcg
    obtain ⟨v, boolean_component_weight, -⟩ := C.inv σ y y u₀ h_u0_le_u
    have hm := C.mul σ.symm σ y y y' v u boolean_component_weight hu
    rw [RingEquiv.symm_trans_self] at hm
    obtain ⟨γ, -, h_dist_bound_5, -⟩ := (C.one y hy y' _).mp hm
    refine ⟨γ, ?_⟩
    obtain ⟨s, hs, hθ⟩ := hc.2.2
    show C.θ (3 * N) (multiplicative_action_instance γ y) c / C.θ (3 * N) (multiplicative_action_instance γ y) c₀ = σ (ρ c)
    rw [← h_dist_bound_5, hθ]
    simp only [Pi.smul_apply, smul_eq_mul, hρ, map_div₀]
    exact mul_div_mul_left _ _ hs
  have hint : ∀ c, IsIntegral ℚ (ρ c) := by
    intro c
    have h1 : IsAlgebraic E'.toSubfield (ρ c) := (h_intro E'.toSubfield h_factorization_13).2.1 _ (h_stability c)
    have h2 : IsAlgebraic E' (ρ c) := h1
    haveI : Algebra.IsIntegral ℚ E' := Algebra.IsIntegral.of_finite ℚ E'
    exact isIntegral_trans (R := ℚ) (A := E') _ h2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range ρ)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro z ⟨c, rfl⟩; exact hint c)
  refine ⟨E' ⊔ IntermediateField.adjoin ℚ (Set.range ρ), IntermediateField.finiteDimensional_sup _ _, fun σ hσ => ?_⟩
  have hfix : ∀ a ∈ E' ⊔ IntermediateField.adjoin ℚ (Set.range ρ), σ a = a := fun a ha =>
    (mem_fixingSubgroup_iff fixed_weight_structure).mp hσ a ha
  have hfE : ∀ a ∈ E', σ a = a := fun a ha => hfix a ((le_sup_left : E' ≤ _) ha)
  have h_third_component_5 : ∀ c, σ (ρ c) = ρ c := fun c =>
    hfix _ ((le_sup_right : IntermediateField.adjoin ℚ (Set.range ρ) ≤ _) (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
  have hr : ∀ i j, σ (C.θ (3 * N) y i / C.θ (3 * N) y j) = C.θ (3 * N) y i / C.θ (3 * N) y j := by
    intro i j
    have e : C.θ (3 * N) y i / C.θ (3 * N) y j = ρ i / ρ j := by
      simp only [hρ]; rw [div_div_div_cancel_right₀ hc₀]
    rw [e, map_div₀, h_third_component_5, h_third_component_5]
  obtain ⟨u, hu, hcg⟩ := existence_unit_mod_three C σ y hy (3 * N) hM h3 (hfE _ h_prim_root) hr
  refine ⟨u, hu, ?_⟩
  have hw := (C.wf _ _ _ _ hu).2.2.2.1 N (3 * N) hM (dvd_mul_left N 3)
  exact relation_trans_valuation_integrality_spectral N _ _ _ hw (congruence_divisor_transfer N (3 * N) (dvd_mul_left N 3) _ _ hcg)

end cocycle_ray_open

def construct_p_adic_rep_package {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (k : E.vector_field_and_frame_conditions) (y : vec_2 D.n ℝ) (hk : C.monotone_predicate_le k y) : galois_representation_structure_valuation_integrality_spectral C k y where
  ϱ l _ := galois_rep_padic_hom C k y hk l
  ex σ := ⟨_, chosen_satisfies_condition C k y hk σ⟩
  lim σ u hu l _ := ⟨galois_rep_padic_int_valued C k y hk l σ, fun N hN => galois_rep_approximation_bound C k y hk l σ u hu N hN⟩
  cocycle_ray_open N hN := exists_finite_dim_subfield_approx C k y hk N hN

theorem main_existence_theorem_valuation_integrality_spectral : galois_representation_existence := fun _ C k y hk => ⟨construct_p_adic_rep_package C k y hk⟩

end almost_complex_lattice_automorphic.valuation_integrality_spectral
