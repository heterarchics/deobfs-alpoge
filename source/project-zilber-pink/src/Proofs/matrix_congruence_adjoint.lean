import Mathlib
import Proofs.galois_subgroup_conditions
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix
open lie_adjugation_intertwining (unitary_condition abs_val_le_pow)

theorem matrix_congruence_mod_N_iff {n : ℕ} (N : ℕ) (A B : sq_matrix n ℤ) :
    congruent_mod_n N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]; simpa [Matrix.sub_apply] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm] at this; simpa [Matrix.sub_apply] using this

theorem ad_intertwining_and_congruence (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (γ : gl_int D.n) (h : γ ∈ D.tag_of M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ congruent_mod_n M γ.1 1 := by
  unfold data_bundle_almost_complex_lattice_automorphic.tag_of at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1.1, hx.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun a => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, hy.1 a, ← Matrix.mul_assoc, hx.1, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rw [matrix_congruence_mod_N_iff] at hx hy ⊢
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
    · rw [matrix_congruence_mod_N_iff] at hx ⊢
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have := congrArg (Int.castRingHom (ZMod M)).mapMatrix h2
      rw [map_mul, hx.2, map_one, mul_one] at this; rw [map_one]; exact this

theorem scalar_mod3_implies_nonzero_det {n : ℕ} (S : sq_matrix n ℤ) (m : ℕ) (h3 : ¬ 3 ∣ m)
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

theorem right_cancellation_nonzero_det_valuation_integrality_spectral {n : ℕ} (A S : sq_matrix n ℤ) (hd : S.det ≠ 0) (h : A * S = 0) : A = 0 := by
  have : A * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at this
  exact (smul_eq_zero.mp this).resolve_left hd

theorem three_times_zero_in_zmod3 {n : ℕ} (Y : sq_matrix n (ZMod 3)) : (3 : ℤ) • Y = 0 := by
  have h : (3 : ZMod 3) = 0 := rfl
  ext i j; simp [zsmul_eq_mul, h]

theorem cube_root_one_implies_one_mod3 {n : ℕ} (δ : gl_int n) (h1 : congruent_mod_n 3 δ.1 1) (h3 : δ ^ 3 = 1) : δ = 1 := by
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
    apply scalar_mod3_implies_nonzero_det _ 1 (by norm_num)
    rw [map_add, map_add, map_zsmul, map_zsmul, three_times_zero_in_zmod3, three_times_zero_in_zmod3, map_one]; simp
  have hB0 := right_cancellation_nonzero_det_valuation_integrality_spectral _ _ hd hE
  apply Units.ext; rw [hB, hB0]; simp

theorem prime_order_root_of_unity_is_one {n : ℕ} (γ : gl_int n) (h1 : congruent_mod_n 3 γ.1 1) : ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hγ
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hδ : γ ^ m' = 1 := by
        apply cube_root_one_implies_one_mod3
        · rw [matrix_congruence_mod_N_iff] at h1 ⊢; rw [Units.val_pow_eq_pow_val, map_pow, h1, map_one, one_pow]
        · rw [← pow_mul, mul_comm]; exact hγ
      exact ih m' (by omega) (by omega) hδ
    · have hS := mul_geom_sum γ.1 m
      rw [← Units.val_pow_eq_pow_val, hγ, Units.val_one, sub_self] at hS
      have hd := scalar_mod3_implies_nonzero_det (∑ i ∈ Finset.range m, γ.1 ^ i) m h3 (by
        rw [matrix_congruence_mod_N_iff, map_one] at h1
        rw [map_sum]; simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul])
      exact Units.ext (sub_eq_zero.mp (right_cancellation_nonzero_det_valuation_integrality_spectral _ _ hd hS))

theorem ad_additive_valuation_integrality_spectral_3 {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (x z : vec_2 n R) :
    ad L R (x + z) = ad L R x + ad L R z := by
  unfold ad; simp [add_smul, Finset.sum_add_distrib]

theorem ad_smul_linear_valuation_integrality_spectral_3 {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (t : R) (x : vec_2 n R) :
    ad L R (t • x) = t • ad L R x := by
  unfold ad; simp [Finset.smul_sum, smul_smul]

theorem ad_commutes_with_ring_hom_valuation_integrality_spectral_3 {n : ℕ} (L : structure_alt_jac n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : vec_2 n R) :
    ad L S (f ∘ a) = f.mapMatrix (ad L R a) := by
  unfold ad; ext i j
  simp [Matrix.sum_apply, map_sum, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply]

def ad_linear_map_valuation_integrality_spectral_3 {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] : vec_2 n R →ₗ[R] sq_matrix n R where
  toFun := ad L R
  map_add' := ad_additive_valuation_integrality_spectral_3 L R
  map_smul' := ad_smul_linear_valuation_integrality_spectral_3 L R

theorem ad_intertwining_transfer {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (γ : sq_matrix n ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : vec_2 n R) :
    (Int.castRingHom R).mapMatrix γ * ad L R x =
      ad L R ((Int.castRingHom R).mapMatrix γ *ᵥ x) * (Int.castRingHom R).mapMatrix γ := by
  set g := (Int.castRingHom R).mapMatrix γ with hg
  have key : (LinearMap.mulLeft R g).comp (ad_linear_map_valuation_integrality_spectral_3 L R) =
      (LinearMap.mulRight R g).comp ((ad_linear_map_valuation_integrality_spectral_3 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, ad_linear_map_valuation_integrality_spectral_3, LinearMap.coe_mk, AddHom.coe_mk]
    have e : (Pi.single i 1 : vec_2 n R) = (Int.castRingHom R) ∘ (Pi.single i 1 : vec_2 n ℤ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    have e2 : g *ᵥ ((Int.castRingHom R) ∘ (Pi.single i 1 : vec_2 n ℤ)) = (Int.castRingHom R) ∘ (γ *ᵥ Pi.single i 1) := by
      ext j; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
    rw [e, e2, ad_commutes_with_ring_hom_valuation_integrality_spectral_3, ad_commutes_with_ring_hom_valuation_integrality_spectral_3, hg, ← map_mul, h, map_mul]
  have := congrArg (fun φ => φ x) key
  simpa [ad_linear_map_valuation_integrality_spectral_3] using this

theorem dot_product_via_adjugate_trace {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (x z : vec_2 n R) :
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

theorem quadratic_form_invariance_under_integer_map (D : data_bundle_almost_complex_lattice_automorphic) (δ : gl_int D.n) (hA : ∀ x, δ.1 * ad D.L ℤ x = ad D.L ℤ (δ.1 *ᵥ x) * δ.1)
    (y : vec_2 D.n ℝ) (hy : multiplicative_action_instance δ y = y) (x : vec_2 D.n ℝ) :
    ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x) ⬝ᵥ (D.real_quadratic_operator y *ᵥ ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x)) =
      x ⬝ᵥ (D.real_quadratic_operator y *ᵥ x) := by
  set g := (Int.castRingHom ℝ).mapMatrix δ.1 with hg
  set gi := (Int.castRingHom ℝ).mapMatrix (δ⁻¹).1 with hgi
  have h1 : g * gi = 1 := by rw [hg, hgi, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have h_coeff_bounded_2 := ad_intertwining_transfer D.L ℝ δ.1 hA
  have hgy : g *ᵥ y = y := hy
  have hcomm : g * ad D.L ℝ y = ad D.L ℝ y * g := by rw [h_coeff_bounded_2, hgy]
  have hconj : ∀ v, ad D.L ℝ (g *ᵥ v) = g * ad D.L ℝ v * gi := by
    intro v; rw [h_coeff_bounded_2, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hB : ∀ u v, (g *ᵥ u) ⬝ᵥ (transpose_relation D.L ℝ *ᵥ (g *ᵥ v)) = u ⬝ᵥ (transpose_relation D.L ℝ *ᵥ v) := by
    intro u v
    rw [dot_product_via_adjugate_trace, dot_product_via_adjugate_trace, hconj, hconj]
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

theorem posdef_lower_bound_valuation_integrality_spectral_3 {n : ℕ} (P : sq_matrix n ℝ) (hP : P.PosDef) :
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

theorem bounded_integer_matrix_is_torsion {n : ℕ} (γ : gl_int n) (B : ℕ) (hB : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ B) :
    ∃ m, 0 < m ∧ γ ^ m = 1 := by
  have hS : (Set.range (fun f : Fin n → Fin n → Finset.Icc (-(B : ℤ)) B => (Matrix.of fun i j => (f i j : ℤ) : sq_matrix n ℤ))).Finite :=
    Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (γ ^ k).1)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨(γ ^ k).1 i j, Finset.mem_Icc.mpr (abs_le.mp (hB k i j))⟩, by ext; simp⟩)
  refine ⟨b - a, by omega, ?_⟩
  have h : γ ^ a = γ ^ b := Units.ext he
  rw [← Nat.add_sub_cancel' hab.le, pow_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem stabilizer_of_point_is_trivial (D : data_bundle_almost_complex_lattice_automorphic) (γ : gl_int D.n) (hγ : γ ∈ D.tag_of 3) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) (h : multiplicative_action_instance γ y = y) :
    γ = 1 := by
  have h3 := (ad_intertwining_and_congruence D 3 γ hγ).2
  have h_cone_admissibility : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨c, hc, hQ⟩ := posdef_lower_bound_valuation_integrality_spectral_3 (D.real_quadratic_operator y) h_cone_admissibility.2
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
    have hl := (ad_intertwining_and_congruence D 3 (γ ^ k) (Subgroup.pow_mem _ hγ k)).1
    have hq := quadratic_form_invariance_under_integer_map D (γ ^ k) hl y (house_pow_le_pow_house k) (Pi.single j 1)
    set v := (Int.castRingHom ℝ).mapMatrix (γ ^ k).1 *ᵥ Pi.single j 1
    have tendsto_v : v i = ((γ ^ k).1 i j : ℝ) := by simp [v, Matrix.mulVec_single, RingHom.mapMatrix_apply]
    have h1 := hQ v
    rw [hq] at h1
    have v_none_eq_x : |v i| ≤ ‖v‖ := by have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this
    have hj : (Pi.single j 1 : vec_2 D.n ℝ) ⬝ᵥ (D.real_quadratic_operator y *ᵥ Pi.single j 1) / c ≤ T := by
      apply Finset.single_le_sum (f := fun j => (Pi.single j 1 : vec_2 D.n ℝ) ⬝ᵥ (D.real_quadratic_operator y *ᵥ Pi.single j 1) / c)
        (fun j _ => div_nonneg (le_of_lt (by
          have := hQ (Pi.single j 1); have hp := posdef_lower_bound_valuation_integrality_spectral_3 (D.real_quadratic_operator y) h_cone_admissibility.2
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
  obtain ⟨m, hm, h_card_sum_2⟩ := bounded_integer_matrix_is_torsion γ _ hb
  exact prime_order_root_of_unity_is_one γ h3 m hm h_card_sum_2

section padic
variable {l : ℕ} [Fact l.Prime]

abbrev p_adic_reduction_map_valuation_integrality_spectral_3 (l : ℕ) [Fact l.Prime] (j : ℕ) : ℤ_[l] →+* ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ j} :=
  Ideal.Quotient.mk _

theorem p_adic_reduction_norm_characterization (j : ℕ) (a b : ℤ_[l]) : p_adic_reduction_map_valuation_integrality_spectral_3 l j a = p_adic_reduction_map_valuation_integrality_spectral_3 l j b ↔ ‖a - b‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Ideal.Quotient.eq, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem int_congruence_implies_p_adic_reduction (j : ℕ) (a b : ℤ) (h : ((l ^ j : ℕ) : ℤ) ∣ a - b) : p_adic_reduction_map_valuation_integrality_spectral_3 l j (a : ℤ_[l]) = p_adic_reduction_map_valuation_integrality_spectral_3 l j b := by
  rw [p_adic_reduction_norm_characterization, ← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd]; exact_mod_cast h

theorem l_gt_one_valuation_integrality_spectral : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt

theorem p_adic_zero_detection_valuation_integrality_spectral_3 (a : ℤ_[l]) (h : ∀ j, p_adic_reduction_map_valuation_integrality_spectral_3 l j a = p_adic_reduction_map_valuation_integrality_spectral_3 l j 0) : a = 0 := by
  have hb : ∀ j : ℕ, ‖a‖ ≤ ((l : ℝ)⁻¹) ^ j := fun j => by
    have := (p_adic_reduction_norm_characterization j a 0).mp (h j); rw [sub_zero] at this; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  have ht : Filter.Tendsto (fun j : ℕ => ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ l_gt_one_valuation_integrality_spectral)
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem matrix_p_adic_injectivity_valuation_integrality_spectral_3 {n : ℕ} (A B : sq_matrix n ℤ_[l]) (h : ∀ j, (p_adic_reduction_map_valuation_integrality_spectral_3 l j).mapMatrix A = (p_adic_reduction_map_valuation_integrality_spectral_3 l j).mapMatrix B) :
    A = B := by
  ext a b; rw [← sub_eq_zero]; apply p_adic_zero_detection_valuation_integrality_spectral_3; intro j; rw [map_sub, map_zero, sub_eq_zero]
  exact congrFun (congrFun (h j) a) b

theorem int_matrix_congruence_preserves_p_adic_reduction {n : ℕ} (j : ℕ) (A B : sq_matrix n ℤ) (h : congruent_mod_n (l ^ j) A B) :
    (p_adic_reduction_map_valuation_integrality_spectral_3 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      (p_adic_reduction_map_valuation_integrality_spectral_3 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix B) := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  apply int_congruence_implies_p_adic_reduction; simpa [Matrix.sub_apply] using h a b

theorem p_adic_limit_exists (s : ℕ → ℤ) (hs : ∀ j j', j ≤ j' → ((l ^ j : ℕ) : ℤ) ∣ s j' - s j) :
    ∃ z : ℤ_[l], ∀ j, p_adic_reduction_map_valuation_integrality_spectral_3 l j z = p_adic_reduction_map_valuation_integrality_spectral_3 l j (s j) := by
  have hc : CauchySeq (fun j => (s j : ℤ_[l])) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (l_gt_one_valuation_integrality_spectral (l := l)))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, ← Int.cast_sub]
    have : ‖((s m - s N : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs N m hm)
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this; linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun j => (p_adic_reduction_norm_characterization j _ _).mpr ?_⟩
  have ht : Filter.Tendsto (fun m => ‖(s m : ℤ_[l]) - s j‖) Filter.atTop (nhds ‖z - s j‖) :=
    (hz.sub_const _).norm
  apply le_of_tendsto ht
  rw [Filter.eventually_atTop]; refine ⟨j, fun m hm => ?_⟩
  rw [← Int.cast_sub]; exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs j m hm)

theorem matrix_p_adic_limit_exists_valuation_integrality_spectral {n : ℕ} (v : ℕ → sq_matrix n ℤ) (boolean_component_weight : ∀ j j', j ≤ j' → congruent_mod_n (l ^ j) (v j) (v j')) :
    ∃ Z : sq_matrix n ℤ_[l], ∀ j, (p_adic_reduction_map_valuation_integrality_spectral_3 l j).mapMatrix Z = (p_adic_reduction_map_valuation_integrality_spectral_3 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (v j)) := by
  have H : ∀ a b, ∃ z : ℤ_[l], ∀ j, p_adic_reduction_map_valuation_integrality_spectral_3 l j z = p_adic_reduction_map_valuation_integrality_spectral_3 l j (v j a b) := fun a b =>
    p_adic_limit_exists (fun j => v j a b) (fun j j' h => by
      have := boolean_component_weight j j' h a b; rw [Matrix.sub_apply] at this; rw [dvd_sub_comm]; exact this)
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using H
  refine ⟨Matrix.of Z, fun j => ?_⟩
  ext a b; simpa [RingHom.mapMatrix_apply] using one_point_weighted_sum_probabilistic_independence_bounds a b j

theorem p_adic_norm_bound_for_natural (N : ℕ) (hN : 0 < N) : ∃ e : ℕ, e ∣ e ∧ l ^ e ∣ N ∧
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

def commutation_property_def (R : Type) [CommRing R] (g : sq_matrix n R) (i : Fin n) : Prop :=
  g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g

theorem ring_hom_map_single_eq_single {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin n) :
    f ∘ (Pi.single i 1 : vec_2 n R) = Pi.single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem ring_hom_map_matrix_mul_vec_commutes {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : sq_matrix n R) (v : vec_2 n R) :
    f ∘ (M *ᵥ v) = f.mapMatrix M *ᵥ (f ∘ v) := funext fun i => RingHom.map_mulVec f M v i

theorem map_matrix_adjugate_iff_eigenvalue {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : sq_matrix n R) (i : Fin n) :
    f.mapMatrix (g * ad L R (Pi.single i 1)) = f.mapMatrix (ad L R (g *ᵥ Pi.single i 1) * g) ↔
      commutation_property_def L S (f.mapMatrix g) i := by
  unfold commutation_property_def
  rw [map_mul, map_mul, ← ad_commutes_with_ring_hom_valuation_integrality_spectral_3, ← ad_commutes_with_ring_hom_valuation_integrality_spectral_3, ring_hom_map_matrix_mul_vec_commutes, ring_hom_map_single_eq_single]

theorem adjugate_mul_eq_mul_adjugate_of_eigenvalue (R : Type) [CommRing R] (g : sq_matrix n R) (hb : ∀ i, commutation_property_def L R g i) (x : vec_2 n R) :
    g * ad L R x = ad L R (g *ᵥ x) * g := by
  have key : (LinearMap.mulLeft R g).comp (ad_linear_map_valuation_integrality_spectral_3 L R) =
      (LinearMap.mulRight R g).comp ((ad_linear_map_valuation_integrality_spectral_3 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, ad_linear_map_valuation_integrality_spectral_3, LinearMap.coe_mk, AddHom.coe_mk]
    exact hb i
  have := congrArg (fun φ => φ x) key
  simpa [ad_linear_map_valuation_integrality_spectral_3] using this
end commutator_span

section ub
variable {l : ℕ} [Fact l.Prime]

theorem norm_sum_bounded_by_max {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem spectral_norm_mul {n : ℕ} (X Y : sq_matrix n ℚ_[l]) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : abs_val_le_pow a X) (hY : abs_val_le_pow b Y) :
    abs_val_le_pow (a * b) (X * Y) := by
  intro i j; rw [Matrix.mul_apply]
  apply norm_sum_bounded_by_max _ _ _ (mul_nonneg ha hb); intro k _
  rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha

theorem spectral_norm_add {n : ℕ} (X Y : sq_matrix n ℚ_[l]) (a b : ℝ) (hX : abs_val_le_pow a X) (hY : abs_val_le_pow b Y) : abs_val_le_pow (max a b) (X + Y) := by
  intro i j; rw [Matrix.add_apply]; exact (Padic.nonarchimedean _ _).trans (max_le_max (hX i j) (hY i j))

theorem spectral_norm_sub {n : ℕ} (X Y : sq_matrix n ℚ_[l]) (a b : ℝ) (hX : abs_val_le_pow a X) (hY : abs_val_le_pow b Y) : abs_val_le_pow (max a b) (X - Y) := by
  intro i j; rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le_max (hX i j) (by rw [norm_neg]; exact hY i j))

theorem spectral_norm_monotone {n : ℕ} (X : sq_matrix n ℚ_[l]) (a b : ℝ) (h : a ≤ b) (hX : abs_val_le_pow a X) : abs_val_le_pow b X :=
  fun i j => (hX i j).trans h

theorem spectral_norm_one_le_one {n : ℕ} : abs_val_le_pow 1 (1 : sq_matrix n ℚ_[l]) := by
  intro i j; by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem spectral_norm_pow_le_one {n : ℕ} (X : sq_matrix n ℚ_[l]) (hX : abs_val_le_pow 1 X) : ∀ m : ℕ, abs_val_le_pow 1 (X ^ m) := by
  intro m; induction m with
  | zero => simpa using spectral_norm_one_le_one
  | succ m ih => rw [pow_succ]; simpa using spectral_norm_mul _ _ 1 1 zero_le_one zero_le_one ih hX

theorem spectral_norm_pow_diff_bound {n : ℕ} (X Y : sq_matrix n ℚ_[l]) (ε : ℝ) (hε : 0 ≤ ε) (hX : abs_val_le_pow 1 X) (hY : abs_val_le_pow 1 Y) (h : abs_val_le_pow ε (X - Y)) :
    ∀ m : ℕ, abs_val_le_pow ε (X ^ m - Y ^ m) := by
  intro m; induction m with
  | zero => intro i j; simp [hε]
  | succ m ih =>
    have e : X ^ (m + 1) - Y ^ (m + 1) = X ^ m * (X - Y) + (X ^ m - Y ^ m) * Y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [e]
    have h1 := spectral_norm_mul _ _ 1 ε zero_le_one hε (spectral_norm_pow_le_one X hX m) h
    have h2 := spectral_norm_mul _ _ ε 1 hε zero_le_one ih hY
    rw [one_mul] at h1; rw [mul_one] at h2
    simpa using spectral_norm_add _ _ _ _ h1 h2

theorem spectral_norm_decay_implies_zero {n : ℕ} (T : sq_matrix n ℚ_[l]) (C : ℝ) (h : ∀ j : ℕ, abs_val_le_pow (C * (l : ℝ) ^ (-(j : ℤ))) T) : T = 0 := by
  ext a b
  have ht : Filter.Tendsto (fun j : ℕ => C * ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ l_gt_one_valuation_integrality_spectral)).const_mul C
  rw [mul_zero] at ht
  have hb : ∀ j : ℕ, ‖T a b‖ ≤ C * ((l : ℝ)⁻¹) ^ j := fun j => by
    have := h j a b; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem spectral_norm_mul_vec_bound {n : ℕ} (X : sq_matrix n ℚ_[l]) (u : vec_2 n ℚ_[l]) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : abs_val_le_pow a X)
    (hu : ∀ i, ‖u i‖ ≤ b) : ∀ i, ‖(X *ᵥ u) i‖ ≤ a * b := by
  intro i; simp only [Matrix.mulVec, dotProduct]
  apply norm_sum_bounded_by_max _ _ _ (mul_nonneg ha hb); intro k _
  rw [norm_mul]; exact mul_le_mul (hX i k) (hu k) (norm_nonneg _) ha

theorem p_adic_norm_three_pow_l (j : ℕ) : ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Nat.cast_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
  have : ‖((3 : ℕ) : ℚ_[l])‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := l) 3; simpa using this
  calc ‖((3 : ℕ) : ℚ_[l])‖ * (l : ℝ) ^ (-(j : ℤ)) ≤ 1 * (l : ℝ) ^ (-(j : ℤ)) := by gcongr
    _ = _ := one_mul _
end ub

theorem exists_common_denominator_valuation_integrality_spectral {ι : Type} [Fintype ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ g : ι → ℤ, ∀ i, (g i : ℚ) = d * f i := by
  classical
  have hd : ∀ i, ∃ q : ℕ, (∏ j, (f j).den) = (f i).den * q := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose q hq using hd
  refine ⟨∏ i, (f i).den, Finset.prod_pos fun i _ => (f i).den_pos, fun i => (q i : ℤ) * (f i).num, fun i => ?_⟩
  have e1 : ((f i).num : ℚ) = f i * (f i).den := (Rat.mul_den_eq_num (f i)).symm
  have e2 : ((∏ j, (f j).den : ℕ) : ℚ) = (f i).den * q i := by exact_mod_cast hq i
  rw [e2]; push_cast [e1]; ring

theorem triple_scaled_eigenvector_is_zero {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → ℤ) (G : Matrix ι ι ℤ) (h : τ = (3 : ℤ) • (G *ᵥ τ)) : τ = 0 := by
  have hk : ∀ k : ℕ, τ = ((3 : ℤ) ^ k) • (G ^ k *ᵥ τ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [h, ih]
      rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← pow_succ', ← pow_succ']
  funext i
  have h_forall_k_j : ((3 : ℤ) ^ (τ i).natAbs) ∣ τ i := by
    have := congrFun (hk (τ i).natAbs) i
    rw [Pi.smul_apply, smul_eq_mul] at this
    exact ⟨_, this⟩
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h_forall_k_j
  rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num)

theorem mod3_lift_decomposition {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℤ)
    (h : (Int.castRingHom (ZMod 3)).mapMatrix A = (Int.castRingHom (ZMod 3)).mapMatrix B) :
    A = B + (3 : ℤ) • Matrix.of fun a b => (A - B) a b / 3 := by
  ext a b
  have e := congrFun (congrFun h a) b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at e
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.sub_apply]
  rw [Int.mul_ediv_cancel' (by rw [dvd_sub_comm]; exact_mod_cast e)]; ring

theorem mod3_identity_cubic_implies_fixed {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : Matrix ι ι ℤ)
    (hψ : (Int.castRingHom (ZMod 3)).mapMatrix ψ = 1) (v : ι → ℤ) (h3 : ψ ^ 3 *ᵥ v = v) : ψ *ᵥ v = v := by
  have hB := mod3_lift_decomposition ψ 1 (by rw [hψ, map_one])
  set B := Matrix.of fun a b => (ψ - 1) a b / 3
  have hE : ψ ^ 3 - 1 = (9 : ℤ) • ((1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) * B) := by rw [hB]; noncomm_ring
  have h0 : (ψ ^ 3 - 1) *ᵥ v = 0 := by rw [Matrix.sub_mulVec, h3, Matrix.one_mulVec, sub_self]
  rw [hE, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h0
  have h1 : (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) *ᵥ (B *ᵥ v) = 0 := by
    have := (smul_eq_zero.mp h0).resolve_left (by norm_num); exact this
  have hw : B *ᵥ v = (3 : ℤ) • ((-(B + B ^ 2)) *ᵥ (B *ᵥ v)) := by
    funext i
    have const_integrable := congrFun h1 i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at const_integrable
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
    linear_combination const_integrable
  have hw0 := triple_scaled_eigenvector_is_zero _ _ hw
  rw [hB, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hw0, smul_zero, add_zero]

theorem mod3_identity_power_implies_fixed {ι : Type} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℤ)
    (hg : (Int.castRingHom (ZMod 3)).mapMatrix g = 1) (v : ι → ℤ) : ∀ m : ℕ, 0 < m → g ^ m *ᵥ v = v → g *ᵥ v = v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm boolean_component_weight
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hψ : (Int.castRingHom (ZMod 3)).mapMatrix (g ^ m') = 1 := by rw [map_pow, hg, one_pow]
      have h1 := mod3_identity_cubic_implies_fixed (g ^ m') hψ v (by rw [← pow_mul, mul_comm]; exact boolean_component_weight)
      exact ih m' (by omega) (by omega) h1
    · have hS := mod3_lift_decomposition (∑ i ∈ Finset.range m, g ^ i) ((m : ℤ) • 1) (by
        rw [map_sum, map_zsmul, map_one]; simp only [map_pow, hg, one_pow, Finset.sum_const, Finset.card_range]
        rw [natCast_zsmul])
      set T := Matrix.of fun a b => (∑ i ∈ Finset.range m, g ^ i - (m : ℤ) • 1) a b / 3
      set τ := (g - 1) *ᵥ v
      have h0 : (∑ i ∈ Finset.range m, g ^ i) *ᵥ τ = 0 := by
        rw [Matrix.mulVec_mulVec, geom_sum_mul, Matrix.sub_mulVec, boolean_component_weight, Matrix.one_mulVec, sub_self]
      rw [hS, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (m : ℤ) * m = 1 + 3 * t := by
        have : ((m : ℤ) * m - 1) % 3 = 0 := by
          have m_ge_three : (m : ℤ) % 3 = 1 ∨ (m : ℤ) % 3 = 2 := by omega
          rcases m_ge_three with h | h <;> simp [Int.sub_emod, Int.mul_emod, h]
        exact ⟨((m : ℤ) * m - 1) / 3, by omega⟩
      have hτ : τ = (3 : ℤ) • ((-((m : ℤ) • T) - t • 1) *ᵥ τ) := by
        funext i
        have h_coeff_zero_7 := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h_coeff_zero_7
        simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
        linear_combination (m : ℤ) * h_coeff_zero_7 - τ i * ht
      have g_nonzero_tau := triple_scaled_eigenvector_is_zero _ _ hτ
      have : (g - 1) *ᵥ v = 0 := g_nonzero_tau
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this; exact this

section exists_commute

theorem ad_antisymmetry_valuation_integrality_spectral {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (x z : vec_2 n R) :
    ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  funext k
  simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [L.alt]; push_cast; ring

theorem matrix_eq_of_mul_eq {n : ℕ} {R : Type} [CommRing R] (A B : sq_matrix n R) (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := by
  ext i j; have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem real_matrix_eq_of_bilinear_form_eq {n : ℕ} (A B : sq_matrix n ℝ) (h : ∀ x z, x ⬝ᵥ (A *ᵥ z) = x ⬝ᵥ (B *ᵥ z)) : A = B := by
  ext i j; have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem rational_ad_commutes (D : data_bundle_almost_complex_lattice_automorphic) (ω : sq_matrix D.n ℚ) (hω : ω ∈ W.commutant_of_lie_element D) (R : Type) [Field R] [CharZero R] (x : vec_2 D.n R) :
    (Rat.castHom R).mapMatrix ω * ad D.L R x = ad D.L R x * (Rat.castHom R).mapMatrix ω := by
  set g := (Rat.castHom R).mapMatrix ω with hg
  have key : (LinearMap.mulLeft R g).comp (ad_linear_map_valuation_integrality_spectral_3 D.L R) = (LinearMap.mulRight R g).comp (ad_linear_map_valuation_integrality_spectral_3 D.L R) := by
    apply (Pi.basisFun R (Fin D.n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      ad_linear_map_valuation_integrality_spectral_3, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← ring_hom_map_single_eq_single (Rat.castHom R) i, ad_commutes_with_ring_hom_valuation_integrality_spectral_3, hg, ← map_mul, ← map_mul, hω]
  have := congrArg (fun φ => φ x) key
  simpa [ad_linear_map_valuation_integrality_spectral_3] using this

theorem rational_ad_action_identity (D : data_bundle_almost_complex_lattice_automorphic) (ω : sq_matrix D.n ℚ) (hω : ω ∈ W.commutant_of_lie_element D) (R : Type) [Field R] [CharZero R] (x : vec_2 D.n R) :
    ad D.L R ((Rat.castHom R).mapMatrix ω *ᵥ x) = (Rat.castHom R).mapMatrix ω * ad D.L R x := by
  apply matrix_eq_of_mul_eq; intro z
  rw [ad_antisymmetry_valuation_integrality_spectral, Matrix.mulVec_mulVec, ← rational_ad_commutes D ω hω R z, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ad_antisymmetry_valuation_integrality_spectral D.L R z x, Matrix.mulVec_neg, neg_neg]

theorem rational_transpose_commutes_with_y0 (D : data_bundle_almost_complex_lattice_automorphic) (ω : sq_matrix D.n ℚ) (hω : ω ∈ W.commutant_of_lie_element D) :
    ((Rat.castHom ℝ).mapMatrix ω)ᵀ * D.real_quadratic_operator D.y₀ = D.real_quadratic_operator D.y₀ * (Rat.castHom ℝ).mapMatrix ω := by
  set g := (Rat.castHom ℝ).mapMatrix ω with hg
  have hk : gᵀ * transpose_relation D.L ℝ = transpose_relation D.L ℝ * g := by
    apply real_matrix_eq_of_bilinear_form_eq; intro x z
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dot_product_via_adjugate_trace, dot_product_via_adjugate_trace, rational_ad_action_identity D ω hω ℝ, rational_ad_action_identity D ω hω ℝ, ← Matrix.mul_assoc, ← rational_ad_commutes D ω hω ℝ x,
      Matrix.mul_assoc]
  have hc := rational_ad_commutes D ω hω ℝ D.y₀
  rw [← hg] at hc
  have norm_inv_two_complex_le_one : g * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hc, Matrix.mul_assoc]
  unfold data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hk, Matrix.mul_assoc, norm_inv_two_complex_le_one, Matrix.mul_assoc]

theorem posdef_cholesky_decomposition_valuation_integrality_spectral {n : ℕ} (P : sq_matrix n ℝ) (hP : P.PosDef) : ∃ B integral_inverse_pair : sq_matrix n ℝ, Bᵀ * B = P ∧ B * integral_inverse_pair = 1 ∧ integral_inverse_pair * B = 1 := by
  classical
  set U := (hP.1.eigenvectorUnitary : sq_matrix n ℝ) with submatrix_def
  have extension_defect : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hP.1.eigenvectorUnitary.2
  have threshold_bound_indexing_construction : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hP.1.eigenvectorUnitary.2
  have hst : (star U)ᵀ = U := by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have exists_integer_valued_element_sharing_kernel := hP.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at exists_integer_valued_element_sharing_kernel
  set s : Fin n → ℝ := fun i => Real.sqrt (hP.1.eigenvalues i) with hs
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hP.eigenvalues_pos i)
  have hss : diagonal s * diagonal s = diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    simp [hs, Real.mul_self_sqrt (le_of_lt (hP.eigenvalues_pos i))]
  have hsi : diagonal s * diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; rw [← Matrix.diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have his : diagonal (fun i => (s i)⁻¹) * diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; rw [← Matrix.diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hs0 i).ne'
  refine ⟨diagonal s * star U, U * diagonal (fun i => (s i)⁻¹), ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hst, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal s),
      hss, ← Matrix.mul_assoc]
    exact exists_integer_valued_element_sharing_kernel.symm
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star U), threshold_bound_indexing_construction, Matrix.one_mul, hsi]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), his, Matrix.one_mul, extension_defect]

theorem commuting_matrix_entry_bound_valuation_integrality_spectral {n : ℕ} (P : sq_matrix n ℝ) (hP : P.PosDef) : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : sq_matrix n ℝ, Aᵀ * P = P * A →
    ∀ i j, |A i j| ≤ K * (1 + (A * A).trace) := by
  obtain ⟨B, integral_inverse_pair, h1, h2, h3⟩ := posdef_cholesky_decomposition_valuation_integrality_spectral P hP
  set cyclotomic_field_class : Fin n → Fin n → ℝ := fun i j => ∑ a, ∑ b, |integral_inverse_pair i a| * |B b j|
  have hKf : ∀ i j, 0 ≤ cyclotomic_field_class i j := fun i j => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨∑ i, ∑ j, cyclotomic_field_class i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hKf i j, fun A hA i j => ?_⟩
  set A' := B * A * integral_inverse_pair with hA'
  have h_inv_mul_b : integral_inverse_pairᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have e1 : Aᵀ * Bᵀ = Bᵀ * A' := by
    have this : Aᵀ * P * integral_inverse_pair = P * A * integral_inverse_pair := by rw [hA]
    rw [← h1] at this
    calc Aᵀ * Bᵀ = Aᵀ * (Bᵀ * B) * integral_inverse_pair := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = Bᵀ * B * A * integral_inverse_pair := this
      _ = Bᵀ * A' := by rw [hA']; simp only [Matrix.mul_assoc]
  have hsym : A'ᵀ = A' := by
    rw [hA', Matrix.transpose_mul, Matrix.transpose_mul, ← hA', e1, ← Matrix.mul_assoc, h_inv_mul_b, Matrix.one_mul]
  have pred_trace : (A * A).trace = (A' * A').trace := by
    have e2 : A' * A' = B * (A * A) * integral_inverse_pair := by
      rw [hA']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc integral_inverse_pair B, h3, Matrix.one_mul]
    rw [e2, Matrix.trace_mul_comm (B * (A * A)) integral_inverse_pair, ← Matrix.mul_assoc, h3, Matrix.one_mul]
  have hsq : ∀ a b, A' a b ^ 2 ≤ (A' * A').trace := by
    have e : (A' * A').trace = ∑ a, ∑ b, A' a b ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      have := congrFun (congrFun hsym a) b
      rw [Matrix.transpose_apply] at this; rw [this]; ring
    intro a b; rw [e]
    calc A' a b ^ 2 ≤ ∑ b', A' a b' ^ 2 :=
          Finset.single_le_sum (f := fun b' => A' a b' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      _ ≤ ∑ a', ∑ b', A' a' b' ^ 2 := Finset.single_le_sum (f := fun a' => ∑ b', A' a' b' ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have habs : ∀ a b, |A' a b| ≤ 1 + (A * A).trace := fun a b => by
    rw [pred_trace]; nlinarith [hsq a b, abs_nonneg (A' a b), sq_abs (A' a b), sq_nonneg (|A' a b| - 1)]
  have h_a_2 : A = integral_inverse_pair * A' * B := by
    rw [hA']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc integral_inverse_pair B, h3, Matrix.one_mul, Matrix.mul_one]
  have h_p_divides : A i j = ∑ a, ∑ b, integral_inverse_pair i a * A' a b * B b j := by
    conv_lhs => rw [h_a_2]
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hpos : 0 ≤ 1 + (A * A).trace := by linarith [habs i i, abs_nonneg (A' i i)]
  calc |A i j| ≤ ∑ a, ∑ b, |integral_inverse_pair i a| * |A' a b| * |B b j| := by
        rw [h_p_divides]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => by rw [abs_mul, abs_mul])))
    _ ≤ ∑ a, ∑ b, |integral_inverse_pair i a| * (1 + (A * A).trace) * |B b j| := by gcongr with a _ b _; exact habs a b
    _ = cyclotomic_field_class i j * (1 + (A * A).trace) := by
        simp only [cyclotomic_field_class, Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    _ ≤ (∑ i, ∑ j, cyclotomic_field_class i j) * (1 + (A * A).trace) := by
        apply mul_le_mul_of_nonneg_right _ hpos
        exact (Finset.single_le_sum (f := fun j => cyclotomic_field_class i j) (fun j _ => hKf i j) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, cyclotomic_field_class i j) (fun i _ => Finset.sum_nonneg fun j _ => hKf i j)
            (Finset.mem_univ i))
end exists_commute

section section_name_44

def kronecker_product_def {n : ℕ} (g gi : sq_matrix n ℤ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  Matrix.of fun p q => g p.1 q.1 * gi q.2 p.2

def flatten_matrix_valuation_integrality_spectral {n : ℕ} (Ω : sq_matrix n ℤ) : Fin n × Fin n → ℤ := fun p => Ω p.1 p.2

theorem kronecker_flatten_mul {n : ℕ} (g gi Ω : sq_matrix n ℤ) : kronecker_product_def g gi *ᵥ flatten_matrix_valuation_integrality_spectral Ω = flatten_matrix_valuation_integrality_spectral (g * Ω * gi) := by
  funext p
  simp only [kronecker_product_def, flatten_matrix_valuation_integrality_spectral, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring

theorem kronecker_flatten_pow {n : ℕ} (g gi : sq_matrix n ℤ) (k : ℕ) : ∀ Ω : sq_matrix n ℤ,
    kronecker_product_def g gi ^ k *ᵥ flatten_matrix_valuation_integrality_spectral Ω = flatten_matrix_valuation_integrality_spectral (g ^ k * Ω * gi ^ k) := by
  induction k with
  | zero => intro Ω; simp
  | succ k ih =>
    intro Ω
    rw [pow_succ, ← Matrix.mulVec_mulVec, kronecker_flatten_mul, ih, pow_succ g, pow_succ' gi]
    simp only [Matrix.mul_assoc]

theorem map_matrix_mod3_inverse_is_one {n : ℕ} (g gi : sq_matrix n ℤ) (hg : congruent_mod_n 3 g 1) (hgi : congruent_mod_n 3 gi 1) :
    (Int.castRingHom (ZMod 3)).mapMatrix (kronecker_product_def g gi) = 1 := by
  rw [matrix_congruence_mod_N_iff, map_one] at hg hgi
  ext ⟨a, b⟩ ⟨c, d⟩
  have e1 := congrFun (congrFun hg a) c
  have e2 := congrFun (congrFun hgi d) b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at e1 e2 ⊢
  simp only [kronecker_product_def, Matrix.of_apply, map_mul, e1, e2, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : d = b <;> simp [h1, h2, eq_comm] <;> exact fun h => h2 h.symm

theorem scalar_mul_preserves_lattice (D : data_bundle_almost_complex_lattice_automorphic) (ω : sq_matrix D.n ℚ) (hω : ω ∈ W.commutant_of_lie_element D) (t : ℚ) : t • ω ∈ W.commutant_of_lie_element D := by
  have h : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  show ∀ z, t • ω * ad D.L ℚ z = ad D.L ℚ z * (t • ω)
  intro z; rw [Matrix.smul_mul, h z, Matrix.mul_smul]

theorem conjugate_by_gamma_preserves_lattice (D : data_bundle_almost_complex_lattice_automorphic) (γ : gl_int D.n) (hγ : γ ∈ D.tag_of 3) (ω : sq_matrix D.n ℚ) (hω : ω ∈ W.commutant_of_lie_element D) :
    (Int.castRingHom ℚ).mapMatrix γ.1 * ω * (Int.castRingHom ℚ).mapMatrix (γ⁻¹).1 ∈ W.commutant_of_lie_element D := by
  have h1 := ad_intertwining_transfer D.L ℚ γ.1 (ad_intertwining_and_congruence D 3 γ hγ).1
  have h2 := ad_intertwining_transfer D.L ℚ (γ⁻¹).1 (ad_intertwining_and_congruence D 3 γ⁻¹ (Subgroup.inv_mem _ hγ)).1
  have h_omega_ge_half : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set g := (Int.castRingHom ℚ).mapMatrix γ.1
  set gi := (Int.castRingHom ℚ).mapMatrix (γ⁻¹).1
  have complement_support : g * gi = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  show ∀ z, g * ω * gi * ad D.L ℚ z = ad D.L ℚ z * (g * ω * gi)
  intro z
  calc g * ω * gi * ad D.L ℚ z = g * ω * (gi * ad D.L ℚ z) := by rw [Matrix.mul_assoc]
    _ = g * ω * (ad D.L ℚ (gi *ᵥ z) * gi) := by rw [h2]
    _ = g * (ω * ad D.L ℚ (gi *ᵥ z)) * gi := by simp only [Matrix.mul_assoc]
    _ = g * (ad D.L ℚ (gi *ᵥ z) * ω) * gi := by rw [h_omega_ge_half]
    _ = (g * ad D.L ℚ (gi *ᵥ z)) * ω * gi := by simp only [Matrix.mul_assoc]
    _ = ad D.L ℚ (g *ᵥ (gi *ᵥ z)) * g * ω * gi := by rw [h1]
    _ = ad D.L ℚ z * (g * ω * gi) := by rw [Matrix.mulVec_mulVec, complement_support, Matrix.one_mulVec]; simp only [Matrix.mul_assoc]

theorem gamma_commutes_with_lattice_element (D : data_bundle_almost_complex_lattice_automorphic) (γ : gl_int D.n) (hγ : γ ∈ D.tag_of 3) (ω : sq_matrix D.n ℚ) (hω : ω ∈ W.commutant_of_lie_element D) :
    (Int.castRingHom ℚ).mapMatrix γ.1 * ω = ω * (Int.castRingHom ℚ).mapMatrix γ.1 := by
  obtain ⟨d, hd, f, hf⟩ := exists_common_denominator_valuation_integrality_spectral (fun p : Fin D.n × Fin D.n => ω p.1 p.2)
  set Ω : sq_matrix D.n ℤ := Matrix.of fun i j => f (i, j) with h_omega_3
  have sym_implies : (Int.castRingHom ℚ).mapMatrix Ω = (d : ℚ) • ω := by
    ext i j; simp [Ω, hf, RingHom.mapMatrix_apply]
  set X : ℕ → sq_matrix D.n ℤ := fun k => (γ ^ k).1 * Ω * ((γ ^ k)⁻¹).1 with hX
  have h_analytic_at_3 : ∀ k, (Int.castRingHom ℚ).mapMatrix (X k) ∈ W.commutant_of_lie_element D := by
    intro k
    have := conjugate_by_gamma_preserves_lattice D (γ ^ k) (Subgroup.pow_mem _ hγ k) _ (scalar_mul_preserves_lattice D ω hω d)
    rw [← sym_implies, ← map_mul, ← map_mul] at this
    exact this
  have pred_trace : ∀ k, (X k * X k).trace = (Ω * Ω).trace := by
    intro k
    have hu : ((γ ^ k)⁻¹).1 * (γ ^ k).1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have e : X k * X k = (γ ^ k).1 * (Ω * Ω) * ((γ ^ k)⁻¹).1 := by
      simp only [X, Matrix.mul_assoc]; rw [← Matrix.mul_assoc ((γ ^ k)⁻¹).1 (γ ^ k).1, hu, Matrix.one_mul]
    rw [e, Matrix.trace_mul_comm ((γ ^ k).1 * (Ω * Ω)), ← Matrix.mul_assoc, hu, Matrix.one_mul]
  obtain ⟨K, hK0, hK⟩ := commuting_matrix_entry_bound_valuation_integrality_spectral _ D.mem.2
  have finrank_eq_3 : ∀ k, (Int.castRingHom ℝ).mapMatrix (X k) =
      (Rat.castHom ℝ).mapMatrix ((Int.castRingHom ℚ).mapMatrix (X k)) := by
    intro k; ext i j; simp [RingHom.mapMatrix_apply]
  set shift_le_out : ℕ := ⌈K * (1 + |((Ω * Ω).trace : ℝ)|)⌉₊
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ k i j, |X k i j| ≤ shift_le_out := by
    intro k i j
    have hsa := rational_transpose_commutes_with_y0 D _ (h_analytic_at_3 k)
    rw [← finrank_eq_3] at hsa
    have h1 := hK _ hsa i j
    have trdeg_bound_2 : ((Int.castRingHom ℝ).mapMatrix (X k) * (Int.castRingHom ℝ).mapMatrix (X k)).trace =
        ((Ω * Ω).trace : ℝ) := by
      rw [← map_mul, ← pred_trace k]; simp [Matrix.trace, RingHom.mapMatrix_apply]
    rw [trdeg_bound_2] at h1
    have h2 : |(X k i j : ℝ)| ≤ K * (1 + |((Ω * Ω).trace : ℝ)|) := by
      have e : ((Int.castRingHom ℝ).mapMatrix (X k)) i j = (X k i j : ℝ) := by simp [RingHom.mapMatrix_apply]
      rw [e] at h1
      exact h1.trans (by gcongr; exact le_abs_self _)
    have h3 : ((|X k i j| : ℤ) : ℝ) ≤ (shift_le_out : ℝ) := by rw [Int.cast_abs]; exact h2.trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hS : (Set.range (fun g : Fin D.n → Fin D.n → Finset.Icc (-(shift_le_out : ℤ)) shift_le_out =>
      (Matrix.of fun i j => (g i j : ℤ) : sq_matrix D.n ℤ))).Finite := Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := X)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨X k i j, Finset.mem_Icc.mpr (abs_le.mp (homogeneous_poly_eval_bound_galois_valuation_analytic_structure k i j))⟩, by ext; simp⟩)
  have hu1 : ((γ ^ a)⁻¹).1 * (γ ^ a).1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hu2 : (γ ^ a).1 * ((γ ^ a)⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hXm : X (b - a) = Ω := by
    have hb : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    have e : X b = (γ ^ a).1 * X (b - a) * ((γ ^ a)⁻¹).1 := by
      simp only [X, hb, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    have h_analytic_at : X a = (γ ^ a).1 * Ω * ((γ ^ a)⁻¹).1 := rfl
    rw [← he, h_analytic_at] at e
    calc X (b - a) = ((γ ^ a)⁻¹).1 * ((γ ^ a).1 * X (b - a) * ((γ ^ a)⁻¹).1) * (γ ^ a).1 := by
          simp only [Matrix.mul_assoc]; rw [hu1, Matrix.mul_one, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
      _ = ((γ ^ a)⁻¹).1 * ((γ ^ a).1 * Ω * ((γ ^ a)⁻¹).1) * (γ ^ a).1 := by rw [← e]
      _ = Ω := by simp only [Matrix.mul_assoc]; rw [hu1, Matrix.mul_one, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
  have hper : kronecker_product_def γ.1 (γ⁻¹).1 ^ (b - a) *ᵥ flatten_matrix_valuation_integrality_spectral Ω = flatten_matrix_valuation_integrality_spectral Ω := by
    rw [kronecker_flatten_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow]
    have : (γ ^ (b - a)).1 * Ω * ((γ ^ (b - a))⁻¹).1 = X (b - a) := rfl
    rw [this, hXm]
  have hfix := mod3_identity_power_implies_fixed _ (map_matrix_mod3_inverse_is_one _ _ (ad_intertwining_and_congruence D 3 γ hγ).2 (ad_intertwining_and_congruence D 3 γ⁻¹ (Subgroup.inv_mem _ hγ)).2)
    _ (b - a) (by omega) hper
  rw [kronecker_flatten_mul] at hfix
  have hc : γ.1 * Ω * (γ⁻¹).1 = Ω := by ext i j; exact congrFun hfix (i, j)
  have norm_inv_two_complex_le_one : γ.1 * Ω = Ω * γ.1 := by
    calc γ.1 * Ω = γ.1 * Ω * ((γ⁻¹).1 * γ.1) := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      _ = Ω * γ.1 := by rw [← Matrix.mul_assoc, hc]
  have := congrArg (Int.castRingHom ℚ).mapMatrix norm_inv_two_complex_le_one
  rw [map_mul, map_mul, sym_implies, Matrix.mul_smul, Matrix.smul_mul] at this
  exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0) this
end section_name_44

section main
variable {l : ℕ} [Fact l.Prime]

theorem congruence_divisor_down {n : ℕ} (N M : ℕ) (h : N ∣ M) (A B : sq_matrix n ℤ) (hA : congruent_mod_n M A B) : congruent_mod_n N A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.mpr h) (hA i j)

theorem frobenius_map_matrix_commutes {n : ℕ} (j : ℕ) (A : sq_matrix n ℤ) :
    (p_adic_reduction_map_valuation_integrality_spectral_3 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      ((p_adic_reduction_map_valuation_integrality_spectral_3 l j).comp (Int.castRingHom ℤ_[l])).mapMatrix A := by
  ext a b; rfl

theorem congruence_of_inverses {n : ℕ} (N : ℕ) (A B : gl_int n) (h : congruent_mod_n N A.1 B.1) : congruent_mod_n N (A⁻¹).1 (B⁻¹).1 := by
  rw [matrix_congruence_mod_N_iff] at *
  have hA : (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 * (Int.castRingHom (ZMod N)).mapMatrix A.1 = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hB : (Int.castRingHom (ZMod N)).mapMatrix B.1 * (Int.castRingHom (ZMod N)).mapMatrix (B⁻¹).1 = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  calc (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 = (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 *
        ((Int.castRingHom (ZMod N)).mapMatrix B.1 * (Int.castRingHom (ZMod N)).mapMatrix (B⁻¹).1) := by rw [hB, mul_one]
    _ = _ := by rw [← h, ← mul_assoc, hA, one_mul]

theorem embed_entrywise {n : ℕ} (A : sq_matrix n ℤ) (a b : Fin n) : (E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat A)) a b = ((A a b : ℤ) : ℚ_[l]) := by
  simp [E.theta_linear_map, frobenius_lift_framework.map_int_to_rat]

theorem embed_eq_mapMatrix {n : ℕ} (A : sq_matrix n ℤ) : E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat A) = (Int.castRingHom ℚ_[l]).mapMatrix A := by
  ext a b; rw [embed_entrywise]; simp [RingHom.mapMatrix_apply]

theorem embed_has_small_norm {n : ℕ} (A : sq_matrix n ℤ) : abs_val_le_pow 1 (E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat A)) := fun a b => by
  rw [embed_entrywise]; exact Padic.norm_int_le_one _

theorem prime_coprime_to_l_has_unit_norm (p : ℕ) (hp : p.Prime) (hl : l ≠ p) : ‖(p : ℚ_[l])‖ = 1 := by
  have e : ‖(p : ℚ_[l])‖ = ‖((p : ℤ) : ℤ_[l])‖ := by rw [PadicInt.norm_def]; push_cast; rfl
  have h1 : ‖((p : ℤ) : ℤ_[l])‖ ≤ 1 := PadicInt.norm_le_one _
  have h2 : ¬ ‖((p : ℤ) : ℤ_[l])‖ < 1 := by
    rw [PadicInt.norm_int_lt_one_iff_dvd]
    intro h
    have : l ∣ p := by exact_mod_cast h
    exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out) hp).mp this)
  rw [e]; linarith [not_lt.mp h2]

theorem vanishing_by_decay {n : ℕ} (V : vec_2 n ℚ_[l]) (C : ℝ) (h : ∀ j : ℕ, ∀ i, ‖V i‖ ≤ C * (l : ℝ) ^ (-(j : ℤ))) : V = 0 := by
  funext i
  have ht : Filter.Tendsto (fun j : ℕ => C * ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ l_gt_one_valuation_integrality_spectral)).const_mul C
  rw [mul_zero] at ht
  have hb : ∀ j : ℕ, ‖V i‖ ≤ C * ((l : ℝ)⁻¹) ^ j := fun j => by
    have := h j i; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem norm_symmetry_valuation_integrality_spectral {n : ℕ} (X Y : sq_matrix n ℚ_[l]) (ε : ℝ) (h : abs_val_le_pow ε (X - Y)) : abs_val_le_pow ε (Y - X) := fun a b => by
  rw [show (Y - X) a b = -((X - Y) a b) by simp, norm_neg]; exact h a b

theorem eqv_implies_norm_bound {n : ℕ} (p N : ℕ) (intertwining_structured_decomposition_partition_3 : ‖(p : ℚ_[l])‖ = 1) (X Y : sq_matrix n ℚ) (h : frobenius_lift_framework.Eqv p N X Y) :
    abs_val_le_pow ‖(N : ℚ_[l])‖ (E.theta_linear_map (l := l) X - E.theta_linear_map (l := l) Y) := by
  obtain ⟨j', A, hA⟩ := h
  intro a b
  have h1 := congrFun (congrFun hA a) b
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 := congrArg (Rat.cast : ℚ → ℚ_[l]) h1
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast] at h2
  have hz : ((frobenius_lift_framework.map_int_to_rat A a b : ℚ) : ℚ_[l]) = ((A a b : ℤ) : ℚ_[l]) := by simp [frobenius_lift_framework.map_int_to_rat]
  rw [hz] at h2
  have hn := congrArg norm h2
  rw [norm_mul, norm_mul, norm_pow, intertwining_structured_decomposition_partition_3, one_pow, one_mul] at hn
  show ‖((X a b : ℚ) : ℚ_[l]) - ((Y a b : ℚ) : ℚ_[l])‖ ≤ _
  rw [hn]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)

theorem l_adic_element_existence : existence_of_l_adic_element := by
  intro D C k y R σ p v r₀ γ c unitary_embedding e x w 𝔱 δ₀ δ hp hγ hL l _ hl
  have hpp : p.Prime := v.hp.1
  have h_last_bound_4 : 0 < l := (Fact.out : l.Prime).pos
  have h_fderiv_dot : ∀ j : ℕ, frobenius_lift_framework.OpSubgroupStructure p (3 * l ^ j) := fun j =>
    ⟨Nat.mul_pos (by norm_num) (pow_pos h_last_bound_4 j), dvd_mul_right 3 _,
      Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_primes Nat.prime_three hpp).mpr (by omega),
        Nat.Coprime.pow_left j ((Nat.coprime_primes (Fact.out) hpp).mpr hl)⟩⟩
  have h_forall_k_j : ∀ j j', j ≤ j' → 3 * l ^ j ∣ 3 * l ^ j' := fun j j' h => mul_dvd_mul_left 3 (pow_dvd_pow l h)
  have inner_product_nonneg_2 := hL.galois_equivariant_pair_implies_approx_sequence
  have h_pos_zero_two : ∀ M, frobenius_lift_framework.OpSubgroupStructure p M → w M ∈ D.tag_of 3 := fun M hM => (inner_product_nonneg_2 M hM).1
  have hcmp : ∀ j j', j ≤ j' → congruent_mod_n (l ^ j) (w (3 * l ^ j)).1 (w (3 * l ^ j')).1 := fun j j' h =>
    congruence_divisor_down (l ^ j) (3 * l ^ j) (dvd_mul_left _ _) _ _ ((inner_product_nonneg_2 _ (h_fderiv_dot j)).2 _ (h_fderiv_dot j') (h_forall_k_j j j' h))
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := matrix_p_adic_limit_exists_valuation_integrality_spectral (l := l) (fun j => (w (3 * l ^ j)).1) hcmp
  obtain ⟨is_integer_matrix_integer_matrix_properties, h_char_eval⟩ := matrix_p_adic_limit_exists_valuation_integrality_spectral (l := l) (fun j => ((w (3 * l ^ j))⁻¹).1) (fun j j' h => congruence_of_inverses _ _ _ (hcmp j j' h))
  have matrix_product_one : Z * is_integer_matrix_integer_matrix_properties = 1 := by
    apply matrix_p_adic_injectivity_valuation_integrality_spectral_3; intro j
    rw [map_mul, one_point_weighted_sum_probabilistic_independence_bounds j, h_char_eval j, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
  have matrix_mul_eq_one : is_integer_matrix_integer_matrix_properties * Z = 1 := mul_eq_one_comm.mp matrix_product_one
  set transform_submonoid : sq_matrix D.n ℚ_[l] := (PadicInt.Coe.ringHom).mapMatrix Z with h_span
  set involution_props : sq_matrix D.n ℚ_[l] := (PadicInt.Coe.ringHom).mapMatrix is_integer_matrix_integer_matrix_properties with h_involution_matrix
  have submonoid_inv : transform_submonoid * involution_props = 1 := by rw [h_span, h_involution_matrix, ← map_mul, matrix_product_one, map_one]
  have h_mul_eq_one_4 : involution_props * transform_submonoid = 1 := by rw [h_span, h_involution_matrix, ← map_mul, matrix_mul_eq_one, map_one]
  have scaled_entry_bound : ∀ a b, transform_submonoid a b = ((Z a b : ℤ_[l]) : ℚ_[l]) := fun a b => rfl
  have implies_sum_bounds : abs_val_le_pow 1 transform_submonoid := fun a b => by rw [scaled_entry_bound, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  have lt_max_right : ∀ M, frobenius_lift_framework.OpSubgroupStructure p M → abs_val_le_pow ‖(M : ℚ_[l])‖ (transform_submonoid - E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat (w M).1)) := by
    intro M hM
    obtain ⟨e', -, hle, hnorm⟩ := p_adic_norm_bound_for_natural (l := l) M hM.1
    have hM' : frobenius_lift_framework.OpSubgroupStructure p (M * (3 * l ^ e')) := ⟨Nat.mul_pos hM.1 (h_fderiv_dot e').1, dvd_mul_of_dvd_left hM.2.1 _,
      Nat.coprime_mul_iff_left.mpr ⟨hM.2.2, (h_fderiv_dot e').2.2⟩⟩
    intro a b
    have h_p_divides : (transform_submonoid - E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat (w M).1) : sq_matrix D.n ℚ_[l]) a b =
        ((Z a b - (((w M).1 a b : ℤ) : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
      rw [Matrix.sub_apply, scaled_entry_bound, embed_entrywise]; push_cast; rfl
    rw [h_p_divides]; apply hnorm
    have h1 : ‖Z a b - (((w (3 * l ^ e')).1 a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e' : ℤ)) := by
      have := congrFun (congrFun (one_point_weighted_sum_probabilistic_independence_bounds e') a) b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
      exact (p_adic_reduction_norm_characterization e' _ _).mp this
    have h2 : ‖((((w (3 * l ^ e')).1 a b - (w M).1 a b : ℤ)) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e' : ℤ)) := by
      rw [PadicInt.norm_int_le_pow_iff_dvd]
      have c1 := (inner_product_nonneg_2 _ (h_fderiv_dot e')).2 _ hM' (dvd_mul_left _ _) a b
      have c2 := (inner_product_nonneg_2 _ hM).2 _ hM' (dvd_mul_right _ _) a b
      rw [Matrix.sub_apply] at c1 c2
      have d1 : (l : ℤ) ^ e' ∣ (w (3 * l ^ e')).1 a b - (w (M * (3 * l ^ e'))).1 a b :=
        dvd_trans (by push_cast; exact Dvd.intro_left _ rfl) c1
      have d2 : (l : ℤ) ^ e' ∣ (w M).1 a b - (w (M * (3 * l ^ e'))).1 a b :=
        dvd_trans (by exact_mod_cast hle) c2
      have := dvd_sub d1 d2
      rw [show (w (3 * l ^ e')).1 a b - (w (M * (3 * l ^ e'))).1 a b - ((w M).1 a b - (w (M * (3 * l ^ e'))).1 a b)
        = (w (3 * l ^ e')).1 a b - (w M).1 a b by ring] at this
      exact_mod_cast this
    have : Z a b - (((w M).1 a b : ℤ) : ℤ_[l]) = (Z a b - (((w (3 * l ^ e')).1 a b : ℤ) : ℤ_[l])) +
        ((((w (3 * l ^ e')).1 a b - (w M).1 a b : ℤ)) : ℤ_[l]) := by push_cast; ring
    rw [this]; exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)
  have commutator_in_r : ∀ i, commutation_property_def D.L ℤ_[l] Z i := by
    intro i; unfold commutation_property_def
    apply matrix_p_adic_injectivity_valuation_integrality_spectral_3; intro j
    rw [map_matrix_adjugate_iff_eigenvalue, one_point_weighted_sum_probabilistic_independence_bounds j, frobenius_map_matrix_commutes, ← map_matrix_adjugate_iff_eigenvalue, ← frobenius_map_matrix_commutes, ← frobenius_map_matrix_commutes,
      (ad_intertwining_and_congruence D 3 _ (h_pos_zero_two _ (h_fderiv_dot j))).1]
  have h_pow_le_23 : unitary_condition D.L transform_submonoid := by
    refine ⟨⟨⟨⟨transform_submonoid, involution_props, submonoid_inv, h_mul_eq_one_4⟩, rfl⟩, fun off_diag_param => ?_⟩, implies_sum_bounds, ?_⟩
    · apply adjugate_mul_eq_mul_adjugate_of_eigenvalue; intro i
      exact (map_matrix_adjugate_iff_eigenvalue D.L PadicInt.Coe.ringHom _ i).mp (congrArg _ (commutator_in_r i))
    · rw [Matrix.inv_eq_right_inv submonoid_inv]; intro a b
      show ‖((is_integer_matrix_integer_matrix_properties a b : ℤ_[l]) : ℚ_[l])‖ ≤ 1
      rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one _

  have h_jacobian_comp : ∀ ω ∈ W.commutant_of_lie_element D, transform_submonoid * E.theta_linear_map (l := l) ω = E.theta_linear_map (l := l) ω * transform_submonoid := by
    intro ω hω
    obtain ⟨d, hd, f, hf⟩ := exists_common_denominator_valuation_integrality_spectral (fun of_symm_c : Fin D.n × Fin D.n => ω of_symm_c.1 of_symm_c.2)
    set Ω : sq_matrix D.n ℤ := Matrix.of fun i j => f (i, j) with h_omega_3
    have sym_implies : (Int.castRingHom ℚ).mapMatrix Ω = (d : ℚ) • ω := by ext i j; simp [Ω, hf, RingHom.mapMatrix_apply]
    have hcomm : ∀ j, (w (3 * l ^ j)).1 * Ω = Ω * (w (3 * l ^ j)).1 := by
      intro j
      have h := gamma_commutes_with_lattice_element D _ (h_pos_zero_two _ (h_fderiv_dot j)) ω hω
      apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
      show (Int.castRingHom ℚ).mapMatrix ((w (3 * l ^ j)).1 * Ω) = (Int.castRingHom ℚ).mapMatrix (Ω * (w (3 * l ^ j)).1)
      rw [map_mul, map_mul, sym_implies, Matrix.mul_smul, Matrix.smul_mul, h]
    have h_mapped_hom : Z * (Int.castRingHom ℤ_[l]).mapMatrix Ω = (Int.castRingHom ℤ_[l]).mapMatrix Ω * Z := by
      apply matrix_p_adic_injectivity_valuation_integrality_spectral_3; intro j
      set q := (p_adic_reduction_map_valuation_integrality_spectral_3 l j).mapMatrix (m := Fin D.n)
      set ci := (Int.castRingHom ℤ_[l]).mapMatrix (m := Fin D.n)
      calc q (Z * ci Ω) = q Z * q (ci Ω) := map_mul _ _ _
        _ = q (ci (w (3 * l ^ j)).1) * q (ci Ω) := by rw [one_point_weighted_sum_probabilistic_independence_bounds j]
        _ = q (ci ((w (3 * l ^ j)).1 * Ω)) := by rw [map_mul ci, map_mul q]
        _ = q (ci (Ω * (w (3 * l ^ j)).1)) := by rw [hcomm j]
        _ = q (ci Ω) * q (ci (w (3 * l ^ j)).1) := by rw [map_mul ci, map_mul q]
        _ = q (ci Ω * Z) := by rw [map_mul q, one_point_weighted_sum_probabilistic_independence_bounds j]
    have map_matrix_eq : (PadicInt.Coe.ringHom).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix Ω) = (d : ℚ_[l]) • E.theta_linear_map (l := l) ω := by
      ext i j
      have h := congrArg (Rat.cast : ℚ → ℚ_[l]) (hf (i, j))
      push_cast at h
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, E.theta_linear_map, smul_eq_mul, Ω, Matrix.of_apply]
      rw [← h]; rfl
    have := congrArg (PadicInt.Coe.ringHom).mapMatrix h_mapped_hom
    rw [map_mul, map_mul, map_matrix_eq, ← h_span, Matrix.mul_smul, Matrix.smul_mul] at this
    exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ_[l]) ≠ 0) this
  have hlim := R.lim σ γ hγ l
  have h_one_le_rho : abs_val_le_pow 1 (R.ϱ l σ) := hlim.1.2.1
  have h_coeff_product : transform_submonoid * E.theta_linear_map (l := l) δ ^ e = R.ϱ l σ ^ (c * e) * transform_submonoid := by
    set Δ := E.theta_linear_map (l := l) δ ^ e with delta_def
    set ϱ := R.ϱ l σ with def_rho_eq
    set K₀ : ℝ := 1 + ∑ a, ∑ b, ‖Δ a b‖ with k_def_2
    have sum_abs_nonneg : 0 ≤ ∑ a, ∑ b, ‖Δ a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hK₀ : 1 ≤ K₀ := by linarith
    have hΔ : abs_val_le_pow K₀ Δ := fun a b => by
      have h1 : ‖Δ a b‖ ≤ ∑ b', ‖Δ a b'‖ :=
        Finset.single_le_sum (f := fun b' => ‖Δ a b'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
      have h2 : ∑ b', ‖Δ a b'‖ ≤ ∑ a', ∑ b', ‖Δ a' b'‖ := Finset.single_le_sum (f := fun a' => ∑ b', ‖Δ a' b'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
      linarith
    apply sub_eq_zero.mp
    apply spectral_norm_decay_implies_zero _ K₀; intro j
    have hN : 0 < 3 * l ^ j := (h_fderiv_dot j).1
    have hε := p_adic_norm_three_pow_l (l := l) j
    have hε0 : 0 ≤ ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ := norm_nonneg _
    have hlj : 0 ≤ (l : ℝ) ^ (-(j : ℤ)) := by positivity
    set ε := ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ with set_eps
    set w' := E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat (w (3 * l ^ j)).1) with h_w_def_4
    set g' := E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat (γ (3 * l ^ j))) with h_g_def
    have hW' : abs_val_le_pow ε (transform_submonoid - w') := lt_max_right _ (h_fderiv_dot j)
    have hg' : abs_val_le_pow ε (ϱ - g') := hlim.2 _ hN
    have hw1 : abs_val_le_pow 1 w' := embed_has_small_norm _
    have hg1 : abs_val_le_pow 1 g' := embed_has_small_norm _
    have hX : w' * Δ = E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat (w (3 * l ^ j)).1 * δ ^ e) := by
      show (Rat.castHom ℚ_[l]).mapMatrix _ * (Rat.castHom ℚ_[l]).mapMatrix δ ^ e = (Rat.castHom ℚ_[l]).mapMatrix _
      rw [map_mul, map_pow]
    have hY : g' ^ (c * e) * w' = E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat (γ (3 * l ^ j) ^ (c * e) * (w (3 * l ^ j)).1)) := by
      show ((Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _)) ^ (c * e) *
          (Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _) =
        (Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _)
      rw [map_mul, map_mul, map_pow, map_pow]
    have q_exists : abs_val_le_pow ε (w' * Δ - g' ^ (c * e) * w') := by
      rw [hX, hY]; exact eqv_implies_norm_bound p _ (prime_coprime_to_l_has_unit_norm p hpp hl) _ _ (hL.frob.2.2.2.2.2.2.2 _ (h_fderiv_dot j))
    have eventually_property_c_at_top : transform_submonoid * Δ - ϱ ^ (c * e) * transform_submonoid = (transform_submonoid - w') * Δ + (w' * Δ - g' ^ (c * e) * w') +
        (g' ^ (c * e) - ϱ ^ (c * e)) * w' + ϱ ^ (c * e) * (w' - transform_submonoid) := by noncomm_ring
    rw [eventually_property_c_at_top]
    have bound_iterated := spectral_norm_mul _ _ _ _ hε0 (by linarith) hW' hΔ
    have card_le_two_pow_T := spectral_norm_mul _ _ _ _ hε0 zero_le_one
      (spectral_norm_pow_diff_bound g' ϱ ε hε0 hg1 h_one_le_rho (norm_symmetry_valuation_integrality_spectral _ _ _ hg') (c * e)) hw1
    have block_matrix_assembly := spectral_norm_mul _ _ _ _ zero_le_one hε0 (spectral_norm_pow_le_one ϱ h_one_le_rho (c * e)) (norm_symmetry_valuation_integrality_spectral _ _ _ hW')
    have cubic_diophantine_bound_for_helper_fn := spectral_norm_add _ _ _ _ (spectral_norm_add _ _ _ _ (spectral_norm_add _ _ _ _ bound_iterated q_exists) card_le_two_pow_T) block_matrix_assembly
    apply spectral_norm_monotone _ _ _ _ cubic_diophantine_bound_for_helper_fn
    simp only [mul_one, one_mul]
    have t1 : ε * K₀ ≤ K₀ * (l : ℝ) ^ (-(j : ℤ)) := by nlinarith
    have t2 : ε ≤ K₀ * (l : ℝ) ^ (-(j : ℤ)) := by nlinarith
    exact max_le (max_le (max_le t1 t2) t2) t2
  have h_g_d_c : ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ transform_submonoid *ᵥ lie_adjugation_intertwining.option_elim_nat (l := l) a = transform_submonoid *ᵥ lie_adjugation_intertwining.option_elim_nat (l := l) a := by
    intro a ha
    obtain ⟨d, hd, f, hf⟩ := exists_common_denominator_valuation_integrality_spectral a
    have hcf : cast_vec_int_to_rat f = (d : ℚ) • a := by funext i; simp [cast_vec_int_to_rat, hf]
    have hca : cast_vec_int_to_rat f ∈ 𝔱 := by rw [hcf]; exact Submodule.smul_mem _ _ ha
    set u : vec_2 D.n ℚ_[l] := lie_adjugation_intertwining.option_elim_nat (l := l) (cast_vec_int_to_rat f) with hu_def
    have hu : u = (d : ℚ_[l]) • lie_adjugation_intertwining.option_elim_nat (l := l) a := by
      funext i; simp [u, lie_adjugation_intertwining.option_elim_nat, cast_vec_int_to_rat, hf]
    have hui : u = (Int.castRingHom ℚ_[l]) ∘ f := by funext i; simp [u, lie_adjugation_intertwining.option_elim_nat, cast_vec_int_to_rat]
    have hu1 : ∀ i, ‖u i‖ ≤ 1 := fun i => by rw [hui]; exact Padic.norm_int_le_one _
    have hV : R.ϱ l σ *ᵥ (transform_submonoid *ᵥ u) - transform_submonoid *ᵥ u = 0 := by
      apply vanishing_by_decay _ 1; intro j
      have hN : 0 < 3 * l ^ j := (h_fderiv_dot j).1
      have hε := p_adic_norm_three_pow_l (l := l) j
      have hε0 : 0 ≤ ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ := norm_nonneg _
      set ε := ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ with set_eps
      set w' := E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat (w (3 * l ^ j)).1) with h_w_def_4
      set g' := E.theta_linear_map (l := l) (frobenius_lift_framework.map_int_to_rat (γ (3 * l ^ j))) with h_g_def
      have hW' : abs_val_le_pow ε (transform_submonoid - w') := lt_max_right _ (h_fderiv_dot j)
      have hg' : abs_val_le_pow ε (R.ϱ l σ - g') := hlim.2 _ hN
      have hw1 : abs_val_le_pow 1 w' := embed_has_small_norm _
      have bounded_height_and_index_main_implication : R.ϱ l σ *ᵥ (transform_submonoid *ᵥ u) - transform_submonoid *ᵥ u = R.ϱ l σ *ᵥ ((transform_submonoid - w') *ᵥ u) + (R.ϱ l σ - g') *ᵥ (w' *ᵥ u) +
          (g' *ᵥ (w' *ᵥ u) - w' *ᵥ u) + (w' - transform_submonoid) *ᵥ u := by
        simp only [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
      have hint : g' *ᵥ (w' *ᵥ u) - w' *ᵥ u = (Int.castRingHom ℚ_[l]) ∘
          (γ (3 * l ^ j) *ᵥ (w (3 * l ^ j)).1 *ᵥ f - (w (3 * l ^ j)).1 *ᵥ f) := by
        rw [h_g_def, h_w_def_4, embed_eq_mapMatrix, embed_eq_mapMatrix, hui, ← ring_hom_map_matrix_mul_vec_commutes, ← ring_hom_map_matrix_mul_vec_commutes]
        funext i; simp
      intro i
      rw [bounded_height_and_index_main_implication]
      have t1 := spectral_norm_mul_vec_bound _ _ _ _ zero_le_one (mul_nonneg hε0 zero_le_one) h_one_le_rho
        (spectral_norm_mul_vec_bound _ _ _ _ hε0 zero_le_one hW' hu1) i
      have t2 := spectral_norm_mul_vec_bound _ _ _ _ hε0 (mul_nonneg zero_le_one zero_le_one) hg'
        (spectral_norm_mul_vec_bound _ _ _ _ zero_le_one zero_le_one hw1 hu1) i
      have sum_bounded_by_next_growth : ‖(g' *ᵥ (w' *ᵥ u) - w' *ᵥ u) i‖ ≤ ε := by
        rw [hint]
        obtain ⟨t, ht⟩ := hL.fix _ (h_fderiv_dot j) f hca i
        simp only [Function.comp_apply, Pi.sub_apply] at ht ⊢
        rw [ht, map_mul, norm_mul]
        exact mul_le_of_le_one_right hε0 (by simpa using Padic.norm_int_le_one (p := l) t)
      have opaque_implication_3 := spectral_norm_mul_vec_bound _ _ _ _ hε0 zero_le_one (norm_symmetry_valuation_integrality_spectral _ _ _ hW') hu1 i
      simp only [Pi.add_apply]
      refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans (max_le
        ((Padic.nonarchimedean _ _).trans (max_le ?_ ?_)) ?_)) ?_)
      · linarith
      · linarith
      · linarith
      · linarith
    rw [hu, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub] at hV
    exact sub_eq_zero.mp ((smul_eq_zero.mp hV).resolve_left (by exact_mod_cast hd.ne'))
  exact ⟨transform_submonoid, lt_max_right, h_pow_le_23, h_jacobian_comp, h_coeff_product, h_g_d_c⟩
end main

end almost_complex_lattice_automorphic.valuation_integrality_spectral
