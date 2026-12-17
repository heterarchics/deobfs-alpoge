import Proofs.matrix_congruence_admissible
import Proofs.vanishing_submodule_stabilizer
import Proofs.admissible_ring_torsion

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
open Matrix K A
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p n : ℕ} {𝔱 : nat_le_mul_class D.n} {X θ : sq_matrix D.n ℚ}
theorem pred_pseudoinverse {l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} (σ : algebraic_group_decomposition.Std H) {F : Type} [Field F] [CharZero F] {S : Subring F} {g : sq_matrix n F}
    (h : g ∈ algebraic_group_decomposition.G H Λ S) : g⁻¹ ∈ algebraic_group_decomposition.G H Λ S ∧ Lie.is_good_transform H.L g := by
  have γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H F := σ.h_mu_property le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', a, b, -⟩ := γ.G_has_inverses h
  exact ⟨(inv_eq_right_inv b).symm ▸ a, γ.G_is_in_domain h⟩
theorem good_filter {R S : Type} [CommRing R] [CommRing S] (L : structure_alt_jac n) (φ : R →+* S) (x : vec_2 n R) : (ad L R x).map φ = ad L S (φ ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem fixed_point_eigenvalue_one {y : vec_2 D.n ℝ} (hy : y ∈ real_span_lie 𝔱) (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) : transpose_2 θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem span_le_of_mem {W : Submodule ℂ (vec_2 D.n ℂ)} (h : ∀ a ∈ 𝔱, Rat.castHom ℂ ∘ a ∈ W) :
    Submodule.span ℂ (unit_conjugate '' (real_span_lie 𝔱 : Set (vec_2 D.n ℝ))) ≤ W := Submodule.span_le.2 (by
  rintro _ ⟨y, hy, rfl⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact (show Rat.castHom ℂ ∘ a = unit_conjugate (int_to_rat_coe a) from funext fun i => (Complex.ofReal_ratCast _).symm) ▸ h a ha
  | zero => exact (show 0 = unit_conjugate 0 from funext fun i => Complex.ofReal_zero.symm) ▸ W.zero_mem
  | add x y _ _ a b => exact (show unit_conjugate x + unit_conjugate y = unit_conjugate (x + y) from funext fun i => (Complex.ofReal_add _ _).symm) ▸ W.add_mem a b
  | smul c x _ a => exact (show (c : ℂ) • unit_conjugate x = unit_conjugate (c • x) from funext fun i => (Complex.ofReal_mul _ _).symm) ▸ W.smul_mem _ a)
theorem centralizer_commutation_extension (g : local_data_structure_weight_decomposition_proximity D 𝒞) (hX : ∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) (f : is_toroidal_homomorphism D g.𝔱 θ) : X * θ = θ * X := by
  obtain ⟨s, u, -, l, t⟩ := g.approximation_main_estimate
  obtain ⟨c, -, -, γ⟩ := s.H_satisfies_conditions
  obtain ⟨h, d, e, h0, -, sep⟩ := (γ c le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).at_4
  replace u := (isUnit_iff_isUnit_det _).1 u
  have key : ∀ {X : sq_matrix D.n ℚ}, (∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) → ∀ i j, (g.P₀⁻¹ * (le_pow_base_bound X * g.P₀)) i j ≠ 0 →
      g.H₀.wt i = g.H₀.wt j := fun {X} hX i j z => by_contra fun w => z (by
    have a : le_pow_base_bound X * ad D.L ℂ (g.P₀ *ᵥ h) = ad D.L ℂ (g.P₀ *ᵥ h) * le_pow_base_bound X :=
      span_le_of_mem (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (le_pow_base_bound X) ∘ₗ L.ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) (LinearMap.mulRight ℂ (le_pow_base_bound X) ∘ₗ L.ad_linear_map_simultaneous_diagonalization_lie D.L ℂ))
        (fun a m => show le_pow_base_bound X * ad D.L ℂ _ = ad D.L ℂ _ * le_pow_base_bound X by
          rw [← good_filter]; exact (mul_integral_extension_automorphism_4 _ _).symm.trans ((congrArg le_pow_base_bound (hX a m)).trans (mul_integral_extension_automorphism_4 _ _))) (t h h0)
    have b : g.P₀⁻¹ * (le_pow_base_bound X * g.P₀) * diagonal d = diagonal d * (g.P₀⁻¹ * (le_pow_base_bound X * g.P₀)) := by
      rw [← e, ← nonsing_inv_mul_cancel_left _ (ad g.H₀.L ℂ h * _) u, ← Matrix.mul_assoc g.P₀, Matrix.mul_assoc, Matrix.mul_assoc, l,
        Matrix.mul_assoc _ g.P₀, mul_nonsing_inv_cancel_left _ _ u, ← Matrix.mul_assoc (le_pow_base_bound X), a, Matrix.mul_assoc]
    have := congrFun₂ b i j
    rw [mul_diagonal, diagonal_mul] at this
    exact (sep i j w).mul_right_eq_zero.1 (by linear_combination -this))
  have k := key fun a m => by rw [f.1.1, f.2.2 a m]
  have col : ∀ i j, g.H₀.wt j = 0 → (g.P₀⁻¹ * (le_pow_base_bound θ * g.P₀)) i j = (Pi.single j 1 : vec_2 D.n ℂ) i := fun i j z => by
    have : le_pow_base_bound θ *ᵥ (g.P₀ *ᵥ Pi.single j 1) = g.P₀ *ᵥ Pi.single j 1 :=
      span_le_of_mem (W := LinearMap.eqLocus (le_pow_base_bound θ).mulVecLin LinearMap.id) (fun a m => funext fun i =>
        (RingHom.map_mulVec (Rat.castHom ℂ) θ a i).symm.trans (by rw [f.2.2 a m]; rfl))
        (t _ fun i w => Pi.single_eq_of_ne (fun e : i = j => w (e ▸ z)) _)
    have := congrFun (congrArg (g.P₀⁻¹ *ᵥ ·) this) i
    simp only [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
    rw [← this, mulVec_single_one]; rfl
  generalize hT : g.P₀⁻¹ * (le_pow_base_bound θ * g.P₀) = T at k col
  have dg : T = diagonal fun i => T i i := Matrix.ext fun i j => by
    by_cases c : i = j
    · rw [c, diagonal_apply_eq]
    rw [diagonal_apply_ne _ c]
    exact by_contra fun z => c (g.H₀.one i j (k i j z) fun w => z (by rw [col i j (k i j z ▸ w), Pi.single_eq_of_ne c]))
  have : g.P₀⁻¹ * (le_pow_base_bound X * g.P₀) * T = T * (g.P₀⁻¹ * (le_pow_base_bound X * g.P₀)) := Matrix.ext fun i j => by
    rw [dg, mul_diagonal, diagonal_mul]
    by_cases z : (g.P₀⁻¹ * (le_pow_base_bound X * g.P₀)) i j = 0
    · rw [z, mul_zero, zero_mul]
    by_cases w : g.H₀.wt i = 0
    · rw [col i i w, col j j (key hX i j z ▸ w), Pi.single_eq_same, Pi.single_eq_same, mul_comm]
    · rw [g.H₀.one i j (key hX i j z) w, mul_comm]
  have := congrArg (g.P₀ * · * g.P₀⁻¹) this
  simp only [← hT, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, Matrix.mul_one, ← mul_integral_extension_automorphism_4] at this
  exact Matrix.map_injective Rat.cast_injective this
theorem jac_times_prod (φ : contraction_like_map p →ₗ[ℚ] ℚ) (α : sq_matrix n ℚ) (u : sq_matrix n (contraction_like_map p)) : (semiconj_map p α * u).map φ = α * u.map φ ∧ (u * semiconj_map p α).map φ = u.map φ * α := by
  have : ∀ i j w, φ (semiconj_map p α i j * w) = α i j * φ w := fun i j w => by
    rw [← smul_eq_mul (α i j), ← map_smul]; exact congrArg φ (funext fun q => (Rat.smul_def _ _).symm)
  exact ⟨Matrix.ext fun i j => by simp only [map_apply, mul_apply, map_sum, this],
    Matrix.ext fun i j => by
      simp only [map_apply, mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, this, mul_comm]⟩
theorem cauchy_seq_rat_is_int {v : matrix_degree_bounded.transcendental_witness p} {m h} (t : matrix_degree_bounded.toroidal_decomposition_data v 𝔱 m h θ) : is_toroidal_homomorphism D 𝔱 θ := let ⟨⟨_, k⟩, f, _⟩ := t
  ⟨k.2.1, (isUnit_det_of_right_inverse (right_inv_2 k)).ne_zero, f⟩
theorem scalar_theta_commutation [Fact p.Prime] (h3 : 3 < p) (mk_indexed_function : ring_homomorphism_properties) (g : local_data_structure_weight_decomposition_proximity D 𝒞) {u : sq_matrix D.n (contraction_like_map p)} {τ} (h : is_admissible_triple_idempotent_eigenvalue_bounds 𝒞 D.y₀ D.y₀ u τ) (f : is_toroidal_homomorphism D g.𝔱 θ) :
    u * semiconj_map p θ = semiconj_map p θ * u := by
  obtain ⟨-, w, m, l⟩ := h
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have := centralizer_commutation_extension g (X := u.map φ) (fun a ha => ?_) f
  · rw [← (jac_times_prod φ θ u).1, ← (jac_times_prod φ θ u).2] at this
    rw [Matrix.sub_apply, map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)
  obtain ⟨d, A, -, d0, e, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_vectors a a
  have z : (ad D.L ℤ A).map (Int.cast : ℤ → ℚ) = (d : ℚ) • ad D.L ℚ a := (good_filter D.L (Int.castRingHom ℚ) A).trans (by
    rw [← L.ad_smul_linear_bilinear_symplectic_bounds, ← e]; rfl)
  have y : ad D.L ℝ D.y₀ *ᵥ int_to_rat_coe (cast_vec_int_to_rat A) = 0 := by
    rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat A))).mulVecLin)).2 ?_ g.tower_one_lower_bound.1.2.2
    rintro _ ⟨b, hb, rfl⟩
    refine funext fun i => ?_
    have := RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ (cast_vec_int_to_rat A)) b i
    rw [(g.tower_one_lower_bound.2.1 _).1 (e ▸ g.𝔱.smul_mem _ ha) b hb, good_filter] at this
    exact this.symm.trans (map_zero _)
  rw [← (jac_times_prod φ _ u).1, ← (jac_times_prod φ _ u).2, cross_relation_scalar h3 ⟨d, _, _, d0, z, z, fun N n0 => congruent_mod_iff_zmod_map_eq.2 ?_⟩ l l]
  rw [congruent_mod_iff_zmod_map_eq.1 (((𝒞.wf _ _ _ _ m).2.2.2.2 N n0 A).1), map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply _ (ad _ _ _),
    good_filter, good_filter]
  exact congrArg (ad D.L _ · * _) (funext fun i => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 (mk_indexed_function D 𝒞 τ _ w m A y N i n0)).symm)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
