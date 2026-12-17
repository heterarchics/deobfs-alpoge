module
public import Proofs.commutative_pair_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.commutativity_under_representation_2
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Matrix TrivSqZeroExt

section Laws
variable {𝒞 : Cone} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) {S S' : Type} [CommRing S] [CommRing S']

theorem aeval_composition_aeval_homogeneous_representation {σ : Type} (h : S →+* S') (x : σ → S) (P : MvPolynomial σ ℤ) :
    aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem commutes_with_ring_hom_commutativity_under_representation_2 (h : S →+* S') (x v : 𝒞.θ ⊕ 𝒞.η → S) (a e e') :
    𝓗.swap_properties (h ∘ x) a (h ∘ v) e e' = h (𝓗.swap_properties x a v e e') := by
  simp [cone_polynomial_data.swap_properties, aeval_composition_aeval_homogeneous_representation, map_sum]

theorem commutes_with_ring_hom_commutativity_under_representation_3 (h : S →+* S') (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ e j) :
    𝓗.embed_option_sigma (h ∘ x) E₀ e j = h (𝓗.embed_option_sigma x E₀ e j) := aeval_composition_aeval_homogeneous_representation h x _

theorem linear_in_second_arg {ι : Type} (s : Finset ι) (x : 𝒞.θ ⊕ 𝒞.η → S) (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (a e e') : 𝓗.swap_properties x a (fun l => ∑ i ∈ s, c i * w i l) e e' = ∑ i ∈ s, c i * 𝓗.swap_properties x a (w i) e e' := by
  simp only [cone_polynomial_data.swap_properties, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem scalar_mul_commutativity_under_representation (x v : 𝒞.θ ⊕ 𝒞.η → S) (r : S) (a e e') :
    𝓗.swap_properties x a (fun l => r * v l) e e' = r * 𝓗.swap_properties x a v e e' := by
  simp only [cone_polynomial_data.swap_properties, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem preserved_under_ring_hom_commutativity_under_representation (h : S →+* S') {x v : 𝒞.θ ⊕ 𝒞.η → S} (H : 𝓗.commutative_pair_conditions x v) :
    𝓗.commutative_pair_conditions (h ∘ x) (h ∘ v) := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨by rw [commutes_with_ring_hom_commutativity_under_representation_2, commutes_with_ring_hom_commutativity_under_representation_2, h₁], fun b => ?_, fun E₀ => ?_⟩
  · simp only [commutes_with_ring_hom_commutativity_under_representation_2, Function.comp_apply]
    simpa only [map_mul, map_pow] using congrArg h (h₂ b)
  · simp only [commutes_with_ring_hom_commutativity_under_representation_2, commutes_with_ring_hom_commutativity_under_representation_3, aeval_composition_aeval_homogeneous_representation]
    simpa only [map_mul, map_sum] using congrArg h (h₃ E₀)

theorem reflected_by_injective_ring_hom (h : S →+* S') (hh : Function.Injective h) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (H : 𝓗.commutative_pair_conditions (h ∘ x) (h ∘ v)) : 𝓗.commutative_pair_conditions x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨hh (by rwa [commutes_with_ring_hom_commutativity_under_representation_2, commutes_with_ring_hom_commutativity_under_representation_2] at h₁), fun b => hh ?_, fun E₀ => hh ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow]
    simpa only [commutes_with_ring_hom_commutativity_under_representation_2, Function.comp_apply] using h₂ b
  · rw [map_mul, map_sum]
    simp only [map_mul]
    simpa only [commutes_with_ring_hom_commutativity_under_representation_2, commutes_with_ring_hom_commutativity_under_representation_3, aeval_composition_aeval_homogeneous_representation] using h₃ E₀

theorem finite_linear_combination {ι : Type} (s : Finset ι) {x : 𝒞.θ ⊕ 𝒞.η → S} (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (H : ∀ i ∈ s, 𝓗.commutative_pair_conditions x (w i)) : 𝓗.commutative_pair_conditions x fun l => ∑ i ∈ s, c i * w i l := by
  intro a e e'
  simp only [linear_in_second_arg]
  refine ⟨Finset.sum_congr rfl fun i hi => by rw [(H i hi a e e').1], fun b => ?_, fun E₀ => ?_⟩
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by linear_combination c i * (H i hi a e e').2.1 b
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := (H i hi a e e').2.2 E₀
    calc aeval x (𝓗.D E₀) * (c i * 𝓗.swap_properties x a (w i) e e')
        = c i * (aeval x (𝓗.D E₀) * 𝓗.swap_properties x a (w i) e e') := by ring
      _ = ∑ j, c i * (𝓗.embed_option_sigma x E₀ e j * 𝓗.swap_properties x a (w i) (E₀ j) e') := by rw [h, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun j _ => by ring

theorem hasse_deriv_scalar_cancellation {F : Type} [Field F] {x v : 𝒞.θ ⊕ 𝒞.η → F} {r : F} (hr : r ≠ 0)
    (H : 𝓗.commutative_pair_conditions x fun l => r * v l) : 𝓗.commutative_pair_conditions x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  simp only [scalar_mul_commutativity_under_representation] at h₁ h₂ h₃
  refine ⟨mul_left_cancel₀ hr h₁, fun b => mul_left_cancel₀ hr ?_, fun E₀ => mul_left_cancel₀ hr ?_⟩
  · linear_combination h₂ b
  · rw [Finset.mul_sum]
    have hs : ∑ j, r * (𝓗.embed_option_sigma x E₀ e j * 𝓗.swap_properties x a v (E₀ j) e') =
        ∑ j, 𝓗.embed_option_sigma x E₀ e j * (r * 𝓗.swap_properties x a v (E₀ j) e') :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    linear_combination h₃ E₀

end Laws

section Dual
variable {σ S B L : Type} [CommRing S] [CommRing B] [CommRing L]

def mv_polynomial_to_triv_sq_zero_ext (x v : σ → S) : MvPolynomial σ ℤ →+* TrivSqZeroExt S S :=
  (aeval fun l => inl (x l) + inr (v l) : MvPolynomial σ ℤ →ₐ[ℤ] TrivSqZeroExt S S).toRingHom

theorem triv_sq_zero_ext_fst_is_aeval (x v : σ → S) (P : MvPolynomial σ ℤ) : (mv_polynomial_to_triv_sq_zero_ext x v P).fst = aeval x P := by
  have h : (fstHom ℤ S S).comp (aeval fun l => inl (x l) + inr (v l)) = aeval x :=
    MvPolynomial.algHom_ext fun l => by simp
  exact DFunLike.congr_fun h P

theorem triv_sq_zero_ext_snd_is_derivative [Fintype σ] [DecidableEq σ] (x v : σ → S) (P : MvPolynomial σ ℤ) :
    (mv_polynomial_to_triv_sq_zero_ext x v P).snd = ∑ l, v l * aeval x (pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [mv_polynomial_to_triv_sq_zero_ext]
  | add p q hp hq => simp only [map_add, snd_add, hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p l hp =>
    have h₁ : (mv_polynomial_to_triv_sq_zero_ext x v (X l)).fst = x l := by simp [mv_polynomial_to_triv_sq_zero_ext]
    have h₂ : (mv_polynomial_to_triv_sq_zero_ext x v (X l)).snd = v l := by simp [mv_polynomial_to_triv_sq_zero_ext]
    rw [map_mul, snd_mul, hp, h₁, h₂, triv_sq_zero_ext_fst_is_aeval]
    have hs : ∀ m, v m * aeval x (pderiv m (p * X l)) =
        v m * aeval x (pderiv m p) * x l + if m = l then v l * aeval x p else 0 := by
      intro m
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : m = l
      · subst h
        simp
        ring
      · simp [Pi.single_apply, Ne.symm h, h]
        ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul,
      smul_eq_mul, op_smul_eq_mul]
    ring

def dual_number_construction {R : Type} [CommRing R] [Algebra R L] (h : B →+* L) (d : Derivation R L L) :
    B →+* TrivSqZeroExt L L where
  toFun b := inl (h b) + inr (d (h b))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

theorem triv_sq_zero_ext_jacobian_identity {ι : Type} [Fintype ι] [DecidableEq ι] [inst : Algebra ℤ B] {f : ι → B} {W : B}
    (dual_basis_structure_galois_valuation_descent : descent_data_frobenius_lifting.kaehler_derivation_splitting ℤ f W) (ψ : B →+* TrivSqZeroExt L L) (b : B) :
    (ψ W).fst * (ψ b).snd = ∑ i, (ψ (dual_basis_structure_galois_valuation_descent.part i b)).fst * (ψ (f i)).snd := by
  obtain rfl : inst = Ring.toIntAlgebra B := Subsingleton.elim _ _
  letI : Algebra B L := ((fstHom ℤ L L).toRingHom.comp ψ).toAlgebra
  let δ : B →+ L := { toFun := fun b => (ψ b).snd, map_zero' := by simp, map_add' := fun a b => by simp }
  let D : Derivation ℤ B L := Derivation.mk' δ.toIntLinearMap fun a b => by
    simp [δ, snd_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, op_smul_eq_mul]
    ring
  have key := congrArg D.liftKaehlerDifferential (dual_basis_structure_galois_valuation_descent.expand b)
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra] at key
  simpa [D, δ] using key

end Dual

theorem transfer_commutativity_instance : transfer_commutativity := by
  intro g M s T R U _ _ _ hU hgen F _ _ x hx v ratio_le_sum_cross
  obtain ⟨α, hα⟩ := hx.2
  obtain ⟨n, b, hn, hΔ⟩ := (hU α).2
  have cone_delta_ne_zero : aeval x (T.cone.Δ α) ≠ 0 := by
    rw [hΔ, map_nsmul, nsmul_eq_mul]
    refine mul_ne_zero ?_ hα.ne_zero
    exact_mod_cast (Nat.pos_of_dvd_of_pos hn (pow_pos (Nat.factorial_pos s) b)).ne'
  obtain ⟨k, f, E, h_sign_zmod2_2, -, q, hq⟩ := T.cone_div_cond α
  have h_aeval_ne_zero_15 : aeval x (T.ch k) ≠ 0 := fun h => cone_delta_ne_zero (by rw [hq]; simp [h])
  have hWx : aeval x (T.cone.W f) ≠ 0 := fun h => cone_delta_ne_zero (by rw [hq]; simp [h])
  set u : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ := C (T.N₀ : ℤ) * T.ch k with hu
  have h_tendsto_sum : aeval x u ≠ 0 := by
    have hC : aeval x (C (T.N₀ : ℤ) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) = (T.N₀ : F) := by simp
    rw [hu, map_mul, hC]
    exact mul_ne_zero (by exact_mod_cast T.cone_pos.ne') h_aeval_ne_zero_15
  let ι := algebraMap T.cone.quotient_ring_2 (T.cone.localization_away_x u)
  let dual_basis_structure_galois_valuation_descent : descent_data_frobenius_lifting.kaehler_derivation_splitting ℤ (fun s => ι (T.cone.int_to_zmod_map (X (.inl (T.theta_equiv.symm (T.phi_equiv_frame f s))))))
      (ι (T.cone.int_to_zmod_map (T.cone.W f))) := T.comm_ring_polynomial_derivative_structure T.N₀ dvd_rfl k f h_sign_zmod2_2
  have hI : ∀ G ∈ T.cone.I, mv_polynomial_to_triv_sq_zero_ext x v G = 0 := fun G hG => by
    ext
    · rw [triv_sq_zero_ext_fst_is_aeval, hx.1 G hG]
      rfl
    · rw [triv_sq_zero_ext_snd_is_derivative]
      exact ratio_le_sum_cross G hG
  let h_iso_2 : T.cone.quotient_ring_2 →+* TrivSqZeroExt F F := Ideal.Quotient.lift T.cone.I (mv_polynomial_to_triv_sq_zero_ext x v) hI
  have h_period_pair_eq_2 : IsUnit (h_iso_2 (T.cone.int_to_zmod_map u)) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    simpa [h_iso_2, triv_sq_zero_ext_fst_is_aeval] using h_tendsto_sum
  let ψ : T.cone.localization_away_x u →+* TrivSqZeroExt F F := IsLocalization.Away.lift (T.cone.int_to_zmod_map u) h_period_pair_eq_2
  have hψ : ∀ P, ψ (ι (T.cone.int_to_zmod_map P)) = mv_polynomial_to_triv_sq_zero_ext x v P := fun P => by
    simp [ψ, h_iso_2, ι, IsLocalization.Away.lift_eq]
  let φ : T.cone.localization_away_x u →+* F := (fstHom ℤ F F).toRingHom.comp ψ
  have hφ : ∀ P, φ (ι (T.cone.int_to_zmod_map P)) = aeval x P := fun P => by
    simp [φ, hψ, triv_sq_zero_ext_fst_is_aeval]
  have h_monic_nonvanishing : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.ker_eq_i]
    exact hG
  let ρ₀ : T.cone.quotient_ring_2 →+* fraction_ring_of_integral_domain g := Ideal.Quotient.lift T.cone.I T.ρ h_monic_nonvanishing
  have h_q_pow_le_rho : Function.Injective ρ₀ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, ← T.ker_eq_i]
    exact ha
  have h_is_unit_8 : IsUnit (ρ₀ (T.cone.int_to_zmod_map u)) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hmem : u ∈ T.cone.I := (Ideal.Quotient.eq_zero_iff_mem).mp (h_q_pow_le_rho (h.trans (map_zero ρ₀).symm))
    have hch : T.ρ (T.ch k) ≠ 0 := fun h' => T.h_not_in_cone k (by rw [← T.ker_eq_i]; exact h')
    have hN : (T.N₀ : fraction_ring_of_integral_domain g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (fraction_ring_of_integral_domain g))]
      exact (map_ne_zero _).mpr (by exact_mod_cast T.cone_pos.ne')
    have h_applied_result_3 := h_monic_nonvanishing u hmem
    rw [hu, map_mul, show T.ρ (C (T.N₀ : ℤ)) = (T.N₀ : fraction_ring_of_integral_domain g) by simp] at h_applied_result_3
    exact mul_ne_zero hN hch h_applied_result_3
  let ρ₁ : T.cone.localization_away_x u →+* fraction_ring_of_integral_domain g := IsLocalization.Away.lift (T.cone.int_to_zmod_map u) h_is_unit_8
  have h_psi_prop_3 : ∀ P, ρ₁ (ι (T.cone.int_to_zmod_map P)) = T.ρ P := fun P => by
    simp [ρ₁, ρ₀, ι, IsLocalization.Away.lift_eq]
  have rho1_lift_eq_rho0 : ∀ a, ρ₁ (ι a) = ρ₀ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hinj : Function.Injective ρ₁ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := T.cone.localization_away_x u) (Submonoid.powers (T.cone.int_to_zmod_map u)) y
    dsimp only at hy ⊢
    have h := congrArg ρ₁ (IsLocalization.mk'_spec (T.cone.localization_away_x u) a s)
    rw [map_mul, hy, zero_mul, rho1_lift_eq_rho0, eq_comm, ← map_zero ρ₀] at h
    rw [h_q_pow_le_rho h, IsLocalization.mk'_zero]
  let cone_map : extended_domain_as_option g → T.cone.θ ⊕ T.cone.η := fun i => .inl (T.theta_equiv.symm (T.phi_equiv_frame f i))
  let wt : extended_domain_as_option g → T.cone.θ ⊕ T.cone.η → fraction_ring_of_integral_domain g := fun i l => ρ₁ (dual_basis_structure_galois_valuation_descent.part i (ι (T.cone.int_to_zmod_map (X l))))
  let projected_coordinate : extended_domain_as_option g → T.cone.θ ⊕ T.cone.η → fraction_ring_of_integral_domain g := fun t l => derivation_from_pi_single_element g t (T.ρ (X l))
  let complex_structure_I : Matrix (extended_domain_as_option g) (extended_domain_as_option g) (fraction_ring_of_integral_domain g) := Matrix.of fun i t => projected_coordinate t (cone_map i)
  have hgexp : ∀ t l, T.ρ (T.cone.W f) * projected_coordinate t l = ∑ i, wt i l * complex_structure_I i t := by
    intro t l
    have h := triv_sq_zero_ext_jacobian_identity dual_basis_structure_galois_valuation_descent (dual_number_construction ρ₁ (derivation_from_pi_single_element g t)) (ι (T.cone.int_to_zmod_map (X l)))
    simp only [dual_number_construction, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, snd_add, fst_inl, fst_inr,
      snd_inl, snd_inr, add_zero, zero_add, h_psi_prop_3] at h
    exact h
  have left_kernel_of_one_minus_eps : complex_structure_I.det ≠ 0 := by
    intro h0
    have det_ratio_eq : bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (fun s => theta_series_with_characteristic M (T.phi_equiv_frame f s)) = 0 := by
      apply IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
      rw [map_zero, ← h0, bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def, RingHom.map_det]
      congr 1
      ext i t
      simp [complex_structure_I, projected_coordinate, cone_map, derivation_from_pi_single_element, T.rho_inl_eq_theta, bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.Derivation.derivation_commutes_with_algebra_map_ring_localization_derivation]
    apply h_sign_zmod2_2
    rw [← T.ker_eq_i, RingHom.mem_ker, T.cone_image_eq, frame_polynomial_gaussian_theta_transformations, residue_integral_transform, det_ratio_eq]
    simp
  have hwt : ∀ i, wt i = fun l => ∑ t, (T.ρ (T.cone.W f) * complex_structure_I⁻¹ t i) * projected_coordinate t l := by
    intro i
    funext l
    have hinv : complex_structure_I * complex_structure_I⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr left_kernel_of_one_minus_eps)
    calc wt i l = ∑ j, wt j l * (complex_structure_I * complex_structure_I⁻¹) j i := by simp [hinv, Matrix.one_apply]
      _ = ∑ t, (∑ j, wt j l * complex_structure_I j t) * complex_structure_I⁻¹ t i := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [← hgexp t l]; ring
  have hB : ∀ i, (construct_cone_data T R U).commutative_pair_conditions (fun l => ι (T.cone.int_to_zmod_map (X l)))
      fun l => dual_basis_structure_galois_valuation_descent.part i (ι (T.cone.int_to_zmod_map (X l))) := by
    intro i
    refine reflected_by_injective_ring_hom _ ρ₁ hinj ?_
    have e₁ : (ρ₁ ∘ fun l => ι (T.cone.int_to_zmod_map (X l))) = fun l => T.ρ (X l) := funext fun l => h_psi_prop_3 _
    have e₂ : (ρ₁ ∘ fun l => dual_basis_structure_galois_valuation_descent.part i (ι (T.cone.int_to_zmod_map (X l)))) = wt i := rfl
    rw [e₁, e₂, hwt i]
    exact finite_linear_combination _ _ _ _ fun t _ => hgen t
  have hx' : (φ ∘ fun l => ι (T.cone.int_to_zmod_map (X l))) = x := funext fun l => by simp [hφ]
  have exp_nilpotent_intertiner : (fun l => aeval x (T.cone.W f) * v l) =
      fun l => ∑ i, v (cone_map i) * φ (dual_basis_structure_galois_valuation_descent.part i (ι (T.cone.int_to_zmod_map (X l)))) := by
    funext l
    have h := triv_sq_zero_ext_jacobian_identity dual_basis_structure_galois_valuation_descent ψ (ι (T.cone.int_to_zmod_map (X l)))
    have h₂ : ∀ l, (mv_polynomial_to_triv_sq_zero_ext x v (X l)).snd = v l := fun l => by simp [mv_polynomial_to_triv_sq_zero_ext]
    simp only [hψ, triv_sq_zero_ext_fst_is_aeval, h₂] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine hasse_deriv_scalar_cancellation _ hWx ?_
  rw [exp_nilpotent_intertiner]
  refine finite_linear_combination _ _ _ _ fun i _ => ?_
  have := preserved_under_ring_hom_commutativity_under_representation _ φ (hB i)
  rwa [hx'] at this

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.commutativity_under_representation_2
