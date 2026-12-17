module
public import Proofs.sl2_det_decomposition
public import Proofs.sl2_integrality_bound
public import Proofs.sl2z_modular_integrality
public import Proofs.fermat_local_dichotomy

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix MvPolynomial
open scoped MatrixGroups

private def integral_coeff_subring_valuation_height_bounds_5_3 (σ : Type) : Subring (MvPolynomial σ ℂ) where
  carrier := {P | ∀ m, P.coeff m ∈ integralClosure ℤ ℂ}
  mul_mem' {P Q} hP hQ m := by
    classical
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hP _) (hQ _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  add_mem' {P Q} hP hQ m := by
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
    exact Subalgebra.add_mem _ (hP m) (hQ m)
  zero_mem' m := by
    rw [show (0 : MvPolynomial σ ℂ).coeff m = 0 by simp]
    exact Subalgebra.zero_mem _
  neg_mem' {P} hP m := by
    rw [coeff_neg]
    exact Subalgebra.neg_mem _ (hP m)

private theorem C_mem_integral_coeff_subring {σ : Type} {c : ℂ} (hc : IsIntegral ℤ c) :
    C c ∈ integral_coeff_subring_valuation_height_bounds_5_3 σ := fun m => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact Subalgebra.zero_mem _

private theorem variable_in_set {σ : Type} (i : σ) :
    (X i : MvPolynomial σ ℂ) ∈ integral_coeff_subring_valuation_height_bounds_5_3 σ := fun m => by
  classical
  rw [coeff_X]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

private theorem bind_preserves_set {σ τ : Type} {f : σ → MvPolynomial τ ℂ}
    (hf : ∀ i, f i ∈ integral_coeff_subring_valuation_height_bounds_5_3 τ) {P : MvPolynomial σ ℂ} (hP : P ∈ integral_coeff_subring_valuation_height_bounds_5_3 σ) :
    bind₁ f P ∈ integral_coeff_subring_valuation_height_bounds_5_3 τ := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [bind₁_monomial]
  exact Subring.mul_mem _ (C_mem_integral_coeff_subring (hP d))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hf i) _)

private theorem matrix_entry_bottom_left_zero (l : ℕ) (b : Option (Fin l)) : congruence_matrix_family l b 1 0 = 0 := by
  cases b <;> simp [congruence_matrix_family]

private theorem upper_half_plane_matrix_formula {l : ℕ} (hl : 0 < l) (b : Option (Fin l)) (τ : ℍ) :
    ((farey_transform l b τ : ℍ) : ℂ) =
      (((congruence_matrix_family l b 0 0 : ℤ) : ℂ) * τ + ((congruence_matrix_family l b 0 1 : ℤ) : ℂ)) /
        ((congruence_matrix_family l b 1 1 : ℤ) : ℂ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases b with
  | none =>
    have hasFDeriv_im_of_hasDerivAt : 0 < ((l : ℂ) * τ).im := by simpa using mul_pos hl' τ.im_pos
    simp only [farey_transform, congruence_matrix_family]
    rw [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]
    simp
  | some k =>
    have hasFDeriv_im_of_hasDerivAt : 0 < (((τ : ℂ) + k.val) / l).im := by simpa using div_pos τ.im_pos hl'
    simp only [farey_transform, congruence_matrix_family]
    rw [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]
    simp

private theorem sl2_fixes_half_plane_point {l : ℕ} (hl : 0 < l) {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    {γ : SL(2, ℤ)} {b : Option (Fin l)} (h_sl2_decomp : A = γ.1 * congruence_matrix_family l b) (h_tau_pos : perm_preserves_agreement_sets A τ₀ τ₀) :
    γ • farey_transform l b τ₀ = τ₀ := by
  set w := farey_transform l b τ₀
  have hden : ((γ.1 1 0 : ℤ) : ℂ) * (w : ℂ) + ((γ.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, coe_im, Complex.zero_im] at hasFDeriv_im_of_hasDerivAt
    have eval_sum_result : γ.1 1 0 = 0 := by
      have := mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt
      rcases this with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 w.im_pos.ne'
    rw [eval_sum_result] at h
    have hd_one_one : γ.1 1 1 = 0 := by simpa using h
    have det_bound_divisibility := γ.2
    rw [Matrix.det_fin_two, eval_sum_result, hd_one_one] at det_bound_divisibility
    simp at det_bound_divisibility
  have hd : ((congruence_matrix_family l b 1 1 : ℤ) : ℂ) ≠ 0 := by
    cases b <;> simp [congruence_matrix_family, hl.ne']
  obtain ⟨_, hc⟩ := h_tau_pos
  have e : ∀ i j, A i j = ∑ k, γ.1 i k * congruence_matrix_family l b k j := fun i j => by
    rw [h_sl2_decomp, Matrix.mul_apply]
  simp only [Fin.sum_univ_two] at e
  rw [e 0 0, e 0 1, e 1 0, e 1 1, matrix_entry_bottom_left_zero] at hc
  push_cast at hc
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, upper_half_plane_matrix_formula hl]
  field_simp
  linear_combination hc

theorem heegner_point_valuation_dichotomy (hT : axiom_bundle_for_modular_invariant_program) {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p)
    (w' : HeightOneSpectrum (𝓞 M)) (h_l_in_ideal : ((l : 𝓞 M)) ∈ w'.asIdeal) (τ₀ : ℍ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_tau_pos : perm_preserves_agreement_sets A τ₀ τ₀)
    (k : Fin 3) (Ξ : (Fin 2 → ZMod p) → M)
    (h_stabilizer_3 : ∀ v, v ≠ 0 → ιM (Ξ v) = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ₀) :
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) - Ξ v ^ l) < 1) ∨
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) ^ l -
      Ξ ((l : ZMod p) • v)) < 1) := by
  obtain ⟨γ, b, h_sl2_decomp⟩ := sl2_decomposition_of_det_l_matrix hl A hA
  have hj : IsIntegral ℤ (modular_j_invariant_ratio τ₀) := integral_j_invariant_from_matrix hT hl hA h_tau_pos
  have h_sq_norm_le : γ • farey_transform l b τ₀ = τ₀ := sl2_fixes_half_plane_point hl.pos h_sl2_decomp h_tau_pos
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hG
  have h_four_l_lt_p_sq : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact ring_equiv_mul_div_identity ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have h_extension : G.det ≠ 0 := by
    have : G.det = (l : ZMod p) := by
      rw [hG, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
        ← RingHom.map_det, hA]
      simp
    rw [this]
    exact h_four_l_lt_p_sq
  have h_group : ∀ v, v ≠ 0 → G.mulVec v ≠ 0 := fun v boolean_component_weight h => boolean_component_weight (eq_zero_of_mulVec_eq_zero h_extension h)
  have hlv : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (l : ZMod p) • v ≠ 0 := fun v boolean_component_weight => smul_ne_zero h_four_l_lt_p_sq boolean_component_weight
  set W : (Fin 2 → ZMod p) → ℂ := fun v => (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p v τ₀ with hW
  have h_is_integral_12 : ∀ v, v ≠ 0 → IsIntegral ℤ (W v) := fun v boolean_component_weight =>
    integrality_of_special_value hT k p hj boolean_component_weight
  have all_integral_2 : ∀ v, v ≠ 0 → IsIntegral ℤ (Ξ v) := fun v boolean_component_weight => by
    have : IsIntegral ℤ (ιM (Ξ v)) := by rw [h_stabilizer_3 v boolean_component_weight]; exact h_is_integral_12 v boolean_component_weight
    exact (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 this
  let O : (Fin 2 → ZMod p) → 𝓞 M := fun v => if boolean_component_weight : v = 0 then 0 else ⟨Ξ v, all_integral_2 v boolean_component_weight⟩
  have hO : ∀ v, v ≠ 0 → algebraMap (𝓞 M) M (O v) = Ξ v := fun v boolean_component_weight => by simp [O, boolean_component_weight]; rfl
  let φ : 𝓞 M →+* ℂ := ιM.comp (algebraMap (𝓞 M) M)
  have hφ : ∀ v, v ≠ 0 → φ (O v) = W v := fun v boolean_component_weight => by
    simp only [φ, RingHom.comp_apply]
    rw [hO v boolean_component_weight, h_stabilizer_3 v boolean_component_weight]
  set s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0 with hs
  have hmem : ∀ a ∈ s, a ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  have key := fermat_last_theorem_local_dichotomy hl w' h_l_in_ideal s (fun a => O (G.mulVec a)) O
    (fun a => O ((l : ZMod p) • a)) ?_
  · have complex_sign_to_zmod2 : ∀ r : 𝓞 M, r ∈ w'.asIdeal → w'.valuation M (algebraMap (𝓞 M) M r) < 1 := fun r hr =>
      (w'.valuation_lt_one_iff_mem r).2 hr
    have tau_maps_into_o : ∀ v, v ≠ 0 → v ∈ s := fun v boolean_component_weight => Finset.mem_filter.2 ⟨Finset.mem_univ _, boolean_component_weight⟩
    rcases key with h | h
    · left
      intro v boolean_component_weight
      have := complex_sign_to_zmod2 _ (h v (tau_maps_into_o v boolean_component_weight))
      rwa [map_sub, map_pow, hO _ (h_group v boolean_component_weight), hO v boolean_component_weight] at this
    · right
      intro v boolean_component_weight
      have := complex_sign_to_zmod2 _ (h v (tau_maps_into_o v boolean_component_weight))
      rwa [map_sub, map_pow, hO _ (h_group v boolean_component_weight), hO _ (hlv v boolean_component_weight)] at this
  · intro m
    have h_log_bound_17 : ¬ l ∣ 6 * p := by
      intro h
      rcases (Nat.Prime.dvd_mul hl).1 h with reduction_coordinate_height_dichotomy | hp
      · have : l ≤ 6 := Nat.le_of_dvd (by norm_num) reduction_coordinate_height_dichotomy
        interval_cases l
        · omega
        · norm_num at hl
      · exact ring_equiv_mul_div_identity ((Nat.prime_dvd_prime_iff_eq hl Fact.out).1 hp)
    let f : Option (Fin 2 → ZMod p) → MvPolynomial (Fin 2 → ZMod p) ℂ :=
      fun o => o.elim (∑ a ∈ s, X a * C (W (G.mulVec a))) X
    have hf : ∀ o, f o ∈ integral_coeff_subring_valuation_height_bounds_5_3 _ := by
      rintro (_ | a)
      · exact Subring.sum_mem _ fun a ha => Subring.mul_mem _ (variable_in_set a)
          (C_mem_integral_coeff_subring (h_is_integral_12 _ (h_group a (hmem a ha))))
      · exact variable_in_set a
    have log_height_division_bound : IsIntegral ℤ ((bind₁ f (modular_polynomial_product k p l τ₀)).coeff m / l) := by
      have h_last_bound : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
      have hD' : modular_polynomial_product k p l τ₀ = C (l : ℂ) * (C (l : ℂ)⁻¹ * modular_polynomial_product k p l τ₀) := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h_last_bound, C_1, one_mul]
      have shift_deriv_mem : C (l : ℂ)⁻¹ * modular_polynomial_product k p l τ₀ ∈ integral_coeff_subring_valuation_height_bounds_5_3 _ := fun m' => by
        rw [coeff_C_mul, inv_mul_eq_div]
        exact integrality_of_coeff_div_prime hT k p l hl h_log_bound_17 hj m'
      rw [hD', map_mul, bind₁_C_right, coeff_C_mul, mul_div_cancel_left₀ _ h_last_bound]
      exact bind_preserves_set hf shift_deriv_mem m
    have scaled_product_param : bind₁ f (modular_polynomial_product k p l τ₀) = 0 - (f none - ∑ a ∈ s, X a * C (W a ^ l)) *
        (f none ^ l - ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a))) := by
      rw [modular_polynomial_product]
      simp only [map_sub, map_mul, map_prod, map_sum, map_pow, bind₁_X_right, bind₁_C_right]
      have h_g_decomposition : G = γ.1.map ((↑) : ℤ → ZMod p) * (congruence_matrix_family l b).map ((↑) : ℤ → ZMod p) := by
        rw [hG, h_sl2_decomp]
        exact Matrix.map_mul (f := Int.castRingHom (ZMod p))
      rw [Finset.prod_eq_zero (Finset.mem_univ b) ?_]
      · simp only [f, Option.elim, W, C_mul, hs]
      · rw [sub_eq_zero]
        simp only [f, Option.elim]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← C_mul]
        congr 2
        have := hT.theta_covariance k p γ ((congruence_matrix_family l b).map ((↑) : ℤ → ZMod p) *ᵥ a) (farey_transform l b τ₀)
        rw [h_sq_norm_le, Matrix.mulVec_mulVec, ← h_g_decomposition] at this
        change (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p (G *ᵥ a) τ₀ = _
        rw [this]
    change ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m ∈ w'.asIdeal
    have hsub : MvPolynomial.map φ ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) *
        ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l - ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))) =
        -(bind₁ f (modular_polynomial_product k p l τ₀)) := by
      rw [scaled_product_param]
      simp only [map_mul, map_sub, map_sum, map_pow, map_X, map_C, zero_sub, neg_neg]
      have e2 : ∑ x ∈ s, X x * C (φ (O (G *ᵥ x))) = f none := by
        change _ = ∑ a ∈ s, X a * C (W (G *ᵥ a))
        exact Finset.sum_congr rfl fun a ha => by rw [hφ _ (h_group a (hmem a ha))]
      have e1 : ∑ x ∈ s, X x * (C (φ (O (G *ᵥ x))) - C (φ (O x)) ^ l) =
          f none - ∑ x ∈ s, X x * C (W x) ^ l := by
        rw [← e2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a ha => by rw [hφ a (hmem a ha), mul_sub]
      have eval_rename_sum_inr_eq_aeval_map : ∑ x ∈ s, X x ^ l * C (φ (O ((l : ZMod p) • x))) =
          ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a)) :=
        Finset.sum_congr rfl fun a ha => by rw [hφ _ (hlv a (hmem a ha))]
      rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    set c := ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m with hc
    have hφc : φ c = -(bind₁ f (modular_polynomial_product k p l τ₀)).coeff m := by
      rw [hc, ← MvPolynomial.coeff_map, hsub, coeff_neg]
    have h_last_bound : (l : M) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hint : IsIntegral ℤ (algebraMap (𝓞 M) M c / l) := by
      rw [← isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective]
      have : ιM.toIntAlgHom (algebraMap (𝓞 M) M c / l) =
          -((bind₁ f (modular_polynomial_product k p l τ₀)).coeff m / l) := by
        rw [RingHom.toIntAlgHom_apply, map_div₀, map_natCast, ← neg_div]
        rw [← hφc]
        rfl
      rw [this]
      exact log_height_division_bound.neg
    let d : 𝓞 M := ⟨algebraMap (𝓞 M) M c / l, hint⟩
    have hd : algebraMap (𝓞 M) M d = algebraMap (𝓞 M) M c / l := rfl
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : c = (l : 𝓞 M) * d := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 M) M c = algebraMap (𝓞 M) M ((l : 𝓞 M) * d)
      rw [map_mul, map_natCast, hd]
      field_simp
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    exact Ideal.mul_mem_right _ _ h_l_in_ideal

end valuation_height_bounds_4
