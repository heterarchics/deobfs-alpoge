module
public import Proofs.theta_function_bidegree_pair

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private theorem eval2_hom_comp_eq_eval2 {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (P : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f P z = eval₂ i (fun c => f c z) P := by
  have h := map_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f
    (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hc] at h
  exact h

private theorem ideal_membership_iff_vanishing_gaussian_theta_transformations_6 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    P ∈ extended_vanishing_ideal L i τ M ↔ ∀ z, eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0 := by
  unfold extended_vanishing_ideal
  rw [RingHom.mem_ker]
  constructor
  · intro h z
    have hz := congrFun h z
    rw [eval2_hom_comp_eq_eval2] at hz
    exact hz
  · intro h
    funext z
    rw [eval2_hom_comp_eq_eval2]
    exact h z

private theorem algebra_map_nonzero_of_eval_nonzero {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} (hρ : kernel_equals_evaluation_ideal L i τ M F ρ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ)
    (hz : eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P ≠ 0) : ρ P ≠ 0 := by
  intro h
  have hmem : P ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
  rw [hρ, ideal_membership_iff_vanishing_gaussian_theta_transformations_6] at hmem
  exact hz (hmem z)

private theorem eval2_substitution_sum_elim {L : Type} [Field L] (i : L →+* ℂ)
    (y : derivation_rank_kernel_structure g M → L) (v : derivation_rank_kernel_structure g M → ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) L) :
    eval₂ i v (eval_sum_elim_substitution y P) = eval₂ i (Sum.elim (i ∘ y) v) P := by
  unfold eval_sum_elim_substitution
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext c
  cases c <;> simp

private theorem weighted_homogeneous_scaling_gaussian_theta_transformations_2 {σ τ L : Type} [CommSemiring L] (i : L →+* ℂ) (κ : ℂ)
    (u : σ → ℂ) (v : τ → ℂ) (P : MvPolynomial (σ ⊕ τ) L) (d : ℕ)
    (hP : P.IsWeightedHomogeneous (Sum.elim (fun _ => 1) fun _ => 0) d) :
    eval₂ i (Sum.elim (κ • u) v) P = κ ^ d * eval₂ i (Sum.elim u v) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod]
  have key : ∀ x, Sum.elim (κ • u) v x ^ m x =
      κ ^ (m x * Sum.elim (fun _ => 1) (fun _ => 0) x) * Sum.elim u v x ^ m x := by
    intro x
    cases x with
    | inl a => simp [mul_pow]
    | inr b => simp
  rw [Finset.prod_congr rfl fun x _ => key x, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ m.support, m x * Sum.elim (fun _ => 1) (fun _ => 0) x = d := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hsum]
  ring

private theorem substituted_poly_preserves_homogeneity {L : Type} [Field L] (y : derivation_rank_kernel_structure g M → L)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) L) (e : ℕ)
    (hP : P.IsWeightedHomogeneous (right_weight g M) e) :
    (eval_sum_elim_substitution y P).IsHomogeneous e := by
  classical
  unfold eval_sum_elim_substitution
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, Finsupp.prod]
  have H_product_rule : (∏ x ∈ m.support, (Sum.elim (fun c => C (y c)) X x :
      MvPolynomial (derivation_rank_kernel_structure g M) L) ^ m x).IsHomogeneous
        (∑ x ∈ m.support, right_weight g M x * m x) := by
    refine IsHomogeneous.prod _ _ _ fun x _ => ?_
    cases x with
    | inl c => simpa [right_weight] using (isHomogeneous_C _ (y c)).pow (m (Sum.inl c))
    | inr c => simpa [right_weight] using (isHomogeneous_X L c).pow (m (Sum.inr c))
  have hsum : ∑ x ∈ m.support, right_weight g M x * m x = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul, mul_comm]
  rw [hsum] at H_product_rule
  simpa [algebraMap_eq] using H_product_rule.C_mul (P.coeff m)

private theorem coeffs_in_range_implies_lift {σ L : Type} [Field L] (i : L →+* ℂ) (A : MvPolynomial σ ℂ)
    (hA : ∀ m, A.coeff m ∈ i.range) : ∃ A' : MvPolynomial σ L, A'.map i = A := by
  classical
  have h : A ∈ Set.range (MvPolynomial.map i) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact RingHom.mem_range.mp (hA m)
  exact h

private theorem weighted_homogeneous_int_to_rat {σ L : Type} [Field L] (i : L →+* ℂ) {w : σ → ℕ}
    {n : ℕ} {P : MvPolynomial σ L} (h : (P.map i).IsWeightedHomogeneous w n) :
    P.IsWeightedHomogeneous w n := by
  intro m hm
  apply h
  rw [coeff_map]
  exact (map_ne_zero i).mpr hm

private theorem nonzero_eval_implies_nonzero_coefficient {T : Finset (derivation_rank_kernel_structure g M)}
    (τ : Matrix (Fin g) (Fin g) ℂ) (hT : good_finset_gaussian_theta_transformations M T)
    (h : eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T) ≠ 0) : ∃ c, theta_series_zero_linear_term M τ c ≠ 0 := by
  have h0 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨Nat.zero_lt_two, Nat.zero_lt_two⟩
  obtain ⟨c, hc, -⟩ := hT.2.2.2 h0
  refine ⟨c, ?_⟩
  simp only [product_of_variables_gaussian_theta_transformations, map_prod, eval_X] at h
  exact (Finset.prod_ne_zero_iff.mp h) c hc

theorem opaque_main_result_statement : main_theorem_statement_gaussian_theta_transformations_2 := by
  intro h_poly_comb_prop height_bound_witness hMod h_aeval_nonzero h_equivariant_perm h_ideal_containment nonvanishing_period cyclic_cond hcyc group_morphism_eq_of_hom_eq divisibility_prop h_eval_product _ g
  obtain ⟨M₁, hM₁, h_intro_var_5⟩ := h_poly_comb_prop g
  obtain ⟨M₂, hM₂, term_hxtykw⟩ := h_ideal_containment g
  obtain ⟨M₃, h_m3_exists, intro_variable⟩ := divisibility_prop g
  refine ⟨M₁ * M₂ * M₃ * 4, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM₁ hM₂) h_m3_exists) (by norm_num),
    fun M hM hdvd => ?_⟩
  have h1 : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * 4, by ring⟩ hdvd
  have h2 : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * 4, by ring⟩ hdvd
  have h3 : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * 4, by ring⟩ hdvd
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  intro τ hτ L _ _ i y hy hζ F _ _ ρ hρ
  obtain ⟨I, hI⟩ := intro_variable M hM h3 τ hτ 0
  obtain ⟨T, hT, type_nonempty⟩ := h_eval_product g M hM h4 τ hτ
  obtain ⟨b, hb⟩ := nonzero_eval_implies_nonzero_coefficient τ hT type_nonempty
  obtain ⟨A, B, d, e, hAK, hBK, hA, hB, fiber_product_construction, z₁, h_fiber_eq, h_final_6⟩ := h_intro_var_5 M hM h1 τ hτ I b hb ⟨0, hI⟩
  have hrhs : (2 * Real.pi * Complex.I) ^ g * eval (theta_function_gaussian_theta_transformations_2 M τ z₁) A *
      theta_series_zero_linear_term M τ b ^ 2 * theta_series_with_shift_gaussian_theta_transformations_3 M τ z₁ (I none) ^ (g + 1) ≠ 0 := by
    rw [← fiber_product_construction τ hτ z₁]
    exact mul_ne_zero h_fiber_eq h_final_6
  have h_det_eq : eval (theta_function_gaussian_theta_transformations_2 M τ z₁) A ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  have hc₀ : theta_series_with_shift_gaussian_theta_transformations_3 M τ z₁ (I none) ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  obtain ⟨⟨ζ', hζ'⟩, -⟩ := hcyc M hM L i i hζ
  obtain ⟨dominates_level, rfl⟩ := coeffs_in_range_implies_lift i A fun m => cyclic_cond M L i ζ' hζ' _ (hAK m)
  obtain ⟨schanuel_style_algebraicity, rfl⟩ := coeffs_in_range_implies_lift i B fun m => cyclic_cond M L i ζ' hζ' _ (hBK m)
  have a_jl_decomposition : bidegree dominates_level d e :=
    ⟨weighted_homogeneous_int_to_rat i hA.1, weighted_homogeneous_int_to_rat i hA.2⟩
  have h_alg_indep_basis : bidegree schanuel_style_algebraicity d e :=
    ⟨weighted_homogeneous_int_to_rat i hB.1, weighted_homogeneous_int_to_rat i hB.2⟩
  obtain ⟨infinite_place_coefficient_data, h_second_component_14⟩ := hy
  have hsub : ∀ (z : Fin g → ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) L),
      P.IsWeightedHomogeneous (left_weight g M) d →
      eval (theta_function_gaussian_theta_transformations_2 M τ z) (P.map i) =
        infinite_place_coefficient_data ^ d * eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (eval_sum_elim_substitution y P) := by
    intro z P hP
    rw [eval_map, eval2_substitution_sum_elim, ← weighted_homogeneous_scaling_gaussian_theta_transformations_2 i infinite_place_coefficient_data _ _ P d hP]
    unfold theta_function_gaussian_theta_transformations_2
    rw [h_second_component_14]
  have h_rho_eval_nonzero : ρ (eval_sum_elim_substitution y dominates_level) ≠ 0 := by
    refine algebra_map_nonzero_of_eval_nonzero hρ _ z₁ fun h => h_det_eq ?_
    rw [hsub z₁ dominates_level a_jl_decomposition.1, h, mul_zero]
  have rho_le_iterate : ρ (eval_sum_elim_substitution y schanuel_style_algebraicity) ≠ 0 := by
    refine algebra_map_nonzero_of_eval_nonzero hρ _ z₁ fun h => h_fiber_eq ?_
    rw [hsub z₁ schanuel_style_algebraicity h_alg_indep_basis.1, h, mul_zero]
  have h_ne_zero_5 : ρ (X (I none)) ≠ 0 :=
    algebra_map_nonzero_of_eval_nonzero hρ _ z₁ (by rwa [eval₂_X])
  obtain ⟨z₀, hz₀⟩ := nonvanishing_period g M τ hM hτ (zero_cocycle hM)
  have h_delta_bound_7 : ρ (X (zero_cocycle hM)) ≠ 0 :=
    algebra_map_nonzero_of_eval_nonzero hρ _ z₀ (by rwa [eval₂_X])
  have hyb : y b ≠ 0 := by
    intro h
    apply hb
    rw [h_second_component_14]
    simp [h]
  have hgen := term_hxtykw M hM h2 τ hτ L i y ⟨infinite_place_coefficient_data, h_second_component_14⟩ hζ
  obtain ⟨x, hx, h_prod_ne_zero⟩ := h_equivariant_perm g M hM τ hτ L i F ρ hρ h_delta_bound_7 hgen I ⟨z₁, h_final_6⟩
  obtain ⟨m₀, unitary_inverse_product, hmf⟩ := hMod g M hM L y F ρ b (eval_sum_elim_substitution y dominates_level)
    (eval_sum_elim_substitution y schanuel_style_algebraicity) e x (substituted_poly_preserves_homogeneity y dominates_level e a_jl_decomposition.2)
    (substituted_poly_preserves_homogeneity y schanuel_style_algebraicity e h_alg_indep_basis.2) h_rho_eval_nonzero rho_le_iterate hyb h_delta_bound_7 h_prod_ne_zero
  refine ⟨m₀, fun s k hk homomorphism_lift_via_surjection σ hσ τ' κ hτ' existence_of_differentiable_determinant_function h_ideal_membership_6 => ?_⟩
  obtain ⟨φ, hφ⟩ := group_morphism_eq_of_hom_eq L i s
  have phi_comp_i_eq_s : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  have h_root_unity_map : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k := by
    rw [← hζ', hφ, homomorphism_lift_via_surjection ζ' hζ']
  have h_const_apply := height_bound_witness g M hM φ k hk h_root_unity_map σ hσ I b (dominates_level.map i) (schanuel_style_algebraicity.map i) hAK hBK fiber_product_construction τ' hτ'
  simp only [map_map, phi_comp_i_eq_s] at h_const_apply
  have hε : ∀ c : derivation_rank_kernel_structure g M, twisting_factor M k c ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hκ : κ ≠ 0 := by
    obtain ⟨T', hT', h_extension⟩ := h_eval_product g M hM h4 τ' hτ'
    obtain ⟨c', hc'⟩ := nonzero_eval_implies_nonzero_coefficient τ' hT' h_extension
    intro h
    have hc := congrFun h_ideal_membership_6 (σ.symm c')
    simp only [h, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at hc
    exact mul_ne_zero (hε _) hc' hc
  exact h_aeval_nonzero g M hM L y F ρ m₀ I b dominates_level schanuel_style_algebraicity d e s τ' σ (twisting_factor M k) κ a_jl_decomposition h_alg_indep_basis hyb hκ h_rho_eval_nonzero h_ne_zero_5
    (fun j => by rw [unitary_inverse_product j]; exact hx j) hmf hτ' hε existence_of_differentiable_determinant_function h_ideal_membership_6 h_const_apply

end bounded_height_framework_2.gaussian_theta_transformations
