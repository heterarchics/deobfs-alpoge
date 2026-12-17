module
public import Proofs.weierstrass_period_lattice_2
public import Proofs.modular_form_sl2_action

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane Matrix CongruenceSubgroup
open modular_form_sl2z_action modular_form_sl2z_action.number_field_counting_bounds
open scoped MatrixGroups ModularForm Classical

theorem alternative_torsion_galois_modular_form_implication : alternative_implication_chain_valuation_height_bounds_5_3 := by
  intro twisted_period_equiv intro_hyp_3 h_param_4 h_weierstrass_surjective h_phi_2 F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hκ hρ hM
  have hμ : μ ≠ 0 := hM.1
  have hp3 : 3 ≤ p := by omega
  have h_even_k : Even k := by
    rcases hT.2.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  have h2 : ∀ a : Fin 2 → ZMod p, a + a = 0 → a = 0 := by
    have h_pow_le_pow_7 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    intro a ha
    funext i
    have : (2 : ZMod p) * a i = 0 := by rw [two_mul]; exact congrFun ha i
    exact (mul_eq_zero.1 this).resolve_left h_pow_le_pow_7
  obtain ⟨eta2_over_eta3_cubed, hg3, hc3⟩ := intro_hyp_3 p 3 le_rfl
  obtain ⟨integer_null_vector_existence_result, entropy_bound_2, h_applied_3⟩ := intro_hyp_3 p 5 (by norm_num)
  choose h_modular_form coeff_bound_2 h_theta_integral using fun x => modular_form_qexp.modular_form_integer_qexp_coefficients h_param_4 p n s k κ ρ hp hT hκ hρ x
  have h_divisibility_6 : ∀ x (γ : SL(2, ℤ)), (h_modular_form x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (h_modular_form y : ℍ → ℂ)) := by
    intro x γ
    rw [modular_form_sl2_action_expansion h_param_4 n s k κ ρ hp hT hκ hρ h_modular_form coeff_bound_2 x γ]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  set four_element_fin_vector := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set main_result_65 := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hf : ∀ x, μ ^ k * h_modular_form x τ ∈ Set.range ι := by
    intro x
    refine main_implication_framework.bounded_orbit_implies_in_algebraic_closure ι _ (Set.range fun g : SL(2, ZMod p) =>
      weil_tensor_action ρ g (fun y => μ ^ k * h_modular_form y τ) x) (Set.finite_range _) fun σ hσ => ?_
    obtain ⟨t, ht, hζ⟩ := dual_element_existence (p := p) σ
    obtain ⟨γ, -, -, hγ⟩ := galois_action_on_modular_forms_via_sl2z twisted_period_equiv k eta2_over_eta3_cubed hg3 hc3 integer_null_vector_existence_result entropy_bound_2 h_applied_3 h_modular_form h_divisibility_6 h_theta_integral σ t ht hζ four_element_fin_vector main_result_65 τ μ hM
      (hσ _) (hσ _)
    exact ⟨_, (modular_form_sl2_action_scalar_compatibility h_param_4 n s k κ ρ hp hT hκ hρ h_modular_form coeff_bound_2 x γ τ μ).symm.trans (hγ x).symm⟩
  choose f h_choice_fn_2 using hf
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine main_implication_framework.bounded_orbit_implies_in_algebraic_closure ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := dual_element_existence (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, witness_exists_3⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let mem_A_of : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ with hessian_def
  have hL : period_pair_matches_invariants (W.baseChange ℂ) L := by
    constructor
    · rw [padic_integrality.g_two_formula]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      change _ = four_element_fin_vector / 12
      rw [hM.2.1]
    · rw [padic_integrality.g3_of_scaled_eisenstein_construction]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      change _ = main_result_65 / 216
      rw [hM.2.2]
  obtain ⟨φ, phi_comp_i_eq_s, existence_of_differentiable_determinant_function, hx⟩ := h_weierstrass_surjective (W.baseChange ℂ) L hL
  set ψ := induced_add_hom_from_lattice_quotient (p := p) τ μ hμ φ existence_of_differentiable_determinant_function
  have h_psi_injective_2 := induced_hom_injective (p := p) τ μ hμ φ existence_of_differentiable_determinant_function
  obtain ⟨e', coroot_commutes_with_other_e, -⟩ := h_phi_2 F W p hΔ hp3
  set affine_point := WeierstrassCurve.Affine.Point.map (W' := W) mem_A_of
  have point_map_injective : Function.Injective affine_point := WeierstrassCurve.Affine.Point.map_injective mem_A_of
  have hrange : ∀ b, ∃ a, ψ a = affine_point (e' b) := fun b => AddMonoidHom.mem_range.1
    (p_torsion_in_range_of_surjective τ μ hμ φ phi_comp_i_eq_s existence_of_differentiable_determinant_function _ (by
      rw [← map_nsmul, ← map_nsmul]
      have : p • b = 0 := by
        funext i
        simp [nsmul_eq_mul]
      rw [this, map_zero, map_zero]))
  choose M h_linear_map_2 using hrange
  have h_add_closure : ∀ b c, M (b + c) = M b + M c := fun b c =>
    h_psi_injective_2 (by rw [map_add, h_linear_map_2, h_linear_map_2, h_linear_map_2, map_add, map_add])
  have he_applied : Function.Injective M := fun b c h => coroot_commutes_with_other_e.1 (point_map_injective (by rw [← h_linear_map_2, ← h_linear_map_2, h]))
  let add_hom_def : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' M h_add_closure
  have hMb : Function.Bijective add_hom_def := ⟨he_applied, Finite.injective_iff_surjective.1 he_applied⟩
  let linear_equiv_of_map := AddEquiv.ofBijective add_hom_def hMb
  let e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W := e'.comp linear_equiv_of_map.symm.toAddMonoidHom
  have algebra_map_pow_eq_one : ∀ a, affine_point (e a) = ψ a := by
    intro a
    change affine_point (e' (linear_equiv_of_map.symm a)) = ψ a
    rw [← h_linear_map_2]
    congr 1
    exact linear_equiv_of_map.apply_symm_apply a
  have he : full_p_torsion_embedding W p e := by
    refine ⟨coroot_commutes_with_other_e.1.comp linear_equiv_of_map.symm.injective, fun T hT => ?_⟩
    obtain ⟨b, rfl⟩ := coroot_commutes_with_other_e.2 T hT
    exact ⟨linear_equiv_of_map b, by change e' (linear_equiv_of_map.symm (linear_equiv_of_map b)) = e' b; rw [linear_equiv_of_map.symm_apply_apply]⟩
  have psi_zero_eq : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h => ha (h_psi_injective_2 (h.trans (map_zero ψ).symm))
  have z_not_in_lattice : ∀ a : Fin 2 → ZMod p, a ≠ 0 → lattice_point_from_zmod_pair τ μ a ∉ L.lattice := fun a ha h =>
    ha ((lattice_point_eq_zero_iff τ μ hμ a).1 h)
  have hd : ∀ a : Fin 2 → ZMod p, a ≠ 0 → L.derivWeierstrassP (lattice_point_from_zmod_pair τ μ a) ≠ 0 := by
    intro a ha h0
    have h_section_relation := weierstrassP_deriv_zero_implies_half_lattice _ L hL φ existence_of_differentiable_determinant_function hx _ (z_not_in_lattice a ha) h0
    apply ha (h2 a (h_psi_injective_2 _))
    rw [map_add, map_zero]
    change φ (lattice_point_from_zmod_pair τ μ a) + φ (lattice_point_from_zmod_pair τ μ a) = 0
    rw [← map_add, ← two_mul, existence_of_differentiable_determinant_function]
    exact h_section_relation
  have h_last_7 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → (ψ a).xRep 0 =
      L.weierstrassP (lattice_point_from_zmod_pair τ μ a) - (W.baseChange ℂ).b₂ / 12 := fun a ha => hx _ (z_not_in_lattice a ha)
  have h_analytic_eval : ∀ L' : PeriodPair, L'.ω₁ = 2 * π / μ * τ → L'.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) =
        L'.weierstrassP (sum_of_two_lattice_shifts L' p a) - ι (algebraMap F (AlgebraicClosure F) W.b₂) / 12 := by
    intro L' h1 h2 a ha
    have h_reg_cond : L' = L := by
      obtain ⟨period_matrix_col0, between_points_inequality, hi⟩ := L'
      simp only at h1 h2
      subst h1 h2
      rw [hessian_def, padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas, PeriodPair.mk.injEq]
      constructor <;> ring
    have h_remainder_5 : e a ≠ 0 := fun h => ha (he.1 (h.trans (map_zero e).symm))
    have h3 := base_change_point_x_coordinate mem_A_of (e a) h_remainder_5
    have h4 : sum_of_two_lattice_shifts L p a = lattice_point_from_zmod_pair τ μ a := by
      rw [sum_of_two_lattice_shifts, lattice_point_from_zmod_pair, hessian_def, padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas]
      ring
    rw [h_reg_cond, h4]
    change mem_A_of ((e a).xRep 0) = _
    rw [← h3, algebra_map_pow_eq_one, h_last_7 a ha]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    rfl
  refine ⟨e, f, ζ, he, fun x => by rw [h_choice_fn_2, coeff_bound_2], witness_exists_3, fun σ => ?_, h_analytic_eval⟩
  obtain ⟨σ', hσ'⟩ := main_implication_framework.algebraic_closure_aut_extends_to_complex ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, h_coprime_div⟩ := dual_element_existence (p := p) σ'
  obtain ⟨γ, h3, h5, hθ⟩ := galois_action_on_modular_forms_via_sl2z twisted_period_equiv k eta2_over_eta3_cubed hg3 hc3 integer_null_vector_existence_result entropy_bound_2 h_applied_3 h_modular_form h_divisibility_6 h_theta_integral σ' t ht h_coprime_div four_element_fin_vector main_result_65 τ μ
    hM (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ with hG
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => twisted_gl_map t a ᵥ* G.1) fun a b => by rw [exponential_map_multiplicative, Matrix.add_vecMul]
  have coeff_is_algebraic : Function.Injective A := fun a b h =>
    (scale_second_component_equiv_modular_form_sl2z_action t ht).injective (vecMul_injective_x G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, affine_point (galois_action_on_weierstrass_points W σ P) = WeierstrassCurve.Affine.Point.map (W' := W) σA (affine_point P) := by
    intro P
    have hc : mem_A_of.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) = σA.comp mem_A_of := by
      ext y
      exact (hσ' y).symm
    simp only [galois_action_on_weierstrass_points, affine_point, WeierstrassCurve.Affine.Point.map_map, hc]
  have bounded_dep_constant : ∀ a, (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = ψ.comp A a ∨
      (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = -ψ.comp A a := by
    intro a
    by_cases ha : a = 0
    · left
      subst ha
      simp
    have hAa : A a ≠ 0 := fun h => ha (coeff_is_algebraic (h.trans (map_zero A).symm))
    apply same_x_implies_equal_or_negation
    · exact fun h => psi_zero_eq a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
    · exact psi_zero_eq _ hAa
    change (WeierstrassCurve.Affine.Point.map (W' := W) σA (ψ a)).xRep 0 = (ψ (A a)).xRep 0
    rw [base_change_point_x_coordinate σA _ (psi_zero_eq a ha), h_last_7 a ha, h_last_7 _ hAa]
    obtain ⟨r1, -⟩ := weierstrass_p_times_modular_form_identity τ μ hμ eta2_over_eta3_cubed hg3 integer_null_vector_existence_result entropy_bound_2 a (z_not_in_lattice a ha) (hd a ha)
    obtain ⟨r2, shift_two⟩ := weierstrass_p_times_modular_form_identity τ μ hμ eta2_over_eta3_cubed hg3 integer_null_vector_existence_result entropy_bound_2 (A a) (z_not_in_lattice _ hAa) (hd _ hAa)
    have hnA : twisted_gl_map t (-a) ᵥ* G.1 = -A a := by
      rw [scale_second_component_negation, Matrix.neg_vecMul]
      rfl
    have eval_rename_sum_inr_eq_aeval_map : σ' (μ ^ 3 * eta2_over_eta3_cubed (-a) τ) = μ ^ 3 * eta2_over_eta3_cubed (-A a) τ := by rw [h3, hnA]
    have bounded_height_and_index_main_implication : σ' (μ ^ 5 * integer_null_vector_existence_result (-a) τ) = μ ^ 5 * integer_null_vector_existence_result (-A a) τ := by rw [h5, hnA]
    have key : σ' (L.weierstrassP (lattice_point_from_zmod_pair τ μ a)) = L.weierstrassP (lattice_point_from_zmod_pair τ μ (A a)) := by
      have := congrArg σ' r1
      rw [map_mul, eval_rename_sum_inr_eq_aeval_map, map_mul, map_neg, map_pow, map_natCast, bounded_height_and_index_main_implication] at this
      exact mul_right_cancel₀ shift_two (this.trans r2.symm)
    change σ' (L.weierstrassP (lattice_point_from_zmod_pair τ μ a) - (W.baseChange ℂ).b₂ / 12) =
      L.weierstrassP (lattice_point_from_zmod_pair τ μ (A a)) - (W.baseChange ℂ).b₂ / 12
    rw [map_sub, map_div₀, key, map_ofNat]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    exact hfix _
  have sigma_zeta_eq : σ ζ = ζ ^ t.val := ι.injective (by
    rw [← hσ', witness_exists_3, h_coprime_div, map_pow, witness_exists_3, additive_character_power_formula])
  have h_sum_elim_eq : (fun y => ι (f y)) = fun y => μ ^ k * h_modular_form y τ := funext h_choice_fn_2
  rcases additive_map_sign_consistency ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A) (h_psi_injective_2.comp coeff_is_algebraic) h2
      bounded_dep_constant with hpos | hneg
  · refine ⟨t, G, sigma_zeta_eq, fun a => point_map_injective ?_, fun x => ?_⟩
    · rw [hcomm, algebra_map_pow_eq_one, algebra_map_pow_eq_one]
      exact hpos a
    · rw [← hσ', h_choice_fn_2, hθ x, h_sum_elim_eq, modular_form_sl2_action_scalar_compatibility h_param_4 n s k κ ρ hp hT hκ hρ h_modular_form coeff_bound_2 x γ τ μ]
  · have matrix_two_by_two : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-γ) = -G := by
      ext i j
      simp [hG]
    refine ⟨t, -G, sigma_zeta_eq, fun a => point_map_injective ?_, fun x => ?_⟩
    · rw [hcomm, algebra_map_pow_eq_one, algebra_map_pow_eq_one]
      refine (hneg a).trans ?_
      change -ψ (A a) = ψ (twisted_gl_map t a ᵥ* (-G).1)
      rw [← map_neg]
      congr 1
      change -(twisted_gl_map t a ᵥ* G.1) = twisted_gl_map t a ᵥ* (-G).1
      rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]
    · rw [← hσ', h_choice_fn_2, hθ x, ← even_weight_sl2_neg_gamma _ k h_even_k γ, h_sum_elim_eq,
        modular_form_sl2_action_scalar_compatibility h_param_4 n s k κ ρ hp hT hκ hρ h_modular_form coeff_bound_2 x (-γ) τ μ, matrix_two_by_two]

end valuation_height_bounds_4
