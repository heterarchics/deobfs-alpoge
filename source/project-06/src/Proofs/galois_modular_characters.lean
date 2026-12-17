module
public import Proofs.galois_equivariance_modular_forms
public import Proofs.eisstein_series_galois
public import Proofs.modular_form_discriminant
public import Proofs.field_aut_extends_complex
public import Proofs.eisenstein_series_formulas
public import Proofs.congruence_eisenstein_sum

@[expose] public section

namespace valuation_height_bounds_3

open Matrix
open scoped MatrixGroups

namespace galois_action_on_characters_and_modular_forms

open diophantine_approximation_height_bounds UpperHalfPlane CongruenceSubgroup
open valuation_height_bounds_3.modular_form_sl2z_action valuation_height_bounds_3.modular_form_sl2z_action.number_field_counting_bounds
open scoped ModularForm

section Twist

variable {p : ℕ} [Fact p.Prime]

open Classical in
private def twisted_gl_map (t : ZMod p) (a : Fin 2 → ZMod p) : Fin 2 → ZMod p := ![a 0, t * a 1]

open Classical in
private lemma scale_second_component_additive_galois_action_on_characters_and_modular_forms (t : ZMod p) (a b : Fin 2 → ZMod p) :
    twisted_gl_map t (a + b) = twisted_gl_map t a + twisted_gl_map t b := by
  funext i
  fin_cases i <;> simp [twisted_gl_map, mul_add]

open Classical in
private lemma scale_second_component_neg (t : ZMod p) (a : Fin 2 → ZMod p) : twisted_gl_map t (-a) = -twisted_gl_map t a := by
  funext i
  fin_cases i <;> simp [twisted_gl_map]

open Classical in
private def scale_second_component_equiv_galois_action_on_characters_and_modular_forms (t : ZMod p) (ht : t ≠ 0) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun := twisted_gl_map t
  invFun := twisted_gl_map t⁻¹
  left_inv a := by
    funext i
    fin_cases i <;> simp [twisted_gl_map, inv_mul_cancel_left₀ ht]
  right_inv a := by
    funext i
    fin_cases i <;> simp [twisted_gl_map, mul_inv_cancel_left₀ ht]

open Classical in
private lemma zmod_additive_character_is_primitive_root :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp,
    Nat.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp p (by omega)

open Classical in
private lemma dual_element_existence (σ : ℂ ≃+* ℂ) :
    ∃ t : ZMod p, t ≠ 0 ∧ σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t := by
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p :=
    zmod_additive_character_is_primitive_root
  have house_pow_le_pow_house : σ (ZMod.stdAddChar (1 : ZMod p)) ^ p = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one house_pow_le_pow_house
  refine ⟨(i : ZMod p), ?_, ?_⟩
  · intro h0
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := by
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact Nat.eq_zero_of_dvd_of_lt h0 hi
    subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have : σ (ZMod.stdAddChar (1 : ZMod p)) = σ 1 := by rw [← hi', pow_zero, map_one]
    have h1 := σ.injective this
    have := hprim.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have hp1 : p ∣ 1 := this.1 h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hp1)
  · rw [← hi', ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

open Classical in
private lemma std_add_char_eq_pow (t : ZMod p) :
    ZMod.stdAddChar t = ZMod.stdAddChar (1 : ZMod p) ^ t.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

open Classical in
private lemma congruence_pair_local (twisted_period_equiv : galois_equiv_modular_forms) (eta2_over_eta3_cubed : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * eta2_over_eta3_cubed a τ = congruence_eisenstein_sum 3 a τ)
    (hc3 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
      ∀ a m, σ ((qExpansion p (eta2_over_eta3_cubed a)).coeff m) = (qExpansion p (eta2_over_eta3_cubed ![a 0, t * a 1])).coeff m)
    (integer_null_vector_existence_result : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (entropy_bound_2 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * integer_null_vector_existence_result a τ = congruence_eisenstein_sum 5 a τ)
    (h_applied_4 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
      ∀ a m, σ ((qExpansion p (integer_null_vector_existence_result a)).coeff m) = (qExpansion p (integer_null_vector_existence_result ![a 0, t * a 1])).coeff m)
    (σ : ℂ ≃+* ℂ) (t : ZMod p) (ht : t ≠ 0)
    (hζ : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t)
    (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) (hM : is_scaled_eisenstein_pair c₄ c₆ τ μ) (h4 : σ c₄ = c₄) (reduction_coordinate_height_dichotomy : σ c₆ = c₆) :
    ∃ γ : SL(2, ℤ),
      (∀ b, σ (μ ^ 3 * eta2_over_eta3_cubed b τ) =
        μ ^ 3 * eta2_over_eta3_cubed (twisted_gl_map t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      ∀ b, σ (μ ^ 5 * integer_null_vector_existence_result b τ) =
        μ ^ 5 * integer_null_vector_existence_result (twisted_gl_map t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ := by
  let wt : (Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) → ℕ := Sum.elim (fun _ => 3) fun _ => 5
  let G : ∀ i, ModularForm (Gamma p) (wt i) := fun i => match i with
    | .inl a => eta2_over_eta3_cubed a
    | .inr a => integer_null_vector_existence_result a
  let u : Equiv.Perm ((Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p)) :=
    Equiv.sumCongr (scale_second_component_equiv_galois_action_on_characters_and_modular_forms t ht) (scale_second_component_equiv_galois_action_on_characters_and_modular_forms t ht)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨γ, hγ⟩ := twisted_period_equiv p _ wt G σ u hp1 (by rintro (a | a) <;> rfl) (by
    rintro (a | a) γ
    · refine Submodule.subset_span
        ⟨.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1), rfl, ?_⟩
      exact modular_form_sl2_action_on_congruence_eis 3 eta2_over_eta3_cubed hg3 a γ
    · refine Submodule.subset_span
        ⟨.inr (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1), rfl, ?_⟩
      exact modular_form_sl2_action_on_congruence_eis 5 integer_null_vector_existence_result entropy_bound_2 a γ) (by
    rintro (a | a) m
    · exact hc3 σ t hζ a m
    · exact h_applied_4 σ t hζ a m) c₄ c₆ τ τ μ μ hM (by rw [h4, reduction_coordinate_height_dichotomy]; exact hM)
  refine ⟨γ, fun b => ?_, fun b => ?_⟩
  · exact (hγ (.inl b)).trans
      (congrArg (fun f => μ ^ 3 * f τ) (modular_form_sl2_action_on_congruence_eis 3 eta2_over_eta3_cubed hg3 (twisted_gl_map t b) γ))
  · exact (hγ (.inr b)).trans
      (congrArg (fun f => μ ^ 5 * f τ) (modular_form_sl2_action_on_congruence_eis 5 integer_null_vector_existence_result entropy_bound_2 (twisted_gl_map t b) γ))

open Classical in
private lemma weierstrass_p_relation_to_modular_forms (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)
    (eta2_over_eta3_cubed : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * eta2_over_eta3_cubed a τ = congruence_eisenstein_sum 3 a τ)
    (integer_null_vector_existence_result : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (entropy_bound_2 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * integer_null_vector_existence_result a τ = congruence_eisenstein_sum 5 a τ) (a : Fin 2 → ZMod p)
    (hz : lattice_point_from_zmod_pair τ μ a ∉ (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).lattice)
    (hd : (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).derivWeierstrassP (lattice_point_from_zmod_pair τ μ a) ≠ 0) :
    (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).weierstrassP (lattice_point_from_zmod_pair τ μ a) * (μ ^ 3 * eta2_over_eta3_cubed (-a) τ) =
      -(p : ℂ) ^ 2 * (μ ^ 5 * integer_null_vector_existence_result (-a) τ) ∧ μ ^ 3 * eta2_over_eta3_cubed (-a) τ ≠ 0 := by
  set L := padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : ∀ (k : ℕ) (g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k),
      (∀ a τ, (2 * Real.pi * Complex.I) ^ k * g a τ = congruence_eisenstein_sum k a τ) →
      L.sumInvPow (lattice_point_from_zmod_pair τ μ a) k = (μ * p * Complex.I) ^ k * g (-a) τ := by
    intro k g hg
    rw [lattice_point_from_zmod_pair, padic_integrality.sum_inv_pow_shifted_eisenstein]
    change (μ * p / (2 * Real.pi)) ^ k * congruence_eisenstein_sum k (-a) τ = _
    rw [← hg, ← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have hrel := padic_integrality.weierstrass_inv_pow_sum_product_identity L _ hz hd
  have det_diophantine : L.sumInvPow (lattice_point_from_zmod_pair τ μ a) 3 ≠ 0 := by
    intro h0
    apply hd
    rw [padic_integrality.weierstrass_prime_derivative_as_inv_pow_sum, h0, mul_zero]
  have I_cubed_eq_neg_I : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have circle_integrable_exp_log : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, pow_succ, pow_add, Complex.I_sq]
    ring
  rw [hS 3 eta2_over_eta3_cubed hg3, hS 5 integer_null_vector_existence_result entropy_bound_2] at hrel
  rw [hS 3 eta2_over_eta3_cubed hg3] at det_diophantine
  simp only [mul_pow, I_cubed_eq_neg_I, circle_integrable_exp_log] at hrel det_diophantine
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (pow_ne_zero 3 hp))
    linear_combination hrel
  · intro h0
    apply det_diophantine
    linear_combination (-(p : ℂ) ^ 3 * Complex.I) * h0

end Twist

open Classical in
private lemma affine_point_map_x_coordinate_valuation_height_bounds_5 {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    {W : WeierstrassCurve F} (f : K →ₐ[F] K') (P : (W.baseChange K).toAffine.Point) (hP : P ≠ 0) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

open Classical in
private lemma same_x_implies_negation_galois_action_on_characters_and_modular_forms {K : Type*} [Field K] {W : WeierstrassCurve K}
    (P Q : W.toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hxy =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' hxy' =>
      have hx : x = x' := h
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · left
        subst hy
        rfl
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some]
        subst hy
        rfl

open Classical in
private theorem weil_pairing_galois_action_with_torus (twisted_period_equiv : galois_equiv_modular_forms) (intro_hyp_3 : eisstein_series_galois_action)
    (h_weierstrass_surjective : weierstrass_parametrization_surjective) (h_phi_2 : p_torsion_product_number_field_valuation_height_bounds_5_3) (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ)
    (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (hM : is_scaled_eisenstein_pair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ) :
    ∃ (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (ζ : AlgebraicClosure F),
      full_p_torsion_embedding W p e ∧ ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ σ, ∃ (t : ZMod p)
        (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
          ∀ a, galois_action_on_weierstrass_points W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1) := by
  have hμ : μ ≠ 0 := hM.1
  have h2 : ∀ a : Fin 2 → ZMod p, a + a = 0 → a = 0 := by
    have h_pow_le_pow_8 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    intro a ha
    funext i
    have : (2 : ZMod p) * a i = 0 := by rw [two_mul]; exact congrFun ha i
    exact (mul_eq_zero.1 this).resolve_left h_pow_le_pow_8
  obtain ⟨eta2_over_eta3_cubed, hg3, hc3⟩ := intro_hyp_3 p 3 le_rfl
  obtain ⟨integer_null_vector_existence_result, entropy_bound_2, h_applied_4⟩ := intro_hyp_3 p 5 (by norm_num)
  set four_element_fin_vector := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set main_result_89 := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine main_implication_framework.bounded_orbit_implies_in_algebraic_closure ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := dual_element_existence (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, witness_exists_3⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let mem_A_of : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ
  have hL : period_pair_matches_invariants (W.baseChange ℂ) L := by
    constructor
    · rw [padic_integrality.g_two_formula]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      change _ = four_element_fin_vector / 12
      rw [hM.2.1]
    · rw [padic_integrality.g3_of_scaled_eisenstein_construction]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      change _ = main_result_89 / 216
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
  have psi_zero_eq : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h =>
    ha (h_psi_injective_2 (h.trans (map_zero ψ).symm))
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
  have h_last_12 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → (ψ a).xRep 0 =
      L.weierstrassP (lattice_point_from_zmod_pair τ μ a) - (W.baseChange ℂ).b₂ / 12 := fun a ha => hx _ (z_not_in_lattice a ha)
  refine ⟨e, ζ, he, witness_exists_3, fun σ => ?_⟩
  obtain ⟨σ', hσ'⟩ := main_implication_framework.algebraic_closure_aut_extends_to_complex ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, h_coprime_div⟩ := dual_element_existence (p := p) σ'
  obtain ⟨γ, h3, h5⟩ := congruence_pair_local twisted_period_equiv eta2_over_eta3_cubed hg3 hc3 integer_null_vector_existence_result entropy_bound_2 h_applied_4 σ' t ht h_coprime_div four_element_fin_vector main_result_89 τ μ hM
    (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => twisted_gl_map t a ᵥ* G.1) fun a b => by rw [scale_second_component_additive_galois_action_on_characters_and_modular_forms, Matrix.add_vecMul]
  have coeff_is_algebraic : Function.Injective A := fun a b h =>
    (scale_second_component_equiv_galois_action_on_characters_and_modular_forms t ht).injective (vecMul_injective_x G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, affine_point (galois_action_on_weierstrass_points W σ P) =
      WeierstrassCurve.Affine.Point.map (W' := W) σA (affine_point P) := by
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
    apply same_x_implies_negation_galois_action_on_characters_and_modular_forms
    · exact fun h =>
        psi_zero_eq a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
    · exact psi_zero_eq _ hAa
    change (WeierstrassCurve.Affine.Point.map (W' := W) σA (ψ a)).xRep 0 = (ψ (A a)).xRep 0
    rw [affine_point_map_x_coordinate_valuation_height_bounds_5 σA _ (psi_zero_eq a ha), h_last_12 a ha, h_last_12 _ hAa]
    obtain ⟨r1, -⟩ := weierstrass_p_relation_to_modular_forms τ μ hμ eta2_over_eta3_cubed hg3 integer_null_vector_existence_result entropy_bound_2 a (z_not_in_lattice a ha) (hd a ha)
    obtain ⟨r2, shift_two⟩ := weierstrass_p_relation_to_modular_forms τ μ hμ eta2_over_eta3_cubed hg3 integer_null_vector_existence_result entropy_bound_2 (A a) (z_not_in_lattice _ hAa) (hd _ hAa)
    have hnA : twisted_gl_map t (-a) ᵥ* G.1 = -A a := by
      rw [scale_second_component_neg, Matrix.neg_vecMul]
      rfl
    have eval_rename_sum_inr_eq_aeval_map : σ' (μ ^ 3 * eta2_over_eta3_cubed (-a) τ) = μ ^ 3 * eta2_over_eta3_cubed (-A a) τ := by rw [h3, hnA]
    have bounded_height_and_index_main_implication : σ' (μ ^ 5 * integer_null_vector_existence_result (-a) τ) = μ ^ 5 * integer_null_vector_existence_result (-A a) τ := by rw [h5, hnA]
    have key : σ' (L.weierstrassP (lattice_point_from_zmod_pair τ μ a)) =
        L.weierstrassP (lattice_point_from_zmod_pair τ μ (A a)) := by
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
    rw [← hσ', witness_exists_3, h_coprime_div, map_pow, witness_exists_3, std_add_char_eq_pow])
  rcases additive_map_sign_consistency ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A)
      (h_psi_injective_2.comp coeff_is_algebraic) h2 bounded_dep_constant with hpos | hneg
  · refine ⟨t, G, sigma_zeta_eq, fun a => point_map_injective ?_⟩
    rw [hcomm, algebra_map_pow_eq_one, algebra_map_pow_eq_one]
    exact hpos a
  · refine ⟨t, -G, sigma_zeta_eq, fun a => point_map_injective ?_⟩
    rw [hcomm, algebra_map_pow_eq_one, algebra_map_pow_eq_one]
    refine (hneg a).trans ?_
    change -ψ (A a) = ψ (twisted_gl_map t a ᵥ* (-G).1)
    rw [← map_neg]
    congr 1
    change -(twisted_gl_map t a ᵥ* G.1) = twisted_gl_map t a ᵥ* (-G).1
    rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]

end galois_action_on_characters_and_modular_forms

open Classical in
theorem weil_pairing_galois_action_primitive_root (h_weierstrass_surjective : weierstrass_parametrization_surjective) (h_phi_2 : p_torsion_product_number_field_valuation_height_bounds_5_3)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p) :
    ∃ (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (ζ : AlgebraicClosure F),
      full_p_torsion_embedding W p e ∧ IsPrimitiveRoot ζ p ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
        σ ζ = ζ ^ t.val ∧ ∀ a, galois_action_on_weierstrass_points W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1) := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  let := φ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have h0 : ι (algebraMap F _ (1728 * W.Δ)) = 0 := by
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    have h1 : (1728 : F) * W.Δ = 0 := (map_eq_zero _).1 ((map_eq_zero ι).1 h0)
    exact hΔ ((mul_eq_zero.1 h1).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, h_height_bound_8, -⟩ := elliptic_curve_height_bound_valuation_height_bounds_5_3 _ _ hc
  obtain ⟨e, ζ, he, hζ, hσ⟩ := galois_action_on_characters_and_modular_forms.weil_pairing_galois_action_with_torus galois_equivariance_modular_forms eisstein_series_galois_action_holds
    h_weierstrass_surjective h_phi_2 F W p ι τ μ hΔ hp h_height_bound_8
  refine ⟨e, ζ, he, IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective, hσ⟩
  rw [hζ]
  exact galois_action_on_characters_and_modular_forms.zmod_additive_character_is_primitive_root

end valuation_height_bounds_3
