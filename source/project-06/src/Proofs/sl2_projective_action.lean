module
public import Proofs.teichmuller_matrix_separation
public import Proofs.power_series_subring
public import Proofs.weierstrass_p_lattice_points
public import Proofs.sl2z_modular_transformation
public import Proofs.eisenstein_series_identities
public import Proofs.modular_forms_sl2z

@[expose] public section

namespace valuation_height_bounds_3.iterate_bound_arithmetic

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private abbrev projective_line_pair_type (p : ℕ) : Type :=
  {x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) // x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2}

private instance (p : ℕ) [Fact (1 < p)] : Fintype (projective_line_pair_type p) := Subtype.fintype _

private instance (p : ℕ) : DecidableEq (projective_line_pair_type p) := Subtype.instDecidableEq

private lemma sl2_int_mul_map_zmod_mul (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma sl2_int_one_map_zmod_eq_one (p : ℕ) : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma sl2_int_mulVec_injective (p : ℕ) (g : SL(2, ℤ)) :
    Function.Injective ((g.1.map ((↑) : ℤ → ZMod p)).mulVec) := by
  intro u w h
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← sl2_int_mul_map_zmod_mul, inv_mul_cancel, sl2_int_one_map_zmod_eq_one,
    Matrix.one_mulVec, Matrix.one_mulVec] at h'

private def sl2_int_smul_projective_pair (p : ℕ) (g : SL(2, ℤ)) (x : projective_line_pair_type p) : projective_line_pair_type p :=
  ⟨((g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.2), by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
    have hi := sl2_int_mulVec_injective p g
    refine ⟨fun h => h₁ (hi (h.trans (Matrix.mulVec_zero _).symm)),
      fun h => h₂ (hi (h.trans (Matrix.mulVec_zero _).symm)), fun h => h₃ (hi h),
      fun h => h₄ (hi (by rw [Matrix.mulVec_neg]; exact h))⟩⟩

private instance sl2_int_mul_action_projective_pair (p : ℕ) : MulAction SL(2, ℤ) (projective_line_pair_type p) where
  smul := sl2_int_smul_projective_pair p
  one_smul x := by
    change sl2_int_smul_projective_pair p 1 x = x
    apply Subtype.ext
    simp only [sl2_int_smul_projective_pair, sl2_int_one_map_zmod_eq_one, Matrix.one_mulVec]
  mul_smul g h x := by
    change sl2_int_smul_projective_pair p (g * h) x = sl2_int_smul_projective_pair p g (sl2_int_smul_projective_pair p h x)
    apply Subtype.ext
    simp only [sl2_int_smul_projective_pair, sl2_int_mul_map_zmod_mul, Matrix.mulVec_mulVec]

private lemma smul_projective_pair_val_eq (p : ℕ) (g : SL(2, ℤ)) (x : projective_line_pair_type p) :
    (g • x).1 = ((g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.1,
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.2) := rfl

private lemma cross_ratio_invariant_sl2_action (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    eta_quotient_ratio p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b)
      (g • τ) = eta_quotient_ratio p a b τ := by
  have hΔ := (eisenstein_series_transformation g τ).2.2
  have hF : sigma_denominator g τ ≠ 0 := by
    intro h
    have := discriminant_nonzero_valuation_height_bounds_5_3 (g • τ)
    rw [hΔ, h] at this
    simp at this
  have hD := discriminant_nonzero_valuation_height_bounds_5_3 τ
  simp only [eta_quotient_ratio, theta_weight_transformation, hΔ]
  field_simp

private lemma j_invariant_power_nonzero (p : ℕ) [Fact (1 < p)] (x : projective_line_pair_type p) (τ : ℍ) :
    (p : ℂ) ^ 24 * eta_quotient_ratio p x.1.1 x.1.2 τ ≠ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prime_gt_one_props_instance p).ne_zero
  refine mul_ne_zero (pow_ne_zero _ hp) (div_ne_zero (pow_ne_zero _ ?_)
    (pow_ne_zero _ (discriminant_nonzero_valuation_height_bounds_5_3 τ)))
  exact sub_ne_zero.2 (invariant_separates_vectors p _ _ h₁ h₂ h₃ h₄ τ)

private lemma nonvanishing_poly_eval_eq_const (P : Polynomial ℂ) (h : ∀ z, P.eval z ≠ 0) (z : ℂ) :
    P.eval z = P.coeff 0 := by
  have hd : P.degree ≤ 0 := by
    by_contra hd
    obtain ⟨w, hw⟩ := Complex.exists_root (lt_of_not_ge hd)
    exact h w hw
  rw [Polynomial.eq_C_of_degree_le_zero hd]
  simp

private lemma product_over_perms_constant {ι : Type} [Fintype ι] (A : Subring ℂ)
    (f : ι → ℍ → ℂ) (E : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (f (e a) τ)) = MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modular_j_invariant_ratio τ)) H)
    (left_kernel_of_one_minus_eps : ∀ z : ℂ, ∃ τ : ℍ, modular_j_invariant_ratio τ = z) (kernel_nonzero : ∀ y τ, f y τ ≠ 0) (y : ι) :
    ∃ c : ℂ, ∀ τ, ∏ e ∈ E, f (e y) τ = c := by
  classical
  let v : Option ι → ℂ := fun i => if i = some y then 1 else 0
  let P : Polynomial ℂ := MvPolynomial.eval₂ (Polynomial.mapRingHom A.subtype)
    (fun i => Polynomial.C (v i)) H
  have hP : ∀ τ, ∏ e ∈ E, -f (e y) τ = P.eval (modular_j_invariant_ratio τ) := by
    intro τ
    have h := congrArg (MvPolynomial.eval v) (hH τ)
    rw [map_prod, MvPolynomial.eval_map] at h
    have hL : ∀ e : Equiv.Perm ι, MvPolynomial.eval v (MvPolynomial.X none -
        ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) = -f (e y) τ := by
      intro e
      simp [v, Finset.sum_ite_eq']
    rw [Finset.prod_congr rfl (fun e _ => hL e)] at h
    rw [h, Polynomial.eval, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext q <;> simp
    · ext i
      simp
  have h_ideal_neq : ∀ z, P.eval z ≠ 0 := by
    intro z
    obtain ⟨τ, rfl⟩ := left_kernel_of_one_minus_eps z
    rw [← hP τ, Finset.prod_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.2 fun e _ => kernel_nonzero (e y) τ)
  refine ⟨(-1) ^ E.card * P.coeff 0, fun τ => ?_⟩
  rw [← nonvanishing_poly_eval_eq_const P h_ideal_neq (modular_j_invariant_ratio τ), ← hP τ, Finset.prod_neg, ← mul_assoc, ← mul_pow]
  simp

private lemma product_power_of_perm_invariants {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (E : Finset (Equiv.Perm ι))
    (c : ι → ℂ) (hc : ∀ y τ, ∏ e ∈ E, f (e y) τ = c y) (τ : ℍ) :
    (∏ y, f y τ) ^ E.card = ∏ y, c y := by
  rw [← Finset.prod_const, ← Finset.prod_congr rfl (fun e _ => Equiv.prod_comp e (f · τ)),
    Finset.prod_comm]
  exact Finset.prod_congr rfl fun y _ => hc y τ

private lemma identity_perm_in_sl2z_image {ι : Type} [MulAction SL(2, ℤ) ι] {F : Fintype (Equiv.Perm ι)}
    {D : DecidablePred fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a} :
    (1 : Equiv.Perm ι) ∈
      @Finset.filter _ (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a) D
        (@Finset.univ _ F) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩

theorem product_power_constancy_valuation_height_bounds_5 (hS : sl2_action_polynomial_identity) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (p : ℕ) [Fact (1 < p)]
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k : ℕ) (c : ℂ),
      (a, b) ∈ s ∧ 0 < k ∧ (∀ x ∈ s, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2) ∧
      ∀ τ, (∏ x ∈ s, (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 τ) ^ k = c := by
  have hp : 0 < p := (prime_gt_one_props_instance p).pos
  let f : projective_line_pair_type p → ℍ → ℂ := fun x τ => (p : ℂ) ^ 24 * eta_quotient_ratio p x.1.1 x.1.2 τ
  have exp_nilpotent_intertiner : ∀ x : projective_line_pair_type p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ teichmuller_ring p) ∧
      qparam_expansion_property p (2 * p) (f x) β := by
    intro x
    obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
    obtain ⟨β, -, -, -, hβ, h_admissible_representability, -⟩ := pdescent_coefficient_existence p x.1.1 x.1.2 h₁ h₂ h₃ h₄
    exact ⟨fun n => PowerSeries.coeff n β, hβ, h_admissible_representability.mdiff_from hp, h_admissible_representability⟩
  have analyticity_hyp : ∀ (g : SL(2, ℤ)) x τ, f (g • x) (g • τ) = f x τ := fun g x τ => by
    simp only [f, smul_projective_pair_val_eq, cross_ratio_invariant_sl2_action]
  obtain ⟨H, hH⟩ := hS (teichmuller_ring p) (projective_line_pair_type p) p (2 * p) f hp exp_nilpotent_intertiner analyticity_hyp
  choose c hc using product_over_perms_constant _ f _ H hH left_kernel_of_one_minus_eps.1 (fun y τ => j_invariant_power_nonzero p y τ)
  obtain ⟨k, orthogonality_condition, hk⟩ : ∃ k, (∀ τ, (∏ y, f y τ) ^ k = ∏ y, c y) ∧ 0 < k :=
    ⟨_, product_power_of_perm_invariants f _ c hc, Finset.card_pos.2 ⟨1, identity_perm_in_sl2z_image (ι := projective_line_pair_type p)⟩⟩
  refine ⟨(Finset.univ : Finset (projective_line_pair_type p)).map (Function.Embedding.subtype _), k, ∏ y, c y,
    Finset.mem_map.2 ⟨⟨(a, b), ha, hb, hab, hab'⟩, Finset.mem_univ _, rfl⟩, hk, ?_, fun τ => ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact y.2
  · rw [Finset.prod_map]
    exact orthogonality_condition τ

end valuation_height_bounds_3.iterate_bound_arithmetic
