module
public import Proofs.galois_surjectivity_bound
public import Proofs.cyclotomic_galois_extension

@[expose] public section

namespace valuation_height_bounds_4

open NumberField Matrix
open scoped MatrixGroups Classical

namespace galois_action_modular_decomposition

section Torsion

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]

theorem galois_action_composition_galois_action_modular_decomposition (σ σ' : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    galois_action_on_weierstrass_points W (σ.trans σ') P = galois_action_on_weierstrass_points W σ' (galois_action_on_weierstrass_points W σ P) := by
  simp only [galois_action_on_weierstrass_points]
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

theorem equiv_between_generators {e₁ : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W} (h₁ : full_p_torsion_embedding W p e₁)
    (e₂ : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) :
    ∃ C : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ a, e₂ a = e₁ (C *ᵥ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = e₂ a := by
    intro a
    apply h₁.2
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, this, map_zero]
  choose f hf using hmem
  let φ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := f
      map_zero' := h₁.1 (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => h₁.1 (by rw [hf, map_add, map_add, hf, hf]) }
  refine ⟨LinearMap.toMatrix' (φ.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hf a).symm

theorem scaled_vector_matrix_identity (t : ZMod p) (a : Fin 2 → ZMod p) (G : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ![a 0, t * a 1] ᵥ* G = (Gᵀ * diagonal ![1, t]) *ᵥ a := by
  rw [← mulVec_mulVec, mulVec_transpose]
  congr 1
  ext i
  fin_cases i <;> simp [mulVec_diagonal]

theorem existence_of_decomposition_for_large_prime (q : ℕ) (hq : q.Prime) (h_pow_le_pow_7 : 20 ≤ q) : ∃ n s k, is_admissible_triple_valuation_height_bounds_5 q n s k := by
  have h2 : q % 2 = 1 := by
    by_contra h
    have := hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : q % 3 ≠ 0 := by
    intro h
    have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold is_admissible_triple_valuation_height_bounds_5
  have z_sub_x_ne_zero : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h_g3_fixed | h_g3_fixed <;> rcases z_sub_x_ne_zero with z_sub_x_ne_zero | z_sub_x_ne_zero | z_sub_x_ne_zero | z_sub_x_ne_zero
  · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

end Torsion

end galois_action_modular_decomposition

open galois_action_modular_decomposition cyclotomic_irreducibility in
theorem main_implication_chain_conclusion_valuation_height_bounds_5 : galois_action_modular_decomposition := by
  intro l_prime_exists h_param_4 log_bounded hMod F _ _ W p hΔ hp hp_lower_bound hd h_growth_conditions
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, s, k, entropy_bound_fn⟩ := existence_of_decomposition_for_large_prime p hp hp_lower_bound
  obtain ⟨κ, hκ⟩ := h_param_4 n entropy_bound_fn.1
  obtain ⟨ρ, hρ⟩ := log_bounded p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, infimum_related_value, -⟩ := hMod _ _ hc
  obtain ⟨eg, f₀, ζ, hbg, -, hζ, hact⟩ := l_prime_exists F W p n s k κ ρ ι τ μ hΔ (by omega) entropy_bound_fn hκ hρ infimum_related_value
  have hprim : IsPrimitiveRoot ζ p := by
    refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
    rw [hζ, ← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨e, he, group_action_jet_smoothness⟩ := h_growth_conditions
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨C, hC⟩ := equiv_between_generators hbg e
  obtain ⟨D, hD⟩ := equiv_between_generators he eg
  have hCD : C * D = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    apply hbg.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec, ← hC, ← hD]
  have det_product_one : C.det * D.det = 1 := by rw [← det_mul, hCD, det_one]
  set u : ZMod p := (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det with hu
  have hunit : IsUnit u := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have hcop : u.val.Coprime p := by
    have := ZMod.val_coe_unit_coprime hunit.unit
    rwa [IsUnit.unit_spec] at this
  obtain ⟨σ₀, h_convolution⟩ := cyclotomic_galois_extension p hp hd hprim hcop
  obtain ⟨t, g₀, h_coprime_div, hg₀, -⟩ := hact σ₀
  have ht : t = u := by
    rw [h_convolution] at h_coprime_div
    exact ZMod.val_injective p (hprim.pow_inj (ZMod.val_lt u) (ZMod.val_lt t) h_coprime_div).symm
  set N := D * (((g₀.1)ᵀ * diagonal ![1, t]) * C) with card_def_2
  have hN : ∀ v, galois_action_on_weierstrass_points W σ₀ (e v) = e (N *ᵥ v) := by
    intro v
    rw [hC, hg₀, scaled_vector_matrix_identity, hD, card_def_2]
    simp only [mulVec_mulVec]
  have eval_det_eq_matrix_det : N.det = u := by
    rw [card_def_2, det_mul, det_mul, det_mul, det_transpose, g₀.2, det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [ht]
    linear_combination u * det_product_one
  have h_is_unit_4 : IsUnit N.det := eval_det_eq_matrix_det ▸ hunit
  let h : SL(2, ZMod p) := ⟨N⁻¹ * g, by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', eval_det_eq_matrix_det, ← hu]
    exact inv_mul_cancel₀ hunit.ne_zero⟩
  obtain ⟨σ₁, h_growth_2⟩ := group_action_jet_smoothness h
  refine ⟨σ₁.trans σ₀, fun v => ?_⟩
  rw [galois_action_composition_galois_action_modular_decomposition, h_growth_2, hN, mulVec_mulVec]
  congr 2
  exact mul_nonsing_inv_cancel_left _ _ h_is_unit_4

end valuation_height_bounds_4
