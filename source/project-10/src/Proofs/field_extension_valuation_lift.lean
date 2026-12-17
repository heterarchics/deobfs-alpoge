module
public import Proofs.field_extension_transfer
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial

private theorem iterate_growth_lower_bound_field_extension_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n b : ℕ) : b ≤ G^[n] b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 c))
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact (hle b).trans (by rw [Function.iterate_succ_apply]; exact ih _)

private theorem mul_le_double_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : g * G g ≤ G^[2] g := by
  have hg : g ≤ G g := iterate_growth_lower_bound_field_extension_transfer hG 1 g
  calc g * G g ≤ (G g + 2) ^ 2 := by nlinarith
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[2] g := hG.2 (G g)

private theorem g_tightness_prod {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {ι κ : Type} (s : Finset κ)
    (b : κ → MvPolynomial ι ℤ) (hs : s.card ≤ g) (hb : ∀ f ∈ s, main_estimates_and_descent (G g) (b f)) :
    main_estimates_and_descent (G^[2] g) (∏ f ∈ s, b f) := by
  have hcard : s.card * G g ≤ G^[2] g :=
    (Nat.mul_le_mul_right _ hs).trans (mul_le_double_iterate hG g)
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, ?_⟩
  · calc ∑ f ∈ s, (b f).totalDegree ≤ ∑ _f ∈ s, G g := Finset.sum_le_sum fun f hf => (hb f hf).1
      _ = s.card * G g := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ G^[2] g := hcard
  · calc ∑ a ∈ (∏ f ∈ s, b f).support, ((∏ f ∈ s, b f).coeff a).natAbs
        = bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (∏ f ∈ s, b f) := rfl
      _ ≤ ∏ f ∈ s, bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (b f) := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.nat_abs_sum_finset_prod_le_algebraic_height_bounds_5 _ _
      _ ≤ ∏ _f ∈ s, 2 ^ G g := Finset.prod_le_prod fun f hf => (hb f hf).2
      _ = 2 ^ (s.card * G g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]
      _ ≤ 2 ^ G^[2] g := Nat.pow_le_pow_right two_pos hcard

private theorem bounded_point_existence {K F ι : Type} [Field K] [Field F] (w : ι → K) (w' : ι → F)
    (hrel : structure_equivalence_under_substitution w w') (S : Finset K) (a b : K → MvPolynomial ι ℤ)
    (hb : ∀ x ∈ S, aeval w' (b x) ≠ 0) (hab : ∀ x ∈ S, aeval w (b x) * x = aeval w (a x)) :
    ∃ z : valuation_data_diophantine_approximation_framework_2 K F, (∀ x ∈ S, x ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l := by
  let M₀ : Submonoid (MvPolynomial ι ℤ) :=
    { carrier := {p | aeval w' p ≠ 0}
      mul_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, map_mul] at hp hq ⊢
        exact mul_ne_zero hp hq
      one_mem' := by simp }
  have h_continuous_bound : ∀ s : M₀, aeval w' (s : MvPolynomial ι ℤ) ≠ 0 := fun s => s.2
  let ψ : Localization M₀ →+* K := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w).toRingHom) fun s => Ne.isUnit fun h => h_continuous_bound s (hrel _ h)
  let ψ' : Localization M₀ →+* F := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w').toRingHom) fun s => Ne.isUnit (h_continuous_bound s)
  have hψ : ∀ p, ψ (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w p :=
    fun p => IsLocalization.lift_eq _ _
  have hψ' : ∀ p, ψ' (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w' p :=
    fun p => IsLocalization.lift_eq _ _
  have existence_of_differentiable_determinant_function : ∀ x ∈ RingHom.ker ψ, ψ' x = 0 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨p, s⟩, e⟩ := IsLocalization.surj M₀ x
    dsimp only at e
    have e₁ := congrArg ψ e
    have e₂ := congrArg ψ' e
    rw [map_mul, hψ, hψ, hx, zero_mul] at e₁
    rw [map_mul, hψ', hψ', hrel p e₁.symm] at e₂
    exact (mul_eq_zero.mp e₂).resolve_right (h_continuous_bound s)
  let φ : ψ.range →+* F :=
    (Ideal.Quotient.lift (RingHom.ker ψ) ψ' existence_of_differentiable_determinant_function).comp
      (RingHom.quotientKerEquivRange ψ).symm.toRingHom
  have complex_sign_to_zmod2 : ∀ x, (valuation_data_diophantine_approximation_framework_2.mk ψ.range φ).val (ψ x) = ψ' x := by
    intro x
    unfold valuation_data_diophantine_approximation_framework_2.val
    split_ifs with hm
    · have e : (RingHom.quotientKerEquivRange ψ).symm ⟨ψ x, hm⟩ =
          Ideal.Quotient.mk (RingHom.ker ψ) x := by
        rw [RingEquiv.symm_apply_eq]
        exact Subtype.ext rfl
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
        Ideal.Quotient.lift_mk]
    · exact absurd (RingHom.mem_range_self ψ x) hm
  refine ⟨valuation_data_diophantine_approximation_framework_2.mk ψ.range φ, fun x hx => ?_, fun l => ⟨?_, ?_⟩⟩
  · change x ∈ ψ.range
    have e := congrArg ψ (IsLocalization.mk'_spec (Localization M₀) (a x) (⟨b x, hb x hx⟩ : M₀))
    rw [map_mul, hψ, hψ, mul_comm] at e
    have hbw : aeval w (b x) ≠ 0 := fun h => hb x hx (hrel _ h)
    exact RingHom.mem_range.mpr ⟨_, mul_left_cancel₀ hbw (e.trans (hab x hx).symm)⟩
  · change w l ∈ ψ.range
    exact RingHom.mem_range.mpr ⟨algebraMap _ _ (X l), by rw [hψ, aeval_X]⟩
  · have e := complex_sign_to_zmod2 (algebraMap (MvPolynomial ι ℤ) (Localization M₀) (X l))
    rwa [hψ, hψ', aeval_X, aeval_X] at e

theorem field_prop_lift_preservation : valuation_growth_extension := by
  intro G G' hGG' hL E g ι _ w 𝒢 hw hgen h𝒢
  have hq : ∀ f ∈ 𝒢, bounded_rational_expression (G g) w f := fun f hf =>
    hL.2.2.2.2.1 E g ι w f hw (h𝒢.2 f hf) (by rw [hgen]; exact IntermediateField.mem_top)
  choose! a b _ hb hbw hab using hq
  have hle : G^[2] g ≤ G' g := by
    calc G^[2] g ≤ G^[97] (G^[2] g) := iterate_growth_lower_bound_field_extension_transfer hGG'.1 _ _
      _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
      _ ≤ G' g := hGG'.2 g
  have h₂ := g_tightness_prod hGG'.1 𝒢 b h𝒢.1 hb
  refine ⟨∏ f ∈ 𝒢, b f, ⟨h₂.1.trans hle, h₂.2.trans (Nat.pow_le_pow_right two_pos hle)⟩, ?_,
    fun F _ w' hrel hh => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr hbw
  · rw [map_prod, Finset.prod_ne_zero_iff] at hh
    exact bounded_point_existence w w' hrel 𝒢 a b hh hab

end bounded_height_framework.V.algebraic_independence_bounding.Field
