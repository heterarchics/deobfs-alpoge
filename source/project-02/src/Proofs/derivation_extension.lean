import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical
open Polynomial
open scoped TensorProduct

namespace derivation_algebraic_extension

private theorem derivation_vanishes_on_algebraic_algebraic_independence_derivations_2 {K E M : Type} [Field K] [Field E] [Algebra K E]
    [CharZero K] [Algebra.IsAlgebraic K E] [AddCommGroup M] [Module E M]
    (d : Derivation ℤ E M) (h : ∀ c : K, d (algebraMap K E c) = 0) (f : E) : d f = 0 := by
  have hP : ∀ p : K[X], d (aeval f p) = aeval f (derivative p) • d f := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => simp [h]
    | add p q hp hq => simp [hp, hq, add_smul]
    | monomial n c _ =>
      simp only [map_mul, map_pow, aeval_C, aeval_X, Derivation.leibniz, h, smul_zero, add_zero,
        Derivation.leibniz_pow, derivative_mul, derivative_C, zero_mul, derivative_X_pow,
        map_natCast, Nat.add_sub_cancel, zero_add]
      rw [← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  have hint : IsIntegral K f := (Algebra.IsAlgebraic.isAlgebraic f).isIntegral
  have hsep : (minpoly K f).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have h0 := hP (minpoly K f)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval K f))

private theorem transcendental_preserved_under_injective_map {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))) {x : F} (hx : Transcendental k x) :
    Transcendental k' (algebraMap F F' x) := by
  rw [transcendental_iff_injective] at hx ⊢
  let g : k[X] →ₗ[k] F := (aeval x).toLinearMap
  let Φ : k'[X] → F' := fun p => Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F') (LinearMap.lTensor k' g (polyEquivTensor k k' p))
  have hΦ : Function.Injective Φ :=
    hinj.comp ((Module.Flat.lTensor_preserves_injective_linearMap g hx).comp
      (polyEquivTensor k k').injective)
  have heq : ∀ p, Φ p = aeval (algebraMap F F' x) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Φ, map_add] at hp hq ⊢; rw [hp, hq]
    | monomial n c =>
      simp [Φ, g, aeval_monomial]
  intro p q hpq
  exact hΦ (by rw [heq, heq]; exact hpq)

private theorem derivation_extension_to_larger_field (hAlg : unique_derivation_extension_char_zero) (h_theta_transform_2 : derivation_extension_transcendental_reduced_basis_valuation)
    {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hF : alg_closed_char_zero_with_transcendental_ext k F) (hF' : alg_closed_char_zero_with_transcendental_ext k' F') (group_morphism_eq_of_hom_eq : linearly_disjoint_extension k F k' F')
    (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k)
    (hab : ∀ c : k, a (algebraMap k F c) = algebraMap k F (b c))
    (a_le_b : ∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) :
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c) := by
  obtain ⟨x, hx, hfin⟩ := hF.finite_type_integral_finitely_generated
  have : CharZero k := hF.char_zero_k
  have : CharZero k' := hF'.char_zero_k
  set K0 := IntermediateField.adjoin k {x} with hK0
  have : Algebra.IsAlgebraic K0 F := Algebra.IsAlgebraic.of_finite K0 F
  set x' := algebraMap F F' x with hx'
  have h_x_eq_x0 : Transcendental k' x' := transcendental_preserved_under_injective_map group_morphism_eq_of_hom_eq.2 hx
  set h_zero_smul := IntermediateField.adjoin k' {x'} with l_pos
  have hmem : x' ∈ h_zero_smul := IntermediateField.mem_adjoin_simple_self k' x'
  set schwarz_form_and_metric_smoothness : h_zero_smul := ⟨x', hmem⟩ with h_smoothness_7
  have h_log_height_nonneg_4 : Transcendental k' schwarz_form_and_metric_smoothness := fun h => h_x_eq_x0 (h.algHom h_zero_smul.val)
  have htop : IntermediateField.adjoin k' {schwarz_form_and_metric_smoothness} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (y : F') ∈ (IntermediateField.adjoin k' {schwarz_form_and_metric_smoothness}).map h_zero_smul.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    have : z = y := Subtype.ext hzy
    exact this ▸ hz
  have : CharZero h_zero_smul := charZero_of_injective_algebraMap (algebraMap k' h_zero_smul).injective
  have algebra_map_in_image : ∀ c ∈ K0, algebraMap F F' c ∈ h_zero_smul := by
    intro c hc
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.mp hc]
      exact hmem
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' F']
      exact h_zero_smul.algebraMap_mem _
    | add c e _ _ hc he => rw [map_add]; exact add_mem hc he
    | inv c _ hc => rw [map_inv₀]; exact inv_mem hc
    | mul c e _ _ hc he => rw [map_mul]; exact mul_mem hc he
  have halg : ∀ f : F, IsAlgebraic h_zero_smul (algebraMap F F' f) := by
    intro f
    obtain ⟨p, hp0, hpf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K0) f
    let φ : K0 →+* h_zero_smul := ((algebraMap F F').comp (algebraMap K0 F)).codRestrict h_zero_smul
      (fun c => algebra_map_in_image c c.2)
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
    have hcomp : (algebraMap h_zero_smul F').comp φ = (algebraMap F F').comp (algebraMap K0 F) :=
      RingHom.ext fun _ => rfl
    rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, hpf, map_zero]
  have : Algebra.IsAlgebraic h_zero_smul F' := by
    have hle : IntermediateField.adjoin k' (Set.range (algebraMap F F')) ≤
        (algebraicClosure h_zero_smul F').restrictScalars k' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      exact mem_algebraicClosure_iff.mpr (halg f)
    refine ⟨fun z => ?_⟩
    have hz : z ∈ (algebraicClosure h_zero_smul F').restrictScalars k' := hle (group_morphism_eq_of_hom_eq.1 ▸ trivial)
    exact mem_algebraicClosure_iff.mp hz
  obtain ⟨A1, ha1, h_schwarz_form⟩ := h_theta_transform_2 k' h_zero_smul schwarz_form_and_metric_smoothness h_log_height_nonneg_4 htop a' 0
  obtain ⟨h_smooth_obj, schwarz_form_result, h_result_25⟩ := h_theta_transform_2 k' h_zero_smul schwarz_form_and_metric_smoothness h_log_height_nonneg_4 htop 0 1
  obtain ⟨A2, hA2, -⟩ := hAlg h_zero_smul F' A1
  obtain ⟨h_alg_2, h_alg_result, -⟩ := hAlg h_zero_smul F' h_smooth_obj
  set A := A2 + algebraMap F F' (a x) • h_alg_2 with hA
  have h_alg_map_eq : ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k' h_zero_smul F', hA, Derivation.add_apply, Derivation.smul_apply,
      hA2, h_alg_result, ha1, schwarz_form_result, Derivation.zero_apply, map_zero, map_zero, smul_zero, add_zero,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨A, ?_, h_alg_map_eq⟩
  set d : Derivation ℤ F F' := A.compAlgebraMap F - (Algebra.linearMap F F').compDer a with hd
  have h_moller_nonneg : ∀ c : K0, d (algebraMap K0 F c) = 0 := by
    rintro ⟨c, hc⟩
    show d c = 0
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.mp hc]
      have h1 : A x' = algebraMap F F' (a x) := by
        have hx0 : x' = algebraMap h_zero_smul F' schwarz_form_and_metric_smoothness := rfl
        rw [hx0, hA, Derivation.add_apply, Derivation.smul_apply, hA2, h_alg_result, h_schwarz_form, h_result_25, map_zero,
          map_one, zero_add, smul_eq_mul, mul_one]
      have h2 : A (algebraMap F F' x) = algebraMap F F' (a x) := h1
      simp [hd, Derivation.compAlgebraMap, h2]
    | algebraMap r =>
      have h1 : A (algebraMap F F' (algebraMap k F r)) = algebraMap F F' (a (algebraMap k F r)) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' F', h_alg_map_eq, a_le_b,
          hab, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      simp [hd, Derivation.compAlgebraMap, h1]
    | add c e _ _ hc he => rw [map_add, hc, he, add_zero]
    | inv c _ hc => rw [Derivation.leibniz_inv, hc, smul_zero]
    | mul c e _ _ hc he => rw [Derivation.leibniz, hc, he, smul_zero, smul_zero, add_zero]
  intro f
  have := derivation_vanishes_on_algebraic_algebraic_independence_derivations_2 d h_moller_nonneg f
  simpa [hd, Derivation.compAlgebraMap, sub_eq_zero] using this

end derivation_algebraic_extension

theorem opaque_theorem_13 : prop_implication_b_unique_derivation_extension_chain := by
  intro hAlg h_theta_transform_2 k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' group_morphism_eq_of_hom_eq
  have h2 := fun a a' b hab a_le_b =>
    derivation_algebraic_extension.derivation_extension_to_larger_field hAlg h_theta_transform_2 hF hF' group_morphism_eq_of_hom_eq a a' b hab a_le_b
  refine ⟨fun D => ?_, h2⟩
  obtain ⟨A, hAF, integral_sq_bound⟩ := h2 (D.restrictScalars ℤ) 0 0 (by simp) (by simp)
  have h_poly_coeff_nonneg : ∀ c : k', A (algebraMap k' F' c) = 0 := fun c => by simp [integral_sq_bound c]
  refine ⟨Derivation.mk' ⟨⟨A, A.map_add⟩, fun c z => ?_⟩ (fun u v => A.leibniz u v), ?_⟩
  · simp [Algebra.smul_def, Derivation.leibniz, h_poly_coeff_nonneg]
  · intro f
    exact hAF f

end bounded_height_framework.reduced_basis_valuation
