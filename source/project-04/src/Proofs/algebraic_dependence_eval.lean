import Proofs.scheme_ideal_approximation

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation

namespace alg_dep_eval_ring_hom

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def algebraic_dependence_via_eval (ξ : Fin n → K) (t s : K) : Prop :=
  ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k),
    h ≠ 0 ∧ s * aeval ξ h = eval_poly_at_point_lift_preservation_main_theorems ξ t S

theorem eval_poly_additive (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (S + T) = eval_poly_at_point_lift_preservation_main_theorems ξ t S + eval_poly_at_point_lift_preservation_main_theorems ξ t T := by
  simp [eval_poly_at_point_lift_preservation_main_theorems]

theorem eval_poly_mul_discriminant_height_main (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (S * T) = eval_poly_at_point_lift_preservation_main_theorems ξ t S * eval_poly_at_point_lift_preservation_main_theorems ξ t T := by
  simp [eval_poly_at_point_lift_preservation_main_theorems]

theorem eval_subtractive (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (S - T) = eval_poly_at_point_lift_preservation_main_theorems ξ t S - eval_poly_at_point_lift_preservation_main_theorems ξ t T := by
  simp [eval_poly_at_point_lift_preservation_main_theorems]

theorem eval_poly_over_mv_poly_on_C (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.C h) = aeval ξ h := by
  simp [eval_poly_at_point_lift_preservation_main_theorems]

theorem eval_variable_polynomial (ξ : Fin n → K) (t : K) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.X : Polynomial (MvPolynomial (Fin n) k)) = t := by
  simp [eval_poly_at_point_lift_preservation_main_theorems]

theorem algebraic_dependence_via_eval.add {ξ : Fin n → K} {t s₁ s₂ : K} (h₁ : algebraic_dependence_via_eval (k := k) ξ t s₁)
    (h₂ : algebraic_dependence_via_eval (k := k) ξ t s₂) : algebraic_dependence_via_eval (k := k) ξ t (s₁ + s₂) := by
  obtain ⟨S₁, g₁, hg₁, e₁⟩ := h₁
  obtain ⟨S₂, g₂, hg₂, e₂⟩ := h₂
  refine ⟨S₁ * Polynomial.C g₂ + S₂ * Polynomial.C g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [eval_poly_additive, eval_poly_mul_discriminant_height_main, eval_poly_mul_discriminant_height_main, eval_poly_over_mv_poly_on_C, eval_poly_over_mv_poly_on_C, ← e₁, ← e₂, map_mul]
  ring

theorem algebraic_dependence_via_eval.mul {ξ : Fin n → K} {t s₁ s₂ : K} (h₁ : algebraic_dependence_via_eval (k := k) ξ t s₁)
    (h₂ : algebraic_dependence_via_eval (k := k) ξ t s₂) : algebraic_dependence_via_eval (k := k) ξ t (s₁ * s₂) := by
  obtain ⟨S₁, g₁, hg₁, e₁⟩ := h₁
  obtain ⟨S₂, g₂, hg₂, e₂⟩ := h₂
  refine ⟨S₁ * S₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  rw [eval_poly_mul_discriminant_height_main, ← e₁, ← e₂, map_mul]
  ring

theorem alg_dep_reflexive (ξ : Fin n → K) (t : K) : algebraic_dependence_via_eval (k := k) ξ t t :=
  ⟨Polynomial.X, 1, one_ne_zero, by rw [map_one, mul_one, eval_variable_polynomial]⟩

theorem adjoin_element_satisfies {ξ : Fin n → K} (hξ : AlgebraicIndependent k ξ) (t : K) {s : K}
    (hs : s ∈ IntermediateField.adjoin k (Set.range ξ)) : algebraic_dependence_via_eval (k := k) ξ t s := by
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩ := hs
  by_cases hq : q = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    simp [hq, eval_poly_at_point_lift_preservation_main_theorems]
  · have hq' : aeval ξ q ≠ 0 := by
      intro h0
      apply hq
      apply algebraicIndependent_iff_injective_aeval.1 hξ
      simpa using h0
    refine ⟨Polynomial.C p, q, hq, ?_⟩
    rw [eval_poly_over_mv_poly_on_C]
    change aeval ξ p / aeval ξ q * aeval ξ q = aeval ξ p
    field_simp

theorem ideal_sheaf_local_principal [CharZero k] {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ)
    (Y : bounded_height_framework.V.extended_scheme_height_properties.presentation_data_descent_data_frobenius_lifting k K) :
    ∃ α : K, IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {α} = ⊤ := by
  set F := IntermediateField.adjoin k (Set.range ξ)
  have : Algebra.IsAlgebraic F K := hξ.isAlgebraic_field
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have htop : IntermediateField.adjoin F (Set.range Y.x) = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, eq_top_iff,
      ← Y.adjoin_eq_top_3]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right
  have hfin : FiniteDimensional F (IntermediateField.adjoin F (Set.range Y.x)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F K :=
    ((IntermediateField.equivOfEq htop).trans
      IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  exact Field.exists_primitive_element F K

theorem adjoin_top_implies {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ) {t : K}
    (ht : IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {t} = ⊤) (s : K) :
    algebraic_dependence_via_eval (k := k) ξ t s := by
  set F := IntermediateField.adjoin k (Set.range ξ)
  have : Algebra.IsAlgebraic F K := hξ.isAlgebraic_field
  have hs : s ∈ (IntermediateField.adjoin F {t}).toSubalgebra := by rw [ht]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic t)] at hs
  induction hs using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact alg_dep_reflexive ξ t
  | algebraMap r => exact adjoin_element_satisfies hξ.1 t r.2
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem transcendence_basis_monic_polynomial_divisibility [CharZero k] {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ)
    (Y : bounded_height_framework.V.extended_scheme_height_properties.presentation_data_descent_data_frobenius_lifting k K) :
    ∃ (t : K) (P : Polynomial (MvPolynomial (Fin n) k)), P.Monic ∧ 0 < P.natDegree ∧
      (∀ S, eval_poly_at_point_lift_preservation_main_theorems ξ t S = 0 ↔ P ∣ S) ∧ ∀ s, algebraic_dependence_via_eval (k := k) ξ t s := by
  obtain ⟨α, hα⟩ := ideal_sheaf_local_principal hξ Y
  let : Algebra (MvPolynomial (Fin n) k) K := (aeval ξ).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) :=
    algebraicIndependent_iff_injective_aeval.1 hξ.1
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) k) K :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hξ.1.aevalEquiv (RingEquiv.refl K)
      (RingHom.ext fun _ => rfl)).1 (hξ.isAlgebraic (R := k))
  obtain ⟨y, hy, hint⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin n) k) α).exists_integral_multiple
  have ht : y • α = aeval ξ y * α := Algebra.smul_def y α
  have primitive_recursive_primitive_recursive_approximation_3 : aeval ξ y ∈ IntermediateField.adjoin k (Set.range ξ) := by
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨y, rfl⟩
  have hy' : aeval ξ y ≠ 0 := fun h0 => hy (hinj (by rw [map_zero]; exact h0))
  have hgen :
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {y • α} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have hαt : (aeval ξ y)⁻¹ * (y • α) = α := by rw [ht]; field_simp
    have hmem : (aeval ξ y)⁻¹ * (y • α) ∈
        IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ξ)) {y • α} :=
      mul_mem (inv_mem (IntermediateField.algebraMap_mem _
        (⟨aeval ξ y, primitive_recursive_primitive_recursive_approximation_3⟩ : IntermediateField.adjoin k (Set.range ξ))))
        (IntermediateField.mem_adjoin_simple_self _ _)
    rwa [hαt] at hmem
  have : Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  refine ⟨y • α, minpoly _ (y • α), minpoly.monic hint, minpoly.natDegree_pos hint,
    fun S => ⟨fun h => minpoly.isIntegrallyClosed_dvd hint h, ?_⟩,
    adjoin_top_implies hξ hgen⟩
  rintro ⟨Q, rfl⟩
  change Polynomial.aeval (y • α) (minpoly _ (y • α) * Q) = 0
  rw [map_mul, minpoly.aeval, zero_mul]

end alg_dep_eval_ring_hom

open alg_dep_eval_ring_hom in
theorem order_prop_16_holds : orderability_in_high_dim := by
  intro k K ι _ _ _ _ _ n ξ u hY hξ
  classical
  obtain ⟨Y⟩ := hY
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, P, p_eq_maximal_ideal, hPdeg, hdvd, fraction_surj⟩ := transcendence_basis_monic_polynomial_divisibility hξ Y
  have := Fintype.ofFinite ι
  have hP' : eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have hd := (hdvd _).1 h0
    have kernel_nonzero : Polynomial.derivative P ≠ 0 := fun h => by
      have := Polynomial.derivative_eq_zero.1 h
      omega
    have h1 := Polynomial.natDegree_le_of_dvd hd kernel_nonzero
    have h2 := Polynomial.natDegree_derivative_lt (p := P) (by omega)
    omega
  obtain ⟨S₀, h₀, hh₀, e₀⟩ := fraction_surj (eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.derivative P))⁻¹
  obtain ⟨Q, hQ⟩ := (hdvd (S₀ * Polynomial.derivative P - Polynomial.C h₀)).1 (by
    rw [eval_subtractive, eval_poly_mul_discriminant_height_main, eval_poly_over_mv_poly_on_C, ← e₀]
    field_simp
    ring)
  choose S h hh e using fun i => fraction_surj (u i)
  set Δ := h₀ * ∏ i, h i with delta_def
  have hΔ : Δ ≠ 0 := mul_ne_zero hh₀ (Finset.prod_ne_zero_iff.2 fun i _ => hh i)
  set a := -(Q * Polynomial.C (∏ i, h i))
  set b := S₀ * Polynomial.C (∏ i, h i)
  have h_bezout : a * P + b * Polynomial.derivative P = Polynomial.C Δ := by
    rw [delta_def, Polynomial.C_mul]
    linear_combination (Polynomial.C (∏ i, h i)) * hQ
  have inj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap k ℂ)) :=
    MvPolynomial.map_injective _ (algebraMap k ℂ).injective
  let Z : implicit_function_data_main_multivariable_approximation n :=
    { eqn := map_polynomial_to_complex P
      discriminant_bound_polynomial_coefficient_height_bounds := MvPolynomial.map (algebraMap k ℂ) Δ
      monic := p_eq_maximal_ideal.map _
      degree_pos := by rw [map_polynomial_to_complex, p_eq_maximal_ideal.natDegree_map]; exact hPdeg
      period_pair_discriminant_nonzero := fun h0 => hΔ (inj (by rw [h0, map_zero]))
      bezout_identity_for_norm_derivative := ⟨a.map (MvPolynomial.map (algebraMap k ℂ)),
        b.map (MvPolynomial.map (algebraMap k ℂ)), by
          rw [map_polynomial_to_complex, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
            ← Polynomial.map_add, h_bezout, Polynomial.map_C]⟩ }
  refine ⟨t, Δ, Z, ⟨rfl, ⟨P, rfl, ⟨_, _, h_bezout⟩, hdvd⟩, fraction_surj⟩, fun i => ?_⟩
  refine ⟨Polynomial.C (h₀ * ∏ j ∈ Finset.univ.erase i, h j) * S i, ?_⟩
  rw [eval_poly_mul_discriminant_height_main, eval_poly_over_mv_poly_on_C, ← e i, delta_def,
    ← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i)]
  simp only [map_mul]
  ring

end bounded_height_framework.main_multivariable_approximation
