module
public import Proofs.gaussian_theta_kernel_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private theorem homogeneous_alg_hom_scaling {σ L F : Type*} [Field L] [Field F] [Algebra L F]
    (ρ : MvPolynomial σ L →ₐ[L] F) {x₀ : F} (hx₀ : x₀ ≠ 0) {d : ℕ} {A : MvPolynomial σ L}
    (hA : A.IsHomogeneous d) : ρ A = x₀ ^ d * aeval (fun c => ρ (X c) / x₀) A := by
  rw [DFunLike.congr_fun (MvPolynomial.aeval_unique ρ) A]
  conv_lhs => rw [A.as_sum]
  conv_rhs => rw [A.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [hA.degree_eq_sum_deg_support he]
  simp only [Finsupp.prod, Function.comp_apply, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  field_simp

private theorem homogeneous_sum_quotient_rule {σ L F : Type*} [Field L] [Field F] [Algebra L F]
    (ρ : MvPolynomial σ L →ₐ[L] F) {d d' : ℕ} {A B A' B' : MvPolynomial σ L}
    (hA : A.IsHomogeneous d) (hB : B.IsHomogeneous d) (hB₀ : ρ B ≠ 0)
    (hA' : A'.IsHomogeneous d') (hB' : B'.IsHomogeneous d') (h_rho_ne_zero : ρ B' ≠ 0) :
    (A * B' + A' * B).IsHomogeneous (d + d') ∧ (B * B').IsHomogeneous (d + d') ∧
      ρ (B * B') ≠ 0 ∧ ρ A / ρ B + ρ A' / ρ B' = ρ (A * B' + A' * B) / ρ (B * B') := by
  refine ⟨(hA.mul hB').add ?_, hB.mul hB', by simp [hB₀, h_rho_ne_zero], ?_⟩
  · rw [add_comm d d']
    exact hA'.mul hB
  · simp only [map_add, map_mul]
    field_simp

private theorem homogeneous_product_quotient_rule {σ L F : Type*} [Field L] [Field F] [Algebra L F]
    (ρ : MvPolynomial σ L →ₐ[L] F) {d d' : ℕ} {A B A' B' : MvPolynomial σ L}
    (hA : A.IsHomogeneous d) (hB : B.IsHomogeneous d) (hB₀ : ρ B ≠ 0)
    (hA' : A'.IsHomogeneous d') (hB' : B'.IsHomogeneous d') (h_rho_ne_zero : ρ B' ≠ 0) :
    (A * A').IsHomogeneous (d + d') ∧ (B * B').IsHomogeneous (d + d') ∧
      ρ (B * B') ≠ 0 ∧ ρ A / ρ B * (ρ A' / ρ B') = ρ (A * A') / ρ (B * B') := by
  refine ⟨hA.mul hA', hB.mul hB', by simp [hB₀, h_rho_ne_zero], ?_⟩
  simp only [map_mul]
  field_simp

private theorem element_is_ratio_of_homogeneous_gaussian_theta_transformations {g M : ℕ} (hM : 0 < M) {L F : Type} [Field L]
    [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (hx₀ : ρ (X (zero_cocycle hM)) ≠ 0) (k : intermediate_field_from_ratio hM ρ) :
    ∃ (d : ℕ) (A B : MvPolynomial (derivation_rank_kernel_structure g M) L), A.IsHomogeneous d ∧
      B.IsHomogeneous d ∧ ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B := by
  let P : IntermediateField L F :=
    { carrier := {k | ∃ (d : ℕ) (A B : MvPolynomial (derivation_rank_kernel_structure g M) L), A.IsHomogeneous d ∧
        B.IsHomogeneous d ∧ ρ B ≠ 0 ∧ k = ρ A / ρ B}
      mul_mem' := by
        rintro _ _ ⟨d, A, B, hA, hB, hB₀, rfl⟩ ⟨d', A', B', hA', hB', h_rho_ne_zero, rfl⟩
        exact ⟨d + d', _, _, homogeneous_product_quotient_rule ρ hA hB hB₀ hA' hB' h_rho_ne_zero⟩
      add_mem' := by
        rintro _ _ ⟨d, A, B, hA, hB, hB₀, rfl⟩ ⟨d', A', B', hA', hB', h_rho_ne_zero, rfl⟩
        exact ⟨d + d', _, _, homogeneous_sum_quotient_rule ρ hA hB hB₀ hA' hB' h_rho_ne_zero⟩
      algebraMap_mem' := fun a =>
        ⟨0, C a, 1, isHomogeneous_C _ a, isHomogeneous_one _ _, by simp, by simp⟩
      inv_mem' := by
        rintro _ ⟨d, A, B, hA, hB, hB₀, rfl⟩
        by_cases hA₀ : ρ A = 0
        · exact ⟨d, 0, B, isHomogeneous_zero _ _ d, hB, hB₀, by simp [hA₀]⟩
        · exact ⟨d, B, A, hB, hA, hA₀, by rw [inv_div]⟩ }
  have hle : intermediate_field_from_ratio hM ρ ≤ P := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨1, X c, X (zero_cocycle hM), isHomogeneous_X _ c, isHomogeneous_X _ _, hx₀, rfl⟩
  exact hle k.2

private theorem aeval_decomposition_via_X_ratio {g M : ℕ} (hM : 0 < M) {L F : Type} [Field L]
    [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    ((aeval (normalized_evaluation hM ρ) P : intermediate_field_from_ratio hM ρ) : F) =
      aeval (fun c => ρ (X c) / ρ (X (zero_cocycle hM))) P := by
  change (intermediate_field_from_ratio hM ρ).val (aeval (normalized_evaluation hM ρ) P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

theorem module_element_extension_exists : module_element_extension := by
  intro g M hM L _ F _ _ ρ hx₀ m
  set x₀ := ρ (X (zero_cocycle hM)) with h_x0_def
  choose d A B hA hB hB₀ hk using element_is_ratio_of_homogeneous_gaussian_theta_transformations hM ρ hx₀
  let β : intermediate_field_from_ratio hM ρ → intermediate_field_from_ratio hM ρ :=
    fun k => (aeval (normalized_evaluation hM ρ) (B k))⁻¹
  have hβ : ∀ k, ((β k : intermediate_field_from_ratio hM ρ) : F) = x₀ ^ d k / ρ (B k) := by
    intro k
    have rho_le_iterate := homogeneous_alg_hom_scaling ρ hx₀ (hB k)
    have kernel_nonzero : aeval (fun c => ρ (X c) / x₀) (B k) ≠ 0 := by
      intro h
      exact hB₀ k (by rw [rho_le_iterate, h, mul_zero])
    simp only [β, IntermediateField.coe_inv, aeval_decomposition_via_X_ratio, ← h_x0_def]
    rw [rho_le_iterate]
    field_simp
  obtain ⟨S, hS⟩ := m.fg_property
  let R : Subalgebra L (intermediate_field_from_ratio hM ρ) :=
    Algebra.adjoin L (Set.range (normalized_evaluation hM ρ) ∪ β '' (S : Set _) ∪ (S : Set _))
  have hle : m.ring ≤ R := hS ▸ Algebra.adjoin_mono Set.subset_union_right
  have hfg : R.FG := Subalgebra.fg_def.mpr
    ⟨_, ((Set.finite_range _).union ((S.finite_toSet).image β)).union S.finite_toSet, rfl⟩
  have fraction_surj : IsFractionRing R (intermediate_field_from_ratio hM ρ) := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    have := m.isFractionRing
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective m.ring z
    exact ⟨Subalgebra.inclusion hle x, Subalgebra.inclusion hle y, rfl⟩
  refine ⟨⟨R, hfg, fraction_surj, fun j => Subalgebra.inclusion hle (m.coord j),
      m.isTranscendenceBasis, Subalgebra.inclusion hle m.coeff,
      (map_ne_zero_iff _ (Subalgebra.inclusion_injective hle)).mpr m.coeff_ne_zero⟩,
    hle, fun j => rfl, rfl, fun c => Algebra.subset_adjoin (Or.inl (Or.inl ⟨c, rfl⟩)), ?_⟩
  intro r hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨c, rfl⟩ | ⟨k, h_local_property, rfl⟩) | hxS
    · exact ⟨1, X c, X (zero_cocycle hM), isHomogeneous_X _ c, isHomogeneous_X _ _, hx₀,
        rfl, 1, R.one_mem, by simpa using (div_self hx₀).symm⟩
    · exact ⟨d k, X (zero_cocycle hM) ^ d k, B k, isHomogeneous_X_pow _ _, hB k, hB₀ k,
        by rw [hβ, map_pow], β k, Algebra.subset_adjoin (Or.inl (Or.inr ⟨k, h_local_property, rfl⟩)), hβ k⟩
    · exact ⟨d x, A x, B x, hA x, hB x, hB₀ x, hk x, β x,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, hxS, rfl⟩)), hβ x⟩
  | algebraMap a =>
    exact ⟨0, C a, 1, isHomogeneous_C _ a, isHomogeneous_one _ _, by simp, by simp, 1,
      R.one_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, P, Q, hP, hQ, prod_monic, hx, γ, gamma_bound_3, hγ⟩ := hx
    obtain ⟨e', P', Q', hP', hQ', eval_zero_iff_neg, hy, γ', h_gamma_prime, hγ'⟩ := hy
    obtain ⟨h₁, h₂, h₃, h₄⟩ := homogeneous_sum_quotient_rule ρ hP hQ prod_monic hP' hQ' eval_zero_iff_neg
    refine ⟨e + e', _, _, h₁, h₂, h₃, by rw [IntermediateField.coe_add, hx, hy, h₄], γ * γ',
      R.mul_mem gamma_bound_3 h_gamma_prime, ?_⟩
    rw [IntermediateField.coe_mul, hγ, hγ', map_mul, pow_add]
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨e, P, Q, hP, hQ, prod_monic, hx, γ, gamma_bound_3, hγ⟩ := hx
    obtain ⟨e', P', Q', hP', hQ', eval_zero_iff_neg, hy, γ', h_gamma_prime, hγ'⟩ := hy
    obtain ⟨h₁, h₂, h₃, h₄⟩ := homogeneous_product_quotient_rule ρ hP hQ prod_monic hP' hQ' eval_zero_iff_neg
    refine ⟨e + e', _, _, h₁, h₂, h₃, by rw [IntermediateField.coe_mul, hx, hy, h₄], γ * γ',
      R.mul_mem gamma_bound_3 h_gamma_prime, ?_⟩
    rw [IntermediateField.coe_mul, hγ, hγ', map_mul, pow_add]
    field_simp

end bounded_height_framework_2.gaussian_theta_transformations
