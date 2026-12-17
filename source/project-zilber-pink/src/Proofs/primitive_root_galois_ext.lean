import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.unramified_frobenius_abelian

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

open Polynomial in
theorem primitive_root_galois_extension {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {Q : ℕ} (hQ : Q.Prime) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : Algebra K L')
      (_ : IsScalarTower K L L') (_ : IsGalois K L') (ζ : 𝓞 L'), IsPrimitiveRoot ζ Q ∧
      (∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
        g = 1) ∧
      ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ has_ramification_above K L p →
        ¬ has_ramification_above K L' p := by
  classical
  have h_log_height_nonneg_2 : Q ≠ 0 := hQ.ne_zero
  have q_pos_2 : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have : NeZero Q := ⟨h_log_height_nonneg_2⟩
  obtain ⟨f, h_separable, h_splitting⟩ := IsGalois.is_separable_splitting_field K L
  have rational_in_zmultiples_implies_zero : f ≠ 0 := h_separable.ne_zero
  have height_bound_with_discriminant_height_and_lattice_definitions : (cyclotomic Q K) ≠ 0 := cyclotomic_ne_zero Q K
  let L' := SplittingField ((cyclotomic Q K).map (algebraMap K L))
  have : FiniteDimensional K L' := Module.Finite.trans L L'
  have : NumberField L' := NumberField.of_module_finite L L'
  have : IsSplittingField K L' (f * cyclotomic Q K) :=
    IsSplittingField.mul (F := K) (K := L) (L := L') f (cyclotomic Q K) rational_in_zmultiples_implies_zero height_bound_with_discriminant_height_and_lattice_definitions
  have : Normal K L' := Normal.of_isSplittingField (f * cyclotomic Q K)
  have l_prime_exists : IsGalois K L' := { to_normal := inferInstance }
  have : NeZero (Q : L') := ⟨Nat.cast_ne_zero.mpr h_log_height_nonneg_2⟩
  have h_splits_2 : Splits (cyclotomic Q L') := by
    have := SplittingField.splits ((cyclotomic Q K).map (algebraMap K L))
    simpa only [map_cyclotomic] using this
  obtain ⟨μ, hμ0⟩ := h_splits_2.exists_eval_eq_zero (degree_cyclotomic_pos Q L' q_pos_2).ne'
  have hμ : IsPrimitiveRoot μ Q := (isRoot_cyclotomic_iff (R := L')).mp hμ0
  have h_faithful_smul : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) →
      g μ = μ → g = 1 := by
    intro g g_in_closure h_disjoint_mem
    let g' : L' →ₐ[L] L' := { g.toRingEquiv.toRingHom with commutes' := fun r => g_in_closure r }
    have hg' : g' = AlgHom.id L L' := by
      refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet _) ?_
      intro x hx
      rw [mem_rootSet] at hx
      have hxr : (cyclotomic Q L').IsRoot x := by
        have h2 := hx.2
        simpa only [aeval_def, eval₂_eq_eval_map, map_cyclotomic, IsRoot.def] using h2
      have hxp : IsPrimitiveRoot x Q := (isRoot_cyclotomic_iff (R := L')).mp hxr
      obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hxp.pow_eq_one
      change g (μ ^ i) = μ ^ i
      rw [map_pow, h_disjoint_mem]
    ext x
    exact DFunLike.congr_fun hg' x
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, l_prime_exists,
    hμ.toInteger, hμ.toInteger_isPrimitiveRoot, ?_, ?_⟩
  · intro g g_in_closure aeval_unit_inv
    exact h_faithful_smul g g_in_closure (congrArg Subtype.val aeval_unit_inv)
  · intro P prime_annihilator_max hQP poly_membership h_diff_det_hyp
    obtain ⟨P', h_witness_85, p_prime, kernel_nonzero⟩ := h_diff_det_hyp
    apply kernel_nonzero
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [Ideal.mem_inertia] at hg
    have : P'.IsMaximal := h_witness_85
    have ideal_under_compose : (P'.under (𝓞 L)).under (𝓞 K) = P := by rw [Ideal.under_under]; exact p_prime
    have : (P'.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under (𝓞 L) P'
    have hbot := inertia_trivial_unramified_artin_l_frobenius poly_membership (P'.under (𝓞 L)) ideal_under_compose
    have hres : g.restrictNormal L ∈ (P'.under (𝓞 L)).inertia Gal(L/K) := by
      rw [Ideal.mem_inertia]
      intro y
      have hy : algebraMap (𝓞 L) (𝓞 L') (g.restrictNormal L • y) =
          g • algebraMap (𝓞 L) (𝓞 L') y := by
        apply Subtype.ext
        exact AlgEquiv.restrictNormal_commutes g L (y : L)
      change algebraMap (𝓞 L) (𝓞 L') _ ∈ P'
      rw [map_sub, hy]
      exact hg _
    rw [hbot, Subgroup.mem_bot] at hres
    have g_in_closure : ∀ x : L, g (algebraMap L L' x) = algebraMap L L' x := by
      intro x
      rw [← AlgEquiv.restrictNormal_commutes, hres]
      rfl
    apply h_faithful_smul g g_in_closure
    set ζ : 𝓞 L' := hμ.toInteger with h_zeta_def
    have hζ : IsPrimitiveRoot ζ Q := hμ.toInteger_isPrimitiveRoot
    have aeval_unit_inv : g • ζ - ζ ∈ P' := hg ζ
    suffices heq : g • ζ = ζ from congrArg Subtype.val heq
    by_contra hne'
    have h_integral_4 : ζ ^ Q = 1 := hζ.pow_eq_one
    have eta_le_x_pow : (g • ζ) ^ Q = 1 := by rw [← smul_pow', h_integral_4, smul_one]
    have house_one_le_one_house_function_and_theta_polynomials : ζ ^ (Q - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hQ.one_lt.le, h_integral_4]
    set ν : 𝓞 L' := ζ ^ (Q - 1) * g • ζ with delta_ratio_def
    have eval_in_val_set : ν ^ Q = 1 := by
      rw [delta_ratio_def, mul_pow, eta_le_x_pow, mul_one, ← pow_mul, mul_comm (Q - 1) Q, pow_mul, h_integral_4, one_pow]
    have h_one_le_nu : ν ≠ 1 := by
      intro h1
      apply hne'
      calc g • ζ = (ζ ^ (Q - 1) * ζ) * g • ζ := by rw [house_one_le_one_house_function_and_theta_polynomials, one_mul]
        _ = ζ * ν := by rw [delta_ratio_def]; ring
        _ = ζ := by rw [h1, mul_one]
    have hν : IsPrimitiveRoot ν Q := by
      rw [IsPrimitiveRoot.iff_orderOf]
      rcases hQ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one eval_in_val_set) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) h_one_le_nu
      · exact h
    have h_lower_bound_21 : 1 - ν ∈ P' := by
      have : (1 : 𝓞 L') - ν = -(ζ ^ (Q - 1)) * (g • ζ - ζ) := by
        rw [delta_ratio_def]
        linear_combination (-1 : 𝓞 L') * house_one_le_one_house_function_and_theta_polynomials
      rw [this]
      exact P'.mul_mem_left _ aeval_unit_inv
    have H_product_rule : (Q : 𝓞 L') = ∏ a ∈ primitiveRoots Q (𝓞 L'), (1 - a) := by
      rw [← eval_one_cyclotomic_prime (R := 𝓞 L') (p := Q),
        cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
      simp
    have h_prime_le : (Q : 𝓞 L') ∈ P' := by
      rw [H_product_rule]
      exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ((mem_primitiveRoots q_pos_2).2 hν)) h_lower_bound_21
    apply hQP
    rw [← p_prime]
    change algebraMap (𝓞 K) (𝓞 L') (Q : 𝓞 K) ∈ P'
    rw [map_natCast]
    exact h_prime_le

end

end artin_l_frobenius

end invariant_function_structure
