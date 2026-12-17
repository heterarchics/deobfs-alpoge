import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

private theorem order_and_leading_coeff_characterization {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have independent_on_Z : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) independent_on_Z
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def hahn_series_map_ring_hom_hahn_series_linear_maps (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem hahn_series_map_coeff_hahn_series_linear_maps {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (hahn_series_map_ring_hom_hahn_series_linear_maps F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem algebra_map_hahn_series_single_hahn_series_linear_maps {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem algebra_map_hahn_series_via_base {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    hahn_series_map_ring_hom_hahn_series_linear_maps F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [hahn_series_map_coeff_hahn_series_linear_maps, integral_covering_and_lifting.hahn_algebra_map_single_zero, algebra_map_hahn_series_single_hahn_series_linear_maps]
  by_cases h : n = 0 <;> simp [h]

private theorem algebra_map_hahn_series_commutes {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [algebra_map_hahn_series_single_hahn_series_linear_maps, integral_covering_and_lifting.hahn_algebra_map_single_zero]

theorem opaque_implication_prop_instance : implication_prop := by
  intro hS F E _ _ _ g A C Φ D Ψ μ v hC hΦ hA hD hΨ hμ hbound
  set mu_unit : Eˣ := Units.mk0 μ hμ with h_measure_univ_ne_zero
  have h_val_lt_one_13 : ∀ n : ℤ, ((mu_unit ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, h_measure_univ_ne_zero, Units.val_mk0]
  obtain ⟨σ, hσ, h_derivation_in⟩ := ((hS.jacobian_groupoid_props E).2 mu_unit).1
  let ρ : A →+* E⸨X⸩ := (hahn_series_map_ring_hom_hahn_series_linear_maps F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (hahn_series_map_ring_hom_hahn_series_linear_maps F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, algebra_map_hahn_series_via_base, algebra_map_hahn_series_commutes,
          AlgEquiv.commutes, AlgEquiv.commutes] }
  have hι : ∀ a : A, ι a = σ (Ψ (ρ a)) := fun _ => rfl
  refine ⟨ι, hμ, ?_, ?_⟩
  · intro f
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      subst this
      simp
    set n := f.1.order
    have hlc : f.1.coeff n ≠ 0 := by
      have := HahnSeries.leadingCoeff_eq_zero.not.2 hf
      rwa [HahnSeries.leadingCoeff_eq] at this
    have h0 : ∀ m < n, f.1.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    obtain ⟨h1, one_mem_n⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (hahn_series_map_ring_hom_hahn_series_linear_maps F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [hahn_series_map_coeff_hahn_series_linear_maps, h1 m hm, map_zero]
    obtain ⟨h3, h_arith_eq⟩ := hΨ.1 n _ h2
    obtain ⟨h4, h_odd_integer_exists⟩ := hσ n _ h3
    have complex_sign_to_zmod2 : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (hahn_series_map_ring_hom_hahn_series_linear_maps F E (Φ f.1)))).coeff n = _
      rw [h_odd_integer_exists, h_arith_eq, hahn_series_map_coeff_hahn_series_linear_maps, one_mem_n, h_val_lt_one_13]
      simp
    have kernel_nonzero : (ι f).coeff n ≠ 0 := by
      rw [complex_sign_to_zmod2]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := order_and_leading_coeff_characterization (fun m hm => by rw [hι]; exact h4 m hm) kernel_nonzero
    refine ⟨ho, ?_⟩
    rw [hl, complex_sign_to_zmod2, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have h_nat_degree_bound_3 : leading_term_at_k k (D.f k) := (hS.ring_span_char E g D hD).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have h_exists_10 : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hA] at h_exists_10
      obtain ⟨a, ha, h_val_lt_one_3⟩ := Subalgebra.mem_map.1 h_exists_10
      refine ⟨⟨a, ha⟩, ?_⟩
      show hahn_series_map_ring_hom_hahn_series_linear_maps F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← h_val_lt_one_3]
      rfl
    have h_degree_a_map := ((hS.ring_span_char F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
    have h_representable := ((hS.ring_span_char E g _ h_degree_a_map).1 y).1 hy
    have norm_yt_bound : y ∈ Submodule.span E (Set.range ρ) := by
      rw [h_representable]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    have h_compat_4 : σ (D.f k) ∈ Submodule.span E (Set.range ι) := by
      rw [← hyk]
      change σ (Ψ y) ∈ _
      clear hyk h_representable hy
      induction norm_yt_bound using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        exact Submodule.subset_span ⟨a, (hι a).symm⟩
      | zero => simp
      | add z z' _ _ hz hz' =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hz hz'
      | smul c z _ hz =>
        rw [integral_covering_and_lifting.alg_equiv_smul, integral_covering_and_lifting.alg_equiv_smul]
        exact Submodule.smul_mem _ _ hz
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, h_derivation_in, h_val_lt_one_13, smul_eq_mul]
    refine ⟨μ ^ k • σ (D.f k), Submodule.smul_mem _ _ h_compat_4, ?_⟩
    have ideal_restriction_norm_bound : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, h_nat_degree_bound_3.2 m hm, mul_zero, mul_zero]
    have house_one_le_one_house_function_and_theta_polynomials : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, h_nat_degree_bound_3.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := order_and_leading_coeff_characterization ideal_restriction_norm_bound (by rw [house_one_le_one_house_function_and_theta_polynomials]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, house_one_le_one_house_function_and_theta_polynomials], fun n => ?_⟩
    by_cases hn : n < -(k : ℤ)
    · rw [ideal_restriction_norm_bound n hn, map_zero]
      exact zero_le_one
    · obtain ⟨w, hw⟩ : ∃ w : ℕ, n = (w : ℤ) - k := ⟨(n + k).toNat, by omega⟩
      have heq : (μ ^ k • σ (D.f k)).coeff n = μ ^ w * D.c k w := by
        rw [hcoeff, ← mul_assoc, step_function_structure_matrix_step_filtration_foundations.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
        congr 2
        omega
      rw [heq]
      exact hbound k hk w

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
