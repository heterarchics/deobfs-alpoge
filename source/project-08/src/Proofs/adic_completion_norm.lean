module
public import Proofs.weierstrass_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField Polynomial WithZeroMulInt

section Construction

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

private theorem to_nnreal_exp_zpow {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    toNNReal he (WithZero.exp n) = e ^ n := by
  rw [toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rfl

private theorem norm_of_adic_completion (x : F) :
    ‖(x : w.adicCompletion F)‖ =
      (toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x) : ℝ) := by
  rw [FinitePlace.norm_def, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

@[instance_reducible]
private noncomputable def nontrivially_normed_adic_completion :
    NontriviallyNormedField (w.adicCompletion F) :=
  { (inferInstance : NormedField (w.adicCompletion F)) with
    non_trivial := by
      obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
      refine ⟨((π⁻¹ : F) : w.adicCompletion F), ?_⟩
      rw [norm_of_adic_completion, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, to_nnreal_exp_zpow,
        zpow_one]
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal w }

attribute [local instance] nontrivially_normed_adic_completion

private theorem char_zero_adic_completion : CharZero (w.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (w.adicCompletion F)).injective

attribute [local instance] char_zero_adic_completion

private theorem norm_approximated_by_base_field (k : w.adicCompletion F) :
    ∃ c : F, ‖algebraMap F (w.adicCompletion F) c‖ = ‖k‖ := by
  by_cases hk : k = 0
  · exact ⟨0, by simp [hk]⟩
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
  have boolean_component_weight : Valued.v k ≠ 0 := by simpa using hk
  refine ⟨π ^ (-WithZero.log (Valued.v k)), ?_⟩
  rw [show algebraMap F (w.adicCompletion F) (π ^ (-WithZero.log (Valued.v k))) =
    ((π ^ (-WithZero.log (Valued.v k)) : F) : w.adicCompletion F) from rfl,
    norm_of_adic_completion, FinitePlace.norm_def w k, map_zpow₀, hπ, ← WithZero.exp_zsmul]
  simp [WithZero.exp_log boolean_component_weight]

private abbrev algebraic_closure_adic_completion := AlgebraicClosure (w.adicCompletion F)

private noncomputable def alg_closure_lift :
    AlgebraicClosure F →ₐ[F] algebraic_closure_adic_completion w :=
  IsAlgClosed.lift

private theorem alg_closure_lift_injective : Function.Injective (alg_closure_lift w) :=
  (alg_closure_lift w).toRingHom.injective

private theorem root_in_lift_range {q : F[X]} (hq : q ≠ 0) {z : algebraic_closure_adic_completion w}
    (hz : aeval z q = 0) : z ∈ Set.range (alg_closure_lift w) := by
  have hs : (q.map (algebraMap F (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have bounded_integral_power_and_root : ((q.map (algebraMap F (AlgebraicClosure F))).map
      (alg_closure_lift w).toRingHom).IsRoot z := by
    rw [Polynomial.map_map]
    erw [AlgHom.comp_algebraMap]
    rw [IsRoot.def, eval_map_algebraMap, hz]
  obtain ⟨y, hy⟩ := hs.mem_range_of_isRoot (Polynomial.map_ne_zero hq) bounded_integral_power_and_root
  exact ⟨y, hy⟩

private theorem lift_ring_hom_to_subring (τ : algebraic_closure_adic_completion w ≃ₐ[w.adicCompletion F]
    algebraic_closure_adic_completion w) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ a, alg_closure_lift w (σ a) = τ (alg_closure_lift w a) := by
  let ι := alg_closure_lift w
  let g : AlgebraicClosure F →ₐ[F] algebraic_closure_adic_completion w :=
    ((τ.restrictScalars F : algebraic_closure_adic_completion w ≃ₐ[F] _) : _ →ₐ[F] _).comp ι
  have hg : ∀ a, g a ∈ ι.range := by
    intro a
    have hq : minpoly F a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    obtain ⟨y, hy⟩ := root_in_lift_range w hq (z := g a) (by
      simp only [g, AlgHom.comp_apply, aeval_algHom_apply, minpoly.aeval, map_zero])
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjective ι (alg_closure_lift_injective w)
  let σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F :=
    (e.symm : ι.range →ₐ[F] AlgebraicClosure F).comp (g.codRestrict ι.range hg)
  refine ⟨AlgEquiv.ofBijective σ₀ (Algebra.IsAlgebraic.algHom_bijective σ₀), fun a => ?_⟩
  have h := AlgEquiv.ofInjective_apply ι (alg_closure_lift_injective w) (e.symm ⟨g a, hg a⟩)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

private noncomputable def alg_closure_absolute_value : AbsoluteValue (AlgebraicClosure F) ℝ where
  toFun a := spectralNorm (w.adicCompletion F) (algebraic_closure_adic_completion w) (alg_closure_lift w a)
  map_mul' a b := by
    simp only [map_mul]
    exact map_mul (spectralMulAlgNorm (w.adicCompletion F) (algebraic_closure_adic_completion w)) _ _
  nonneg' a := spectralNorm_nonneg _
  eq_zero' a := by
    change spectralMulAlgNorm (w.adicCompletion F) (algebraic_closure_adic_completion w) _ = 0 ↔ _
    rw [map_eq_zero_iff_eq_zero, map_eq_zero_iff _ (alg_closure_lift_injective w)]
  add_le' a b := by
    simp only [map_add]
    exact (isNonarchimedean_spectralNorm _ _).trans (max_le_add_of_nonneg
      (spectralNorm_nonneg _) (spectralNorm_nonneg _))

private theorem abs_value_depends_on_minpoly {a b : AlgebraicClosure F}
    (h : minpoly (w.adicCompletion F) (alg_closure_lift w a) =
      minpoly (w.adicCompletion F) (alg_closure_lift w b)) :
    alg_closure_absolute_value w a = alg_closure_absolute_value w b := by
  change spectralNorm _ _ _ = spectralNorm _ _ _
  unfold spectralNorm
  rw [h]

private def minpoly_preserving_equivs : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
  {σ | ∀ a, minpoly (w.adicCompletion F) (alg_closure_lift w (σ a)) =
    minpoly (w.adicCompletion F) (alg_closure_lift w a)}

private theorem abs_value_on_base_field (x : F) :
    alg_closure_absolute_value w (algebraMap F (AlgebraicClosure F) x) =
      ‖algebraMap F (w.adicCompletion F) x‖ := by
  change spectralNorm _ _ _ = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply F (w.adicCompletion F)
    (algebraic_closure_adic_completion w), spectralNorm_extends]

private theorem norm_is_algebraic_integer (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ minpoly_preserving_equivs w, σ x = y) ∧
        alg_closure_absolute_value w (∏ y ∈ s, y) = alg_closure_absolute_value w (algebraMap F _ c) := by
  classical
  set K := w.adicCompletion F
  set ι := alg_closure_lift w
  set P := minpoly K (ι x) with hP
  set q := minpoly F x
  have hq : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have h_d_f_p : IsIntegral K (ι x) := Algebra.IsIntegral.isIntegral _
  let s := (q.aroots (AlgebraicClosure F)).toFinset.filter (fun y => minpoly K (ι y) = P)
  have hmem : ∀ y, y ∈ s ↔ ∃ σ ∈ minpoly_preserving_equivs w, σ x = y := by
    intro y
    simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨-, hy⟩
      obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (algebraic_closure_adic_completion w)).mp hy
      obtain ⟨σ, hσ⟩ := lift_ring_hom_to_subring w τ
      refine ⟨σ, fun a => by rw [hσ, minpoly.algEquiv_eq], alg_closure_lift_injective w ?_⟩
      rw [hσ]
      exact hτ
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨⟨hq, ?_⟩, hσ x⟩
      rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  have hroots : s.map ⟨ι, alg_closure_lift_injective w⟩ =
      (P.aroots (algebraic_closure_adic_completion w)).toFinset := by
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h_y_exists_3 := (Finset.mem_filter.mp hy).2
      exact ⟨minpoly.ne_zero h_d_f_p, by rw [← h_y_exists_3]; exact minpoly.aeval _ _⟩
    · rintro ⟨-, hz⟩
      have hdvd : P ∣ q.map (algebraMap F K) := minpoly.dvd K (ι x) (by
        rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
      have h_witness_46 : aeval z q = 0 := by
        rw [← aeval_map_algebraMap K]
        exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz
      obtain ⟨y, rfl⟩ := root_in_lift_range w hq h_witness_46
      refine ⟨y, ?_, rfl⟩
      simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
      refine ⟨⟨hq, alg_closure_lift_injective w ?_⟩, ?_⟩
      · rw [← aeval_algHom_apply, h_witness_46, map_zero]
      · exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h_d_f_p) hz
          (minpoly.monic h_d_f_p)).symm
  have hcard : s.card = P.natDegree := by
    rw [← Finset.card_map ⟨ι, alg_closure_lift_injective w⟩, hroots,
      ← card_rootSet_eq_natDegree (K := algebraic_closure_adic_completion w)
        (minpoly.irreducible h_d_f_p).separable (IsAlgClosed.splits _)]
    simp [rootSet_def, hP]
  obtain ⟨c, hc⟩ := norm_approximated_by_base_field w (P.coeff 0)
  refine ⟨s, c, hmem, ?_⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ y ∈ s, alg_closure_absolute_value w y = alg_closure_absolute_value w x := fun y hy =>
    abs_value_depends_on_minpoly w (Finset.mem_filter.mp hy).2
  rw [abs_value_on_base_field, hc, map_prod, Finset.prod_congr rfl cubic_diophantine_bound_for_helper_fn, Finset.prod_const, hcard]
  change spectralNorm K (algebraic_closure_adic_completion w) (ι x) ^ _ = _
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) (minpoly.natDegree_pos h_d_f_p).ne']

theorem existence_compatible_absolute_value_valuation_height_bounds_5_2 : existence_compatible_absolute_value_valuation_height_bounds_5_3 := by
  intro F _ _ w
  refine ⟨alg_closure_absolute_value w, minpoly_preserving_equivs w, ?_, fun a => rfl, ?_, ?_, norm_is_algebraic_integer w⟩
  · intro a b
    change spectralNorm _ _ _ ≤ max (spectralNorm _ _ _) (spectralNorm _ _ _)
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _
  · intro x hx
    have boolean_component_weight : w.valuation F x ≠ 0 := by simpa using hx
    rw [abs_value_on_base_field, show algebraMap F (w.adicCompletion F) x = (x : w.adicCompletion F)
      from rfl, norm_of_adic_completion, ← WithZero.exp_log boolean_component_weight, to_nnreal_exp_zpow, local_deficiency, neg_neg,
      NNReal.coe_zpow, NNReal.coe_natCast]
  · intro σ hσ a
    exact abs_value_depends_on_minpoly w (hσ a)

end Construction

end valuation_height_bounds_4
