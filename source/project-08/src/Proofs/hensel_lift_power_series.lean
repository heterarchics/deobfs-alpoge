module

public import Proofs.hensel_embedding_extension
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open Polynomial IntermediateField valuation_height_bounds_4.heights_valuations_kahler

variable {k : Type} [Field k]

private lemma constant_coeff_of_aeval_composition (a : k) (H : k[X][X]) (c : PowerSeries k) :
    PowerSeries.constantCoeff
        ((H.map (aeval (PowerSeries.C a + PowerSeries.X)).toRingHom).eval c) =
      H.evalEval a (PowerSeries.constantCoeff c) := by
  have h : PowerSeries.constantCoeff.comp (aeval (PowerSeries.C a + PowerSeries.X)).toRingHom =
      evalRingHom a := by
    ext <;> simp
  rw [eval_map, hom_eval₂, h, evalEval, ← coe_evalRingHom, eval, hom_eval₂]
  simp

private lemma aeval_equals_taylor_map (a : k) (p : k[X]) :
    aeval ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k) p =
      algebraMap k[X] (LaurentSeries k) (taylor a p) := by
  have hC : (algebraMap k[X] (LaurentSeries k)).comp C = algebraMap k (LaurentSeries k) :=
    RingHom.ext fun c => by
      rw [RingHom.comp_apply, algebraMap_hahnSeries_apply, Polynomial.coe_C]
      simp [HahnSeries.algebraMap_apply']
  rw [taylor_apply, comp, hom_eval₂, hC, aeval_def]
  simp [add_comm]

private lemma aeval_at_C_plus_X_injective (a : k) :
    Function.Injective
      (aeval (R := k) ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)) := by
  intro p q h
  rw [aeval_equals_taylor_map, aeval_equals_taylor_map] at h
  exact taylor_injective a (algebraMap_hahnSeries_injective ℤ h)

theorem hensel_root_implies_main_implication : hensel_root_implies_lift_power_series := by
  intro conjugation_mod_ideal_lift k K _ _ _ G t y a b hG hab homogeneous_poly_deriv_at_zero
  set ψ := (aeval (PowerSeries.C a + PowerSeries.X) : k[X] →ₐ[k] PowerSeries k).toRingHom
  obtain ⟨s, hs0, hs⟩ := conjugation_mod_ideal_lift k (G.map ψ) b
    (by rwa [constant_coeff_of_aeval_composition, PowerSeries.constantCoeff_C])
    (by rwa [derivative_map, constant_coeff_of_aeval_composition, PowerSeries.constantCoeff_C])
  set τ := ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)
  let φ₀ : k⟮t⟯ →ₐ[k] LaurentSeries k :=
    (RatFunc.liftAlgHom (aeval τ)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_at_C_plus_X_injective a))).comp
      (RatFunc.algEquivOfTranscendental t hG.transcendental).symm.toAlgHom
  have hφ₀ : φ₀ (AdjoinSimple.gen k t) = τ := by
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, RatFunc.algEquivOfTranscendental_symm_gen,
      ← RatFunc.algebraMap_X]
    exact (RatFunc.liftRingHom_algebraMap _ _ X).trans (aeval_X τ)
  have hρ : φ₀.comp (aeval (AdjoinSimple.gen k t)) = aeval τ := algHom_ext (by simp [hφ₀])
  have hψ : (HahnSeries.ofPowerSeries ℤ k).comp ψ = (aeval τ).toRingHom :=
    ringHom_ext (fun c => by simp [ψ, HahnSeries.algebraMap_apply']) (by simp [ψ, τ])
  let _ : Algebra k⟮t⟯ (LaurentSeries k) := φ₀.toRingHom.toAlgebra
  have : FiniteDimensional k⟮t⟯ K :=
    Module.finite_of_finrank_pos (hG.natDegree_eq ▸ hG.natDegree_pos)
  have hint : IsIntegral k⟮t⟯ y := .of_finite _ _
  have htop : k⟮t⟯⟮y⟯ = ⊤ := restrictScalars_injective k (by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, hG.adjoin_eq])
  have hadj : Algebra.adjoin k⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop, top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop hint hadj
  have hinj : Function.Injective (aeval (R := k) (AdjoinSimple.gen k t)) := by
    refine Function.Injective.of_comp (f := algebraMap k⟮t⟯ K) ?_
    convert transcendental_iff_injective.mp hG.transcendental using 1
    ext p
    simp
  set tower_fixed_subgroup := G.map (aeval (R := k) (AdjoinSimple.gen k t)).toRingHom
  have h_aeval_ne_zero : aeval y tower_fixed_subgroup = 0 := by
    rw [aeval_def, eval₂_map]
    convert hG.root using 2
    ext <;> simp
  obtain ⟨q, hq⟩ := minpoly.dvd k⟮t⟯ y h_aeval_ne_zero
  have h_finite_family_nonneg : tower_fixed_subgroup ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr (ne_zero_of_natDegree_gt hG.natDegree_pos)
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp_all
  have total_coeff_degree : q.natDegree = 0 := by
    have h1 := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) zero_character_bounded_denominator, natDegree_map_eq_of_injective hinj,
      hG.natDegree_eq, pb.finrank, PowerBasis.ofAdjoinEqTop_dim] at h1
    omega
  have bounded_integral_power_and_root : aeval (s : LaurentSeries k) (minpoly k⟮t⟯ pb.gen) = 0 := by
    have h2 : aeval (s : LaurentSeries k) tower_fixed_subgroup = 0 := by
      rw [aeval_def, eval₂_map]
      change eval₂ (φ₀.comp (aeval (AdjoinSimple.gen k t))).toRingHom _ _ = 0
      rw [hρ, ← hψ, ← hom_eval₂, ← eval_map, hs, map_zero]
    rw [hq, eq_C_of_natDegree_eq_zero total_coeff_degree, map_mul, aeval_C, mul_eq_zero] at h2
    refine h2.resolve_right ?_
    rw [RingHom.algebraMap_toAlgebra]
    refine (_root_.map_ne_zero _).mpr fun h => zero_character_bounded_denominator ?_
    rw [eq_C_of_natDegree_eq_zero total_coeff_degree, h, map_zero]
  let ψ₁ := pb.lift (s : LaurentSeries k) bounded_integral_power_and_root
  refine ⟨{ ψ₁.toRingHom with commutes' c := ?_ }, s, hs0, pb.lift_gen _ bounded_integral_power_and_root, ?_⟩
  · change ψ₁ (algebraMap k K c) = _
    rw [IsScalarTower.algebraMap_apply k k⟮t⟯ K, AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    exact φ₀.commutes c
  · change ψ₁ (algebraMap k⟮t⟯ K (AdjoinSimple.gen k t)) = _
    rw [AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    exact hφ₀

end valuation_height_bounds_4.quadratic_field_height_bounds
