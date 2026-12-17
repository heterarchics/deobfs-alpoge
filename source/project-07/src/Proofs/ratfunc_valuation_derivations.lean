module
public import Proofs.bivariate_poly_degree_bounds
public import Proofs.local_hom_unit_lift
public import Proofs.kaehler_differential_transcendental
public import Proofs.field_extension_trdeg
public import Proofs.valuation_aeval_bounds
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.FieldTheory.RatFunc.Valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial IntermediateField

namespace valuation_subrings_derivations

theorem algebraMap_eq_aeval_X (g : ℚ[X]) : algebraMap ℚ[X] (RatFunc ℚ) g = aeval (RatFunc.X : RatFunc ℚ) g := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem adjoin_X_is_top_valuation_subrings_derivations : ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  have h : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ := fun g => by
    rw [algebraMap_eq_aeval_X]
    exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ _)
  rw [← RatFunc.num_div_denom f]
  exact div_mem (h _) (h _)

theorem ratfunc_X_transcendental_over_Q : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
  convert RatFunc.transcendental_X (K := ℚ)
  exact Subsingleton.elim _ _

theorem exists_derivation_X_maps_to_one : ∃ δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ), δ RatFunc.X = 1 := by
  have : FiniteDimensional ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ (RatFunc ℚ) :=
    Module.finite_of_finrank_eq_succ (finrank_eq_one_iff_eq_top.mpr adjoin_X_is_top_valuation_subrings_derivations)
  have pred_trace := valuation_transcendence_main.intermediate_field_finite_generation.trdeg_eq_one_transcendental (F := ℚ) RatFunc.X ratfunc_X_transcendental_over_Q
  obtain ⟨b, hb⟩ := valuation_transcendence_main.kaehler_differential_basis.exists_wronskian_pair_injective pred_trace RatFunc.X ratfunc_X_transcendental_over_Q
  refine ⟨(b.coord ()).compDer (KaehlerDifferential.D ℚ (RatFunc ℚ)), ?_⟩
  simp [← hb]

variable {δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)}

theorem derivation_on_polynomial_image (hδ : δ RatFunc.X = 1) (g : ℚ[X]) :
    δ (algebraMap ℚ[X] (RatFunc ℚ) g) = algebraMap ℚ[X] (RatFunc ℚ) (derivative g) := by
  rw [algebraMap_eq_aeval_X, Derivation.map_aeval, hδ, smul_eq_mul, mul_one, algebraMap_eq_aeval_X]

theorem derivation_preserves_valuation_subring_valuation_subrings_derivations (hδ : δ RatFunc.X = 1) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) {f : RatFunc ℚ} (hf : f ∈ O) : δ f ∈ O := by
  set N := algebraMap ℚ[X] (RatFunc ℚ) f.num
  set D := algebraMap ℚ[X] (RatFunc ℚ) f.denom
  have hD0 : D ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr f.denom_ne_zero
  have h_nonneg_product_6 : N / D = f := RatFunc.num_div_denom f
  have witt_vector_unit_2 : D⁻¹ ∈ O := by
    by_contra h
    have hlt : O.valuation D < 1 := by
      have h1 : 1 < O.valuation D⁻¹ := by rw [← not_le, O.valuation_le_one_iff]; exact h
      rwa [O.valuation.one_lt_val_iff (inv_ne_zero hD0), inv_inv] at h1
    have hN : O.valuation N < 1 := by
      have hf1 : O.valuation f ≤ 1 := (O.valuation_le_one_iff f).mpr hf
      have : N = f * D := by rw [← h_nonneg_product_6]; field_simp
      rw [this, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hf1) hlt
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom f
    have h1 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hab
    rw [map_add, map_mul, map_mul, map_one] at h1
    have h_valuation_bound_6 : O.valuation (algebraMap ℚ[X] (RatFunc ℚ) a * N + algebraMap ℚ[X] (RatFunc ℚ) b * D) < 1 := by
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO a))) hN
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO b))) hlt
    rw [h1, map_one] at h_valuation_bound_6
    exact lt_irrefl _ h_valuation_bound_6
  rw [← h_nonneg_product_6, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, derivation_on_polynomial_image hδ,
    derivation_on_polynomial_image hδ]
  exact O.toSubring.mul_mem (O.toSubring.pow_mem witt_vector_unit_2 2)
    (O.toSubring.sub_mem (O.toSubring.mul_mem (hO _) (hO _)) (O.toSubring.mul_mem (hO _) (hO _)))

theorem modular_form_is_polynomial_in_E4_E6 {F : RatFunc ℚ}
    (hF : ∀ O : ValuationSubring (RatFunc ℚ), (∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) → F ∈ O) :
    ∃ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g = F := by
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc ℚ) F fun v => ?_
  refine (Valuation.mem_valuationSubring_iff _ _).mp (hF _ fun g => ?_)
  rw [Valuation.mem_valuationSubring_iff, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one g

theorem rationals_in_valuation_subring_valuation_subrings_derivations (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c ∈ O := by
  have h : algebraMap ℚ (RatFunc ℚ) = (algebraMap ℚ[X] (RatFunc ℚ)).comp C := Subsingleton.elim _ _
  rw [h]
  exact hO _

open Classical in
def infty_valuation_subring : ValuationSubring (RatFunc ℚ) := (RatFunc.inftyValuation ℚ).valuationSubring

open Classical in
theorem mem_infty_val_subring_iff (f : RatFunc ℚ) : f ∈ infty_valuation_subring ↔ RatFunc.inftyValuation ℚ f ≤ 1 :=
  Valuation.mem_valuationSubring_iff _ _

open Classical in
theorem inverse_polynomial_in_infty_subring {g : ℚ[X]} (hg : g ≠ 0) : (algebraMap ℚ[X] (RatFunc ℚ) g)⁻¹ ∈ infty_valuation_subring := by
  rw [mem_infty_val_subring_iff, map_inv₀, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial _ hg]
  rw [← WithZero.exp_neg, WithZero.exp_le_one_iff]
  simp

theorem X_not_in_infty_subring : (RatFunc.X : RatFunc ℚ) ∉ infty_valuation_subring := by
  classical
  rw [mem_infty_val_subring_iff, RatFunc.inftyValuation.X, WithZero.exp_le_one_iff]
  simp

theorem valuation_of_X_exceeds_one : 1 < infty_valuation_subring.valuation (RatFunc.X : RatFunc ℚ) := by
  rw [← not_le, infty_valuation_subring.valuation_le_one_iff]
  exact X_not_in_infty_subring

theorem nonzero_polynomial_valuation_ge_one {g : ℚ[X]} (hg : g ≠ 0) :
    ¬ infty_valuation_subring.valuation (algebraMap ℚ[X] (RatFunc ℚ) g) < 1 := by
  have h0 : algebraMap ℚ[X] (RatFunc ℚ) g ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hg
  intro h
  have h1 : 1 < infty_valuation_subring.valuation (algebraMap ℚ[X] (RatFunc ℚ) g)⁻¹ := by
    rwa [infty_valuation_subring.valuation.one_lt_val_iff (inv_ne_zero h0), inv_inv]
  rw [← not_le, infty_valuation_subring.valuation_le_one_iff] at h1
  exact h1 (inverse_polynomial_in_infty_subring hg)

theorem constants_in_valuation_ring (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c ∈ infty_valuation_subring := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have h : algebraMap ℚ (RatFunc ℚ) c = RatFunc.C c := Subsingleton.elim (algebraMap ℚ (RatFunc ℚ))
    (RatFunc.C : ℚ →+* RatFunc ℚ) ▸ rfl
  rw [h, mem_infty_val_subring_iff, RatFunc.inftyValuation.C _ hc0]

theorem derivative_of_valuation_ring_element (hδ : δ RatFunc.X = 1) {f : RatFunc ℚ} (hf : f ∈ infty_valuation_subring) :
    infty_valuation_subring.valuation (δ f) < 1 := by
  rcases eq_or_ne f 0 with rfl | rational_in_zmultiples_implies_zero
  · simp
  have hc := constants_in_valuation_ring
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero rational_in_zmultiples_implies_zero
  have nonvanishing_log_representation : RatFunc.X * δ f / f ∈ infty_valuation_subring := by
    have hsplit : f = aeval RatFunc.X f.num / aeval RatFunc.X f.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [algebraMap_eq_aeval_X, algebraMap_eq_aeval_X]
    have hP : aeval (RatFunc.X : RatFunc ℚ) f.num ≠ 0 := by
      rw [← algebraMap_eq_aeval_X]; exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hnum
    have hQ : aeval (RatFunc.X : RatFunc ℚ) f.denom ≠ 0 := by
      rw [← algebraMap_eq_aeval_X]; exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr f.denom_ne_zero
    have heq : RatFunc.X * δ (aeval RatFunc.X f.num / aeval RatFunc.X f.denom) /
        (aeval RatFunc.X f.num / aeval RatFunc.X f.denom) = RatFunc.X * δ (aeval RatFunc.X f.num) /
          aeval RatFunc.X f.num - RatFunc.X * δ (aeval RatFunc.X f.denom) / aeval RatFunc.X f.denom := by
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [hsplit, heq]
    exact infty_valuation_subring.toSubring.sub_mem
      (valuation_transcendence_main.valuation_aeval_bounds.derivation_aeval_ratio_in_O infty_valuation_subring hc δ hδ valuation_of_X_exceeds_one hnum)
      (valuation_transcendence_main.valuation_aeval_bounds.derivation_aeval_ratio_in_O infty_valuation_subring hc δ hδ valuation_of_X_exceeds_one f.denom_ne_zero)
  have h_log_height_nonneg_2 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have heq : δ f = (RatFunc.X * δ f / f) * f * RatFunc.X⁻¹ := by field_simp
  have inv_kronecker_eq : infty_valuation_subring.valuation (RatFunc.X : RatFunc ℚ)⁻¹ < 1 :=
    (infty_valuation_subring.valuation.one_lt_val_iff h_log_height_nonneg_2).mp valuation_of_X_exceeds_one
  rw [heq, map_mul, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) inv_kronecker_eq
  exact mul_le_one' ((infty_valuation_subring.valuation_le_one_iff _).mpr nonvanishing_log_representation) ((infty_valuation_subring.valuation_le_one_iff _).mpr hf)

section Embedding
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ring_hom_from_transcendental_adjoin {t : F} (ht : Transcendental k t) {p : k[X]} (hp : 0 < p.natDegree) :
    ∃ σ : k⟮t⟯ →+* RatFunc k, ∀ g : k[X], σ (aeval (AdjoinSimple.gen k t) g) =
      algebraMap k[X] (RatFunc k) (eval₂RingHom (algebraMap k k[X]) p g) := by
  let φ : k[X] →+* RatFunc k := (algebraMap k[X] (RatFunc k)).comp (eval₂RingHom (algebraMap k k[X]) p)
  have hφ : Function.Injective φ := by
    refine (RatFunc.algebraMap_injective k).comp fun a b hab => ?_
    rw [← sub_eq_zero]
    have h : (a - b).comp p = 0 := by
      rw [comp, ← algebraMap_eq]
      simpa [sub_eq_zero] using hab
    rcases comp_eq_zero_iff.mp h with h | ⟨-, h⟩
    · exact h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      omega
  have hle : nonZeroDivisors k[X] ≤ (nonZeroDivisors (RatFunc k)).comap φ := fun g hg => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff φ hφ).mpr (nonZeroDivisors.ne_zero hg)
  refine ⟨(RatFunc.liftRingHom φ hle).comp (RatFunc.algEquivOfTranscendental t ht).symm.toRingEquiv.toRingHom,
    fun g => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap, φ]

theorem fiber_card_injection_exists (G : k[X][X]) {t y : F} (hM : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y) {p q : k[X]}
    (hp : 0 < p.natDegree) (hpq : G.eval₂ (eval₂RingHom (algebraMap k k[X]) p) q = 0) :
    ∃ ι : F →+* RatFunc k, ι t = algebraMap k[X] (RatFunc k) p := by
  set E := k⟮t⟯
  obtain ⟨σ, hσ⟩ := ring_hom_from_transcendental_adjoin hM.transcendental hp
  let ψ : k[X] →+* E := (aeval (AdjoinSimple.gen k t)).toRingHom
  have hψ : (algebraMap E F).comp ψ = (aeval t : k[X] →ₐ[k] F).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have h_injective_7 : Function.Injective ψ := by
    intro a b hab
    have h := congrArg (algebraMap E F) hab
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at h
    exact (transcendental_iff_injective.mp hM.transcendental) h
  have h_aeval_map_zero_2 : aeval y (G.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hψ]
    exact hM.root
  have hn : 0 < Module.finrank E F := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional E F := Module.finite_of_finrank_pos hn
  have hyi : IsIntegral E y := IsIntegral.of_finite E y
  obtain ⟨r, hr⟩ := minpoly.dvd E y h_aeval_map_zero_2
  have htop : E⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := k), adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have total_coeff_degree : (minpoly E y).natDegree = G.natDegree := by
    rw [← adjoin.finrank hyi, htop, finrank_top', hM.natDegree_eq]
  have h_nat_degree_map : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective h_injective_7 G
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, natDegree_zero] at h_nat_degree_map
    exact absurd h_nat_degree_map.symm hM.natDegree_pos.ne'
  have h_r_bound : r.natDegree = 0 := by
    have h := natDegree_mul (minpoly.ne_zero hyi) hr0
    rw [← hr, h_nat_degree_map, total_coeff_degree] at h
    omega
  have hrc : r.coeff 0 ≠ 0 := fun h => hr0 (by rw [eq_C_of_natDegree_eq_zero h_r_bound, h, C_0])
  let _ : Algebra E (RatFunc k) := σ.toAlgebra
  have h_aeval_eq : σ.comp ψ = (algebraMap k[X] (RatFunc k)).comp (eval₂RingHom (algebraMap k k[X]) p) :=
    RingHom.ext fun g => hσ g
  have bounded_integral_power_and_root : aeval (algebraMap k[X] (RatFunc k) q) (minpoly E y) = 0 := by
    have h1 : aeval (algebraMap k[X] (RatFunc k) q) (G.map ψ) = 0 := by
      rw [aeval_def, eval₂_map, RingHom.algebraMap_toAlgebra, h_aeval_eq, ← hom_eval₂, hpq, map_zero]
    rw [hr, eq_C_of_natDegree_eq_zero h_r_bound, map_mul, aeval_C, mul_eq_zero] at h1
    rcases h1 with h | h
    · exact h
    · exact absurd ((map_eq_zero_iff _ (algebraMap E (RatFunc k)).injective).mp h) hrc
  have hmem : algebraMap k[X] (RatFunc k) q ∈ (minpoly E y).aroots (RatFunc k) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hyi, bounded_integral_power_and_root⟩
  let τ : E⟮y⟯ →ₐ[E] RatFunc k := (algHomAdjoinIntegralEquiv E hyi).symm ⟨_, hmem⟩
  let ι : F →ₐ[E] RatFunc k := τ.comp ((equivOfEq htop).symm.toAlgHom.comp topEquiv.symm.toAlgHom)
  refine ⟨ι.toRingHom, ?_⟩
  change ι t = _
  rw [← AdjoinSimple.algebraMap_gen k t, ι.commutes, RingHom.algebraMap_toAlgebra]
  have h := hσ X
  rw [aeval_X] at h
  rw [h, coe_eval₂RingHom, eval₂_X]

end Embedding

variable {K : Type} [Field K] [Algebra ℚ K]

theorem smul_coe_eq_coe_smul (c : ℚ) (y : RatFunc ℚ) : c • y = algebraMap ℚ (RatFunc ℚ) c * y := by
  rw [RatFunc.smul_eq_C_mul]
  congr 1
  exact congrArg (· c) (Subsingleton.elim (RatFunc.C : ℚ →+* RatFunc ℚ) _)

theorem scalar_tower_fraction_ring (ι : K →ₐ[ℚ] RatFunc ℚ) :
    letI : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
    IsScalarTower ℚ K (RatFunc ℚ) := by
  let : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  refine ⟨fun c a x => ?_⟩
  rw [smul_coe_eq_coe_smul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
    mul_assoc]
  congr 1
  exact ι.commutes c

def kaehler_differential_map_valuation_subrings_derivations (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) : Ω[K⁄ℚ] →ₗ[ℚ] RatFunc ℚ :=
  letI : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K (RatFunc ℚ) := scalar_tower_fraction_ring ι
  (Derivation.liftKaehlerDifferential (δ.compAlgebraMap K)).restrictScalars ℚ

theorem kaehler_differential_map_on_generator (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (a u : K) :
    kaehler_differential_map_valuation_subrings_derivations ι δ (a • KaehlerDifferential.D ℚ K u) = ι a * δ (ι u) := by
  let : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (RatFunc ℚ) := scalar_tower_fraction_ring ι
  simp [kaehler_differential_map_valuation_subrings_derivations, Algebra.smul_def]
  rfl

theorem kaehler_differential_map_image_in_submodule (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ))
    (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) (S : Submodule ℚ (RatFunc ℚ))
    (hS : ∀ a ∈ O, ∀ u ∈ O, a * δ u ∈ S) {s : Ω[K⁄ℚ]} (hs : s ∈ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler ℚ K) :
    kaehler_differential_map_valuation_subrings_derivations ι δ s ∈ S := by
  unfold valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler at hs
  rw [Submodule.mem_iInf] at hs
  have h := hs (O.comap (ι : K →+* RatFunc ℚ))
  rw [Submodule.mem_iInf] at h
  have h' := h fun c => by
    rw [ValuationSubring.mem_comap]
    simpa using hO c
  clear h hs
  induction h' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [kaehler_differential_map_on_generator]
    exact hS _ (ValuationSubring.mem_comap.mp hc) _ (ValuationSubring.mem_comap.mp hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul c x _ hx => rw [LinearMap.map_smul]; exact S.smul_mem c hx

def valuation_ring_as_submodule (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) :
    Submodule ℚ (RatFunc ℚ) where
  carrier := O
  add_mem' := O.add_mem _ _
  zero_mem' := O.zero_mem
  smul_mem' c x hx := by
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hO c) hx

def valuation_max_ideal_as_submodule (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) :
    Submodule ℚ (RatFunc ℚ) where
  carrier := {x | O.valuation x < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact Valuation.map_add_lt _ ha hb
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Algebra.smul_def, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO c))) hx

theorem max_ideal_submodule_membership_iff (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) (x : RatFunc ℚ) :
    x ∈ valuation_max_ideal_as_submodule O hO ↔ O.valuation x < 1 := Iff.rfl

theorem transcendental_extension_kahler_zero (hK : valuation_height_bounds_4.heights_valuations_kahler.transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K) (ι : K →ₐ[ℚ] RatFunc ℚ) {t : K} (ht : Transcendental ℚ t)
    {p : ℚ[X]} (hp : 0 < p.natDegree) (hι : ι t = algebraMap ℚ[X] (RatFunc ℚ) p) :
    valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank ℚ K = 0 := by
  obtain ⟨δ, hδ⟩ := exists_derivation_X_maps_to_one
  obtain ⟨⟨t', ht', hfin⟩, -⟩ := hK
  have pred_trace := valuation_transcendence_main.intermediate_field_finite_generation.trdeg_eq_one_transcendental t' ht'
  obtain ⟨b, hb⟩ := valuation_transcendence_main.kaehler_differential_basis.exists_wronskian_pair_injective pred_trace t ht
  unfold valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank
  by_contra kernel_nonzero
  have hbot : valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler ℚ K ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at kernel_nonzero
    exact kernel_nonzero rfl
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hsum : s = b.repr s () • KaehlerDifferential.D ℚ K t := by
    conv_lhs => rw [← b.sum_repr s]
    simp [hb]
  obtain ⟨c, hsum⟩ : ∃ c : K, s = c • KaehlerDifferential.D ℚ K t := ⟨_, hsum⟩
  have hc0 : c ≠ 0 := fun h => hs0 (by rw [hsum, h, zero_smul])
  have hF : kaehler_differential_map_valuation_subrings_derivations ι δ s = ι c * algebraMap ℚ[X] (RatFunc ℚ) (derivative p) := by
    rw [hsum, kaehler_differential_map_on_generator, hι, derivation_on_polynomial_image hδ]
  obtain ⟨g, hg⟩ := modular_form_is_polynomial_in_E4_E6 (F := kaehler_differential_map_valuation_subrings_derivations ι δ s) fun O hO =>
    kaehler_differential_map_image_in_submodule ι δ O (rationals_in_valuation_subring_valuation_subrings_derivations O hO) (valuation_ring_as_submodule O (rationals_in_valuation_subring_valuation_subrings_derivations O hO))
      (fun a ha u hu => O.mul_mem _ _ ha (derivation_preserves_valuation_subring_valuation_subrings_derivations hδ O hO hu)) hs
  have hinf : kaehler_differential_map_valuation_subrings_derivations ι δ s ∈ valuation_max_ideal_as_submodule infty_valuation_subring (constants_in_valuation_ring) :=
    kaehler_differential_map_image_in_submodule ι δ infty_valuation_subring constants_in_valuation_ring _ (fun a ha u hu => by
      rw [max_ideal_submodule_membership_iff, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((infty_valuation_subring.valuation_le_one_iff _).mpr ha))
        (derivative_of_valuation_ring_element hδ hu)) hs
  have hg0 : g = 0 := by
    by_contra hg0
    rw [max_ideal_submodule_membership_iff, ← hg] at hinf
    exact nonzero_polynomial_valuation_ge_one hg0 hinf
  rw [hg0, map_zero, eq_comm, hF, mul_eq_zero] at hg
  rcases hg with h | h
  · exact hc0 ((map_eq_zero_iff ι ι.toRingHom.injective).mp h)
  · have h' : derivative p = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mp h
    exact hp.ne' (Polynomial.derivative_eq_zero.mp h')

theorem irreducible_poly_constant_eval_degree {G : ℚ[X][X]} (hG : Irreducible G) (h_min_spec : 0 < G.natDegree) {c : ℚ} {q : ℚ[X]}
    (hpq : G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) (C c)) q = 0) : q.natDegree = 0 := by
  by_contra hq
  have hcomp : eval₂RingHom (algebraMap ℚ ℚ[X]) (C c) = C.comp (evalRingHom c) := by
    refine RingHom.ext fun g => ?_
    simp only [coe_eval₂RingHom, RingHom.comp_apply, coe_evalRingHom, algebraMap_eq]
    exact eval₂_at_apply C c
  rw [hcomp, ← eval₂_map, ← comp] at hpq
  have is_unit_preserved_under_ring_map : G.map (evalRingHom c) = 0 := by
    rcases comp_eq_zero_iff.mp hpq with h | ⟨-, h⟩
    · exact h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      exact absurd this hq
  have hdvd : C (X - C c) ∣ G := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => dvd_iff_isRoot.mpr ?_
    have h := congrArg (coeff · i) is_unit_preserved_under_ring_map
    simpa using h
  obtain ⟨H, hH⟩ := hdvd
  rcases hG.isUnit_or_isUnit hH with h | h
  · have h' := natDegree_eq_zero_of_isUnit (isUnit_C.mp h)
    rw [natDegree_X_sub_C] at h'
    exact one_ne_zero h'
  · have h' := natDegree_mul_le (p := C (X - C c)) (q := H)
    rw [← hH, natDegree_C, natDegree_eq_zero_of_isUnit h] at h'
    omega

end valuation_subrings_derivations

open valuation_subrings_derivations in
theorem constant_factorization_condition_holds : valuation_subrings_derivations := by
  intro G g p q hG ⟨K, _, _, t, y, hM, hK, hgen⟩ hg hpq
  have hp : p.natDegree = 0 := by
    by_contra hp
    obtain ⟨ι, hι⟩ := fiber_card_injection_exists G hM (Nat.pos_of_ne_zero hp) hpq
    have h0 := transcendental_extension_kahler_zero hK ι.toRatAlgHom hM.transcendental (Nat.pos_of_ne_zero hp) hι
    omega
  refine ⟨hp, ?_⟩
  rw [eq_C_of_natDegree_eq_zero hp] at hpq
  exact irreducible_poly_constant_eval_degree (local_hom_composite_instance G hG) hM.natDegree_pos hpq

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
