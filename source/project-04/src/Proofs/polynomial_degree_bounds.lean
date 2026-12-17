module
public import Proofs.integral_covering_existence
import Proofs.kahler_differential_derivations

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial Module

private theorem bounded_degree_monotone_kahler_differential_scheme_theory {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : algebraic_independence_bounding.main_estimates_and_descent g P) : algebraic_independence_bounding.main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem evaluation_bound_monotone_kahler_differential_scheme_theory {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : algebraic_independence_bounding.bounded_dependence_with_constant g y x) : algebraic_independence_bounding.bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hB, he⟩ := hx
  exact ⟨H, hH, bounded_degree_monotone_kahler_differential_scheme_theory h hB, he⟩

private theorem coefficient_bound_monotone_kahler_differential_scheme_theory {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : algebraic_independence_bounding.bounded_rational_expression g w x) : algebraic_independence_bounding.bounded_rational_expression g' w x := by
  obtain ⟨a, c, ha, hc, kernel_nonzero, he⟩ := hx
  exact ⟨a, c, bounded_degree_monotone_kahler_differential_scheme_theory h ha, bounded_degree_monotone_kahler_differential_scheme_theory h hc, kernel_nonzero, he⟩

private theorem exists_degree_bound_for_mvPolynomial {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, algebraic_independence_bounding.main_estimates_and_descent g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, le_self_add, ?_⟩
  exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le

private theorem support_exponent_le_degree_bound {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : algebraic_independence_bounding.main_estimates_and_descent g P) {d : σ →₀ ℕ} (hd : d ∈ P.support) (i : σ) : d i ≤ g := by
  refine le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hP.1)
  exact Finsupp.le_degree i d

private theorem coeff_natAbs_le_two_pow_degree_bound {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ}
    (hH : algebraic_independence_bounding.main_estimates_and_descent g H) (d : σ →₀ ℕ) : (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hd).trans hH.2
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    simp

private theorem bounded_degree_set_is_finite {σ : Type} [Finite σ] (g : ℕ) :
    {H : MvPolynomial σ ℤ | algebraic_independence_bounding.main_estimates_and_descent g H}.Finite := by
  classical
  have := Fintype.ofFinite σ
  set T := Fintype.piFinset fun _ : σ → Fin (g + 1) => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  let e : (σ → Fin (g + 1)) → σ →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)
  set ψ : MvPolynomial σ ℤ → (σ → Fin (g + 1)) → ℤ := fun H m => H.coeff (e m)
  have maps : ∀ H ∈ {H : MvPolynomial σ ℤ | algebraic_independence_bounding.main_estimates_and_descent g H},
      ψ H ∈ (T : Set ((σ → Fin (g + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h : |H.coeff (e m)| ≤ 2 ^ g := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast coeff_natAbs_le_two_pow_degree_bound hH (e m)
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial σ ℤ | algebraic_independence_bounding.main_estimates_and_descent g H} := by
    intro H hH H' h_apply_9 h
    ext d
    by_cases hd : ∀ i, d i ≤ g
    · have hm : e (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [e]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial σ ℤ, algebraic_independence_bounding.main_estimates_and_descent g P → P.coeff d = 0 := by
        intro P hP
        apply MvPolynomial.notMem_support_iff.mp
        intro hmem
        have := support_exponent_le_degree_bound hP hmem i
        omega
      rw [zero H hH, zero H' h_apply_9]
  exact Set.Finite.of_finite_image (T.finite_toSet.subset (Set.image_subset_iff.mpr maps)) inj

private theorem nonzero_when_generator_not_in_ideal {k : Type} [Field k] (V : projective_scheme_data k) {j : Fin (V.M + 1)}
    (hj : X j ∉ V.ideal) : V.coeff_in_W_of_sum_mem j ≠ 0 := by
  rw [projective_scheme_data.coeff_in_W_of_sum_mem, Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact hj

private theorem adjoin_range_is_top_kahler_differential_scheme_theory {k : Type} [Field k] (V : projective_scheme_data k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin k (Set.range fun i => ratio_map V θ hb (some i)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  set L := IntermediateField.adjoin k (Set.range fun i => ratio_map V θ hb (some i))
  have hS : V.function_field_adjoin ≤ L.map V.function_field_adjoin.val := by
    change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem j} ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, hj, rfl⟩
    have h1 : ratio_map V θ hb (some i) ∈ L := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have h2 : ratio_map V θ hb (some j) ∈ L := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    refine ⟨ratio_map V θ hb (some i) / ratio_map V θ hb (some j), L.div_mem h1 h2, ?_⟩
    have corollary_Q := nonzero_when_generator_not_in_ideal V hb
    have hj0 := nonzero_when_generator_not_in_ideal V hj
    simp only [map_div₀]
    change (V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem b) / (V.coeff_in_W_of_sum_mem j / V.coeff_in_W_of_sum_mem b) = V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem j
    field_simp
  obtain ⟨z, hz, hzy⟩ := hS y.2
  rwa [show z = y from Subtype.ext hzy] at hz

private theorem transcendence_basis_exists_from_ideal {k : Type} [Field k] (V : projective_scheme_data k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {n : ℕ} (hn : has_transcendence_basis k V.function_field_adjoin n) :
    ∃ T : Fin n → Fin (V.M + 1),
      IsTranscendenceBasis k fun l => ratio_map V θ hb (some (T l)) := by
  obtain ⟨s, hs⟩ := hn
  set r : Fin (V.M + 1) → V.function_field_adjoin := fun i => ratio_map V θ hb (some i)
  have hadj := adjoin_range_is_top_kahler_differential_scheme_theory V θ hb
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range r)) V.function_field_adjoin :=
    ⟨fun x => by
      have hx : x ∈ IntermediateField.adjoin k (Set.range r) := by
        rw [hadj]; exact IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range r))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) V.function_field_adjoin :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have : FaithfulSMul k V.function_field_adjoin :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k _).injective
  obtain ⟨u, nonvanishing_on_closed_ball, hu⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range r)
  have hcard : Cardinal.mk u = Cardinal.mk (Fin n) := hu.cardinalMk_eq hs
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  have hmem : ∀ l, ∃ i, r i = (e.symm l : V.function_field_adjoin) := fun l => nonvanishing_on_closed_ball (e.symm l).2
  choose T hT using hmem
  refine ⟨T, ?_⟩
  have heq : (fun l => ratio_map V θ hb (some (T l))) =
      (Subtype.val : u → V.function_field_adjoin) ∘ e.symm :=
    funext fun l => hT l
  rw [heq]
  exact (isTranscendenceBasis_equiv e.symm).mpr hu

private theorem adjoin_eq_top_implies_subalgebra_contains_all {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] {θ : k} (h : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T : Subalgebra ℚ K) (hθ : algebraMap k K θ ∈ T) (a : k) : algebraMap k K a ∈ T := by
  have ha : a ∈ Algebra.adjoin ℚ {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral θ).isAlgebraic, h]
    exact IntermediateField.mem_top
  have hm : algebraMap k K a ∈ (Algebra.adjoin ℚ {θ}).map (algebraMap k K).toRatAlgHom :=
    ⟨a, ha, rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton] at hm
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hθ) hm

private theorem adjoin_range_eq_top_from_variety {k : Type} [Field k] [NumberField k] (V : projective_scheme_data k) {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin ℚ (Set.range (ratio_map V θ hb)) = ⊤ := by
  set L := IntermediateField.adjoin ℚ (Set.range (ratio_map V θ hb))
  have coeff_mul_hull : algebraMap k V.function_field_adjoin θ ∈ L.toSubalgebra :=
    IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hk : ∀ a : k, algebraMap k V.function_field_adjoin a ∈ L := fun a =>
    adjoin_eq_top_implies_subalgebra_contains_all hθ L.toSubalgebra coeff_mul_hull a
  let L' : IntermediateField k V.function_field_adjoin := L.toSubfield.toIntermediateField hk
  have hle : IntermediateField.adjoin k (Set.range fun i => ratio_map V θ hb (some i)) ≤ L' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩ : ratio_map V θ hb (some i) ∈ L)
  rw [adjoin_range_is_top_kahler_differential_scheme_theory] at hle
  rw [eq_top_iff]
  intro y _
  exact hle (IntermediateField.mem_top (x := y))

private theorem ideal_membership_iff_aeval_zero_kahler_differential_scheme_theory {k : Type} [Field k] (V : projective_scheme_data k)
    (Q : MvPolynomial (Fin (V.M + 1)) k) : Q ∈ V.ideal ↔ aeval V.coeff_in_W_of_sum_mem Q = 0 := by
  have h : aeval V.coeff_in_W_of_sum_mem Q = algebraMap _ V.homogeneous_fraction_ring (Ideal.Quotient.mk V.ideal Q) := by
    let φ : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.homogeneous_fraction_ring :=
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.homogeneous_fraction_ring).comp
        (Ideal.Quotient.mkₐ k V.ideal)
    have h1 : φ (aeval X Q) = aeval (fun i => φ (X i)) Q := by
      rw [MvPolynomial.comp_aeval_apply]
    rw [aeval_X_left_apply] at h1
    exact h1.symm
  rw [h, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem element_bounded_rational_expression_from_full_adjoin {K τ : Type} [Field K] [CharZero K] (w : τ → K)
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (y : K) : ∃ g, algebraic_independence_bounding.bounded_rational_expression g w y := by
  let S : IntermediateField ℚ K :=
    { carrier := {y | ∃ a c : MvPolynomial τ ℤ, aeval w c ≠ 0 ∧ aeval w c * y = aeval w a}
      mul_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * a', c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_mul, map_mul, ← hx, ← hz]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * c' + a' * c, c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hz]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := by
        intro q
        have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        refine ⟨C q.num, C (q.den : ℤ), by simp [hd], ?_⟩
        rw [eq_ratCast, Rat.cast_def]
        have hC : aeval w (C (q.den : ℤ)) = (q.den : K) := by simp
        have hN : aeval w (C q.num) = (q.num : K) := by simp
        rw [hC, hN]
        field_simp
      inv_mem' := by
        rintro x ⟨a, c, hc, hx⟩
        by_cases h0 : x = 0
        · exact ⟨0, 1, by simp, by simp [h0]⟩
        · refine ⟨c, a, ?_, ?_⟩
          · rw [← hx]; exact mul_ne_zero hc h0
          · rw [← hx]; field_simp }
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩
      exact ⟨X i, 1, by simp, by simp⟩)
  rw [hw] at hle
  obtain ⟨a, c, hc, hy⟩ := hle (IntermediateField.mem_top (x := y))
  obtain ⟨ga, hga⟩ := exists_degree_bound_for_mvPolynomial a
  obtain ⟨gc, alg_elem_in_bot_over_alg_closed⟩ := exists_degree_bound_for_mvPolynomial c
  exact ⟨ga + gc, a, c, bounded_degree_monotone_kahler_differential_scheme_theory (Nat.le_add_right _ _) hga,
    bounded_degree_monotone_kahler_differential_scheme_theory (Nat.le_add_left _ _) alg_elem_in_bot_over_alg_closed, hc, hy⟩

private theorem transcendence_basis_element_bounded_dependence {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, algebraic_independence_bounding.bounded_dependence_with_constant g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, pred_trace⟩
    exact pred_trace (ht.isAlgebraic.isAlgebraic _)
  have morphism_evaluation_at_points : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at morphism_evaluation_at_points
  push Not at morphism_evaluation_at_points
  obtain ⟨H, hH, h_alg_indep_apply⟩ := morphism_evaluation_at_points
  obtain ⟨g, hg⟩ := exists_degree_bound_for_mvPolynomial H
  exact ⟨g, H, h_alg_indep_apply, hg, hH⟩

private theorem algebra_instance_from_transcendence_basis (K : Type) [Field K] [CharZero K] {n : ℕ}
    (T : Fin n → K) (hT : IsTranscendenceBasis ℚ T) :
    letI : Algebra (MvPolynomial (Fin n) ℚ) K :=
      (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
    Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  refine ⟨fun x => ?_⟩
  have hS := hT.isAlgebraic
  rw [Algebra.adjoin_range_eq_range_aeval] at hS
  obtain ⟨p, hp0, hpx⟩ := hS.isAlgebraic x
  have hsurj : Function.Surjective (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict :=
    AlgHom.rangeRestrict_surjective _
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => hsurj (p.coeff k))
  refine ⟨q, fun h => hp0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
  have hcomp : (algebraMap (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).range K).comp
      ((aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict : MvPolynomial (Fin n) ℚ →+* _) =
      algebraMap (MvPolynomial (Fin n) ℚ) K := rfl
  rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
  erw [hq]
  rw [← Polynomial.aeval_def, hpx]

private theorem derivation_basis_with_identity_matrix (K : Type) [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) : ∃ shift_deriv : Basis (Fin n) K (Derivation ℚ K K),
      (Matrix.of fun i j => shift_deriv j (t i)) = 1 := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval t : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  have height_invariance_under_field_embedding : ∀ p, algebraMap (MvPolynomial (Fin n) ℚ) K p = aeval t p := fun _ => rfl
  have _ : IsScalarTower ℚ (MvPolynomial (Fin n) ℚ) K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [height_invariance_under_field_embedding, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial (Fin n) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ht.1
  have _ : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K :=
    algebra_instance_from_transcendence_basis K t ht
  let _ : Algebra (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : IsScalarTower (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.isScalarTower_liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : CharZero (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) K).charZero
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.IsAlgebraic.extendScalars
      (IsFractionRing.injective (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)))
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) K :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K
  let hbc := KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin n) ℚ) K
  let b := hbc.basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin n))
  have b_bound : ∀ i, KaehlerDifferential.mvPolynomialBasis ℚ (Fin n) i =
      KaehlerDifferential.D ℚ (MvPolynomial (Fin n) ℚ) (X i) := fun i =>
    Basis.apply_eq_iff.2 (KaehlerDifferential.mvPolynomialBasis_repr_D_X ℚ (Fin n) i)
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ K (t i) := by
    intro i
    rw [IsBaseChange.basis_apply, b_bound, KaehlerDifferential.map_D, height_invariance_under_field_embedding, aeval_X]
  refine ⟨b.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ K), ?_⟩
  ext i j
  rw [Matrix.of_apply, Basis.map_apply, KaehlerDifferential.linearMapEquivDerivation_apply_apply,
    ← hb, Basis.dualBasis_apply_self, Matrix.one_apply]

private theorem exists_solution_from_valuation_conditions {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] {n m : ℕ} (t : Fin n → K) (ht : IsTranscendenceBasis ℚ t)
    (ω : Fin (n + 1) → tensor_exterior_power k K n m) (hω : is_proportional_family k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), n_residue_valuation_subring k n O →
      is_expressible_over_set k n m (O : Set K) (ω i)) :
    ∃ f : Fin (n + 1) → K, tensor_valuation_condition k m t f := by
  obtain ⟨shift_deriv, homogeneous_poly_deriv_at_zero⟩ := derivation_basis_with_identity_matrix K t ht
  obtain ⟨ev, hinj, aeval_height_bound_height_valuation_bounds⟩ := main_result_74 k K n m shift_deriv
  have hε : ev (PiTensorProduct.tprod K fun _ : Fin m => kaehler_differential_wedge k n t : tensor_exterior_power k K n m) = 1 := by
    rw [aeval_height_bound_height_valuation_bounds (fun _ => t), homogeneous_poly_deriv_at_zero]
    simp
  refine ⟨fun i => ev (ω i), ?_⟩
  have h_omega_ge_half : (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => kaehler_differential_wedge k n t : tensor_exterior_power k K n m)) = ω :=
    funext fun i => hinj (by rw [map_smul, hε, smul_eq_mul, mul_one])
  change is_proportional_family k n m (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => kaehler_differential_wedge k n t : tensor_exterior_power k K n m)) ∧ _
  rw [h_omega_ge_half]
  exact ⟨hω, hreg⟩

private theorem polynomial_divisibility_lift {k : Type} [Field k] {M n : ℕ} (b : Fin (M + 1))
    (T : Fin n → Fin (M + 1)) (H : MvPolynomial (Fin n) k) :
    ∃ (Q : MvPolynomial (Fin (M + 1)) k) (D : ℕ), Q.IsHomogeneous D ∧
      ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (M + 1) → L), x b ≠ 0 →
        aeval x Q = x b ^ D * aeval (fun l => x (T l) / x b) H := by
  classical
  refine ⟨∑ a ∈ H.support, C (H.coeff a) * X b ^ (H.totalDegree - a.degree) *
    ∏ l, X (T l) ^ (a l), H.totalDegree, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro a ha
    have total_coeff_degree : a.degree ≤ H.totalDegree := le_totalDegree ha
    have h1 : (C (H.coeff a) * X b ^ (H.totalDegree - a.degree) :
        MvPolynomial (Fin (M + 1)) k).IsHomogeneous (0 + (H.totalDegree - a.degree)) :=
      (isHomogeneous_C _ _).mul (isHomogeneous_X_pow _ _)
    have h2 : (∏ l, X (T l) ^ (a l) : MvPolynomial (Fin (M + 1)) k).IsHomogeneous
        (∑ l, a l) := IsHomogeneous.prod _ _ _ fun l _ => isHomogeneous_X_pow _ _
    convert h1.mul h2 using 1
    rw [Finsupp.degree_eq_sum] at total_coeff_degree ⊢
    omega
  · intro L _ _ x hx
    have hH : aeval (fun l => x (T l) / x b) H =
        ∑ a ∈ H.support, aeval (fun l => x (T l) / x b) (monomial a (H.coeff a)) := by
      conv_lhs => rw [H.as_sum]
      rw [map_sum]
    rw [hH]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, map_prod, aeval_monomial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have total_coeff_degree : a.degree ≤ H.totalDegree := le_totalDegree ha
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finsupp.degree_eq_sum] at total_coeff_degree
    have hsplit : x b ^ H.totalDegree = x b ^ (H.totalDegree - ∑ l, a l) * x b ^ (∑ l, a l) := by
      rw [← pow_add, Nat.sub_add_cancel total_coeff_degree]
    rw [hsplit, Finsupp.degree_eq_sum]
    field_simp

private theorem height_bound_via_place_estimates {F : Type} [Field F] [NumberField F] {M : ℕ}
    (x : Fin (M + 1) → F) (i b : Fin (M + 1)) :
    Height.logHeight₁ (x i / x b) ≤ Height.logHeight x := by
  rw [Height.logHeight₁_div_eq_logHeight]
  have h : ![x i, x b] = x ∘ ![i, b] := by
    ext j
    fin_cases j <;> rfl
  rw [h]
  exact Height.logHeight_comp_le _ _

private theorem main_height_bound_from_variety {k : Type} [Field k] [NumberField k] (V : projective_scheme_data k)
    (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {n : ℕ} (hn : 0 < n)
    (T : Fin n → Fin (V.M + 1)) (hT : AlgebraicIndependent k fun l => ratio_map V θ hb (some (T l)))
    (F : Type) [Field F] [NumberField F] [Algebra k F] (E : ℕ) (C : ℝ)
    (h : ∀ x : Fin (V.M + 1) → F, V.is_cone_point x → x b ≠ 0 →
      algebraic_independence_bounding.bounded_algebraic_dependence E (fun l => x (T l) / x b) ∨ Height.logHeight x ≤ C) :
    V.has_nullstellary_property F := by
  classical
  let l₀ : Fin n := ⟨0, hn⟩
  let S : Finset (MvPolynomial (Fin n) ℤ) := (bounded_degree_set_is_finite E).toFinset.filter (· ≠ 0)
  let U : Finset F := (NumberField.finite_setOfPred_logHeight₁_le F C).toFinset
  have hint : ∀ u : F, IsIntegral k u := fun u =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) u).tower_top
  let p : Polynomial k := ∏ u ∈ U, minpoly k u
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => minpoly.ne_zero (hint u)
  have hpU : ∀ u ∈ U, Polynomial.aeval u p = 0 := fun u hu => by
    simp only [p, map_prod]
    exact Finset.prod_eq_zero hu (minpoly.aeval k u)
  let height_invariance_and_tuple_bounds : MvPolynomial (Fin n) k := Polynomial.aeval (X l₀ : MvPolynomial (Fin n) k) p *
    ∏ H ∈ S, MvPolynomial.map (algebraMap ℤ k) H
  have l_maps_to_zero : ∀ (L : Type) [Field L] [Algebra k L] (y : Fin n → L), aeval y height_invariance_and_tuple_bounds =
      Polynomial.aeval (y l₀) p * ∏ H ∈ S, aeval y (MvPolynomial.map (algebraMap ℤ k) H) :=
      fun L _ _ y => by
    simp only [height_invariance_and_tuple_bounds, map_mul, map_prod]
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  obtain ⟨Q, D, hQ, aeval_height_bound_height_valuation_bounds⟩ := polynomial_divisibility_lift b T height_invariance_and_tuple_bounds
  refine ⟨X b * Q, D + 1, ?_, ?_, ?_⟩
  · have := (isHomogeneous_X k b).mul hQ
    rwa [Nat.add_comm 1 D] at this
  · have hcb : V.coeff_in_W_of_sum_mem b ≠ 0 := fun h0 => hb ((ideal_membership_iff_aeval_zero_kahler_differential_scheme_theory V (X b)).2
      (by rw [aeval_X]; exact h0))
    rw [ideal_membership_iff_aeval_zero_kahler_differential_scheme_theory, map_mul, aeval_X, aeval_height_bound_height_valuation_bounds V.homogeneous_fraction_ring V.coeff_in_W_of_sum_mem hcb, l_maps_to_zero]
    have hind : AlgebraicIndependent k fun l => V.coeff_in_W_of_sum_mem (T l) / V.coeff_in_W_of_sum_mem b :=
      hT.map' (f := V.function_field_adjoin.val) Subtype.val_injective
    refine mul_ne_zero hcb (mul_ne_zero (pow_ne_zero _ hcb) (mul_ne_zero ?_ ?_))
    · exact fun h0 => hp0 (transcendental_iff.1 (hind.transcendental l₀) p h0)
    · refine Finset.prod_ne_zero_iff.mpr fun H hH h0 => ?_
      refine (Finset.mem_filter.1 hH).2
        (MvPolynomial.map_injective _ (algebraMap ℤ k).injective_int ?_)
      rw [algebraicIndependent_iff.1 hind _ h0, map_zero]
  · intro x hx
    by_cases hxb : x b = 0
    · simp [hxb]
    rw [map_mul, aeval_X, aeval_height_bound_height_valuation_bounds F x hxb, l_maps_to_zero]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    rcases h x hx hxb with ⟨H, h_alg_indep_apply, sum_nonneg_3, h_nonneg_11⟩ | hC
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := H) ?_ ?_)
      · exact Finset.mem_filter.2 ⟨(bounded_degree_set_is_finite E).mem_toFinset.2 sum_nonneg_3, h_alg_indep_apply⟩
      · rw [MvPolynomial.aeval_map_algebraMap]
        exact h_nonneg_11
    · refine mul_eq_zero_of_left (hpU _ ?_) _
      exact (NumberField.finite_setOfPred_logHeight₁_le F C).mem_toFinset.2
        ((height_bound_via_place_estimates x (T l₀) b).trans hC)

theorem height_bound_implies_conclusion_main : height_bound_implies_conclusion := by
  intro G hG k _ _ V n hn hgt F _ _ _
  obtain ⟨h_poly_ideal, m, ω, hω, hreg⟩ := hgt
  obtain ⟨b, hb⟩ := V.relevant
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  obtain ⟨T, hT⟩ := transcendence_basis_exists_from_ideal V θ hb h_poly_ideal
  have : IsScalarTower ℚ k V.function_field_adjoin :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have a_mem_q : IsTranscendenceBasis ℚ fun l => ratio_map V θ hb (some (T l)) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hT
  obtain ⟨f, hf⟩ := exists_solution_from_valuation_conditions _ a_mem_q ω hω hreg
  have hgen := adjoin_range_eq_top_from_variety V hθ hb
  choose ga hga using fun o => transcendence_basis_element_bounded_dependence _ a_mem_q (ratio_map V θ hb o)
  choose product_at_index_definition hgf using fun i => element_bounded_rational_expression_from_full_adjoin (ratio_map V θ hb) hgen (f i)
  have h_bound_in_sphere : ∀ o, ga o ≤ ∑ o, ga o := fun o =>
    Finset.single_le_sum (f := ga) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have product_le_total_sum : ∀ i, product_at_index_definition i ≤ ∑ i, product_at_index_definition i := fun i =>
    Finset.single_le_sum (f := product_at_index_definition) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set g := V.M + m + ∑ o, ga o + ∑ i, product_at_index_definition i with hg
  have key := hG g k θ V b hb n m T f hθ (by omega) a_mem_q.1
    (fun o => evaluation_bound_monotone_kahler_differential_scheme_theory (by have := h_bound_in_sphere o; omega) (hga o))
    (fun i => coefficient_bound_monotone_kahler_differential_scheme_theory (by have := product_le_total_sum i; omega) (hgf i)) hf F
  refine main_height_bound_from_variety V θ hb hn T hT.1 F (G g)
    (G (g + finrank ℚ F) * (1 + Real.log |(NumberField.discr F : ℝ)|) * finrank ℚ F)
    fun x hx hxb => ?_
  rcases key x hx hxb with h | h
  · exact Or.inl h
  · right
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rwa [div_le_iff₀ hd] at h

end bounded_height_framework.V.extended_scheme_height_properties
