import Proofs.valuation_discriminant_transcendence
import Proofs.valuation_ring_filtration

noncomputable section

namespace bounded_height_framework.valuation_transcendence

open Polynomial IntermediateField Module V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds valuation_derivation_framework valuation_derivation_framework.valuation_ring_filtration

section derivation_extension_lattice_reduction
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem integral_element_in_valuation_subring_valuation_transcendence (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K} (hx : IsIntegral k x) :
    x ∈ O := by
  have := integral_root_leading_coeff_in_ring O (p := (minpoly k x).map (algebraMap k K)) (x := x) (fun j => by rw [coeff_map]; exact hO _)
    (by rw [eval_map_algebraMap, minpoly.aeval])
  rwa [((minpoly.monic hx).map _).leadingCoeff, one_mul] at this

theorem valuation_subring_nonempty_alg_closed [IsAlgClosed k] (h : valuation_derivation_framework.transcendental_extension_class_derivation_conductor_valuation k K) : (valuation_derivation_framework.morphism_group k K).Nonempty := by
  obtain ⟨t, ht, -⟩ := h.1
  obtain ⟨O, hO, h_flat_case_cond⟩ : ∃ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) ∧ t ∉ O := by
    by_contra! all
    obtain ⟨c, rfl⟩ := integral_closure_trivial h t all
    exact ht (isAlgebraic_algebraMap c)
  refine ⟨O, hO, fun y hy => ?_⟩
  by_contra! ge
  have one : ∀ c, O.valuation (y - algebraMap k K c) = 1 := fun c =>
    le_antisymm ((O.valuation_le_one_iff _).2 (sub_mem hy (hO c))) (ge c)
  have := transcendental_implies_finite_dimensional_valuation_ring_filtration h y fun alg => by
    obtain ⟨c, rfl⟩ := h.2 y alg
    simpa using one c
  refine h_flat_case_cond (integral_element_in_valuation_subring_valuation_transcendence (k := k⟮y⟯) O (fun c => ?_) (Algebra.IsIntegral.isIntegral t))
  obtain ⟨r, s, e⟩ := (mem_adjoin_simple_iff k _).1 c.2
  rw [IntermediateField.algebraMap_apply, e]
  by_cases hs : s = 0
  · simp [hs]
  have unit : O.valuation (aeval y s) = 1 := by
    rw [(IsAlgClosed.splits s).eq_prod_roots, map_mul, map_mul, aeval_C,
      valuation_of_base_field_element O hO (leadingCoeff_ne_zero.2 hs), one_mul, map_multiset_prod, map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    refine Multiset.prod_eq_one fun _ h => ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
    simpa using one a
  rw [← O.valuation_le_one_iff, map_div₀, unit, div_one, O.valuation_le_one_iff]
  exact aeval_in_valuation_ring O hO hy r

theorem implies_integral_eq {t u : K} (ht : Transcendental k t) (hu : IsIntegral k⟮t⟯ u) : ∃ G : k[X][X], G ≠ 0 ∧
    G.natDegree = (minpoly k⟮t⟯ u).natDegree ∧ G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom u = 0 := by
  obtain ⟨d, hd, h⟩ := common_denominator_for_finite_family_valuation_ring_filtration t fun i : (minpoly k⟮t⟯ u).support => (minpoly k⟮t⟯ u).coeff i
  obtain ⟨G, hG⟩ := (mem_lifts (f := (aeval t : k[X] →ₐ[k] K).toRingHom)
    ((minpoly k⟮t⟯ u).map (algebraMap _ K) * C (aeval t d))).1 ((lifts_iff_coeff_lifts _).2 fun j => by
      rw [coeff_mul_C, coeff_map]
      by_cases hj : j ∈ (minpoly k⟮t⟯ u).support
      · exact h ⟨j, hj⟩
      · exact ⟨0, by simp [notMem_support_iff.1 hj]⟩)
  refine ⟨G, ?_, ?_, ?_⟩
  · rintro rfl
    exact mul_ne_zero ((minpoly.monic hu).map _).ne_zero (C_ne_zero.2 hd) (by rw [← hG, Polynomial.map_zero])
  · rw [← natDegree_map_eq_of_injective (f := (aeval t : k[X] →ₐ[k] K).toRingHom) (transcendental_iff_injective.1 ht),
      hG, natDegree_mul_C hd, natDegree_map]
  · rw [eval₂_eq_eval_map, hG, eval_mul, eval_map_algebraMap, minpoly.aeval, zero_mul]

theorem alg_indep_root_poly {t φ : K} {δ : ℕ} (L : IntermediateField k K) (hL : L = k⟮t⟯) (ht : Transcendental k t)
    (hφ : Transcendental k φ) (int : IsIntegral L φ) (deg : (minpoly L φ).natDegree ≤ δ) :
    ∃ p : K[X], p ≠ 0 ∧ p.eval t = 0 ∧ ∀ j, ∃ r : k[X], r.natDegree ≤ δ ∧ p.coeff j = aeval φ r := by
  subst hL
  obtain ⟨G, G₀, hG, root⟩ := implies_integral_eq ht int
  have lt : G.natDegree < δ + 1 := by omega
  have co : ∀ j, (∑ i ∈ Finset.range (δ + 1), (G.coeff i).map (algebraMap k K) * C (φ ^ i)).coeff j =
      aeval φ (∑ i ∈ Finset.range (δ + 1), monomial i ((G.coeff i).coeff j)) := fun j => by
    simp only [finsetSum_coeff, coeff_mul_C, coeff_map, map_sum, aeval_monomial]
  refine ⟨_, fun h => leadingCoeff_ne_zero.2 G₀ (Polynomial.ext fun j => ?_), ?_, fun j =>
    ⟨_, natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.1 hi)), co j⟩⟩
  · have := congrArg (coeff · G.natDegree) (transcendental_iff.1 hφ _ ((co j).symm.trans (by rw [h, coeff_zero])))
    simpa [coeff_monomial, Nat.le_of_lt_succ lt] using this
  · rw [← root, eval₂_eq_sum_range' _ lt]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap]
    rfl

end derivation_extension_lattice_reduction

def kaehler_differential_generators : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [Field K] [Algebra k K]
  (ι : Type) [Fintype ι] (x : ι → K) (i : ι) (ρ : MvPolynomial ι ℤ), transcendental_extension_class_derivation_conductor_valuation k K → Transcendental k (x i) →
  MvPolynomial.aeval x ρ ≠ 0 → (∀ (F : Type) [Field F] [NumberField F],
    {z : ι → F | val_in_adjoin x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Finite) →
  ∃ (D : Derivation k K K) (s₁ s₂ : K), D (x i) = 1 ∧ s₁ • KaehlerDifferential.D k K (x i) ∈ kaehler_differential_submodule_heights_valuations_kahler k K ∧
    s₂ • KaehlerDifferential.D k K (x i) ∈ kaehler_differential_submodule_heights_valuations_kahler k K ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ ∀ c : k, s₁ ≠ algebraMap k K c * s₂

variable {M : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M) [Unique (Fin X.n)]

theorem geodesic_point_bound (two : kaehler_differential_generators) {ρ : MvPolynomial (Fin (M + 1)) ℤ} (hρ : MvPolynomial.aeval X.x ρ ≠ 0)
    (fin : ∀ (F : Type) [Field F] [NumberField F],
      {z : Fin (M + 1) → F | val_in_adjoin X.x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Finite) :
    ∃ s φ : X.K, s ≠ 0 ∧ Transcendental ℚ φ ∧ integrality_condition_valuation_transcendence X 1 s ∧ integrality_condition_valuation_transcendence X 1 (φ * s) := by
  let k := algebraicClosure ℚ X.K
  have make_tuple : IsTranscendenceBasis k (X.x ∘ X.T) := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).1 X.basis
  have ht : Transcendental k (X.x (X.T default)) := algebraicIndependent_unique_type_iff.1 make_tuple.1
  have alg := make_tuple.isAlgebraic_field
  rw [Set.range_unique] at alg
  have fd := finiteDimensional_adjoin (S := Set.range X.x) fun y _ => (alg.isAlgebraic y).isIntegral
  rw [adjoin_eq_top_of_adjoin_eq_top ℚ X.top] at fd
  have hC : transcendental_extension_class_derivation_conductor_valuation k X.K := ⟨⟨(X.x ∘ X.T) default, ht, topEquiv.toLinearEquiv.finiteDimensional⟩,
    fun y hy => ⟨⟨y, mem_algebraicClosure_iff.2 (hy.restrictScalars ℚ)⟩, rfl⟩⟩
  obtain ⟨D, s₁, s₂, D₁, r₁, r₂, n₁, n₂, ne⟩ := two k X.K _ X.x _ ρ hC ht hρ fin
  have hD : ∀ u, X.D default u = D u := by
    have e := X.D.sum_repr (D.restrictScalars ℚ)
    rw [Fintype.sum_unique] at e
    have one := DFunLike.congr_fun e (X.x (X.T default))
    rw [Derivation.smul_apply, X.dual, ite_eq_left rfl, smul_eq_mul, mul_one, Derivation.restrictScalars_apply,
      D₁] at one
    rw [one, one_smul] at e
    exact DFunLike.congr_fun e
  have reg : ∀ s, s ≠ 0 → s • KaehlerDifferential.D k X.K (X.x (X.T default)) ∈ kaehler_differential_submodule_heights_valuations_kahler k X.K →
      integrality_condition_valuation_transcendence X 1 s := fun s s₀ hs O hO => by
    have valuation_bound_8 : ∀ c : k, algebraMap k X.K c ∈ O := fun c => integral_element_in_valuation_subring_valuation_transcendence O hO.1 c.2
    have key : ∀ ω ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k X.K u},
        ∃ u ∈ O, ∃ c ∈ O, D.liftKaehlerDifferential ω = c * D u := fun ω hω => by
      induction hω using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨c, hc, u, hu, rfl⟩ := hr
        exact ⟨u, hu, c, hc, by simp⟩
      | zero => exact ⟨0, zero_mem O, 0, zero_mem O, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨u, hu, c, hc, e⟩ := ha
        obtain ⟨u', hu', c', hc', e'⟩ := hb
        rcases le_total (O.valuation (D u)) (O.valuation (D u')) with l | l <;>
          obtain ⟨w, hw⟩ := (O.valuation_le_iff _ _).1 l
        · exact ⟨u', hu', _, add_mem (mul_mem hc w.2) hc', by rw [map_add, e, e', ← hw]; ring⟩
        · exact ⟨u, hu, _, add_mem hc (mul_mem hc' w.2), by rw [map_add, e, e', ← hw]; ring⟩
      | smul a b _ hb =>
        obtain ⟨u, hu, c, hc, e⟩ := hb
        exact ⟨u, hu, _, mul_mem (valuation_bound_8 a) hc, by rw [LinearMap.map_smul_of_tower, e, Algebra.smul_def, mul_assoc]⟩
    obtain ⟨u, hu, c, hc, e⟩ := key _ ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hs O) valuation_bound_8)
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, D₁, smul_eq_mul, mul_one] at e
    have jac : det_ratio_def X (fun _ => u) = D u := (Matrix.det_unique _).trans (hD u)
    have u₀ : D u ≠ 0 := right_ne_zero_of_mul (e ▸ s₀)
    exact ⟨fun _ => u, fun _ => hu, jac ▸ u₀, by rwa [jac, pow_one, e, mul_div_cancel_right₀ _ u₀]⟩
  exact ⟨s₂, s₁ / s₂, n₂, fun a => ne ⟨_, mem_algebraicClosure_iff.2 a⟩ (div_mul_cancel₀ s₁ n₂).symm, reg _ n₂ r₂,
    by rw [div_mul_cancel₀ s₁ n₂]; exact reg _ n₁ r₁⟩

theorem growth_bound_from_valuation_data {G : ℕ → ℕ} (law : size_bound_class.aeval_ring_hom_localization G) {g : ℕ} (hM : M + 1 ≤ g) (hX : X.size_bound_class g) {s φ : X.K}
    (hs : s ≠ 0) (hφ : Transcendental ℚ φ) (h : integrality_condition_valuation_transcendence X 1 s) (h' : integrality_condition_valuation_transcendence X 1 (φ * s)) : growth_param_conditions X ((M + 1) * G g) := by
  refine valuation_scaled_existence fun b => ?_
  by_cases hb : IsAlgebraic ℚ (X.x b)
  · exact valuation_algebraic_element_approximation hs h h' ((minpoly.monic hb.isIntegral).map (algebraMap ℚ X.K)).ne_zero
      (by rw [eval_map_algebraMap, minpoly.aeval]) fun j => ⟨C _, by simp, by rw [coeff_map, aeval_C]⟩
  have alg := ((algebraicIndependent_unique_type_iff (x := fun _ : Fin X.n => X.x b)).2
    hb).isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.ge |>.isAlgebraic_field
  have hn : Fintype.card (Fin X.n) ≤ g := (Fintype.card_fin _).trans_le (X.pair_size_bound.trans hM)
  obtain ⟨ϑ, -, -, a, deg, mem⟩ := law X.cone_mk g _ _ (fun _ : Fin X.n => X.x b) X.x ⟨hn, hn, fun _ => hX b⟩
    ⟨hn, (Fintype.card_fin _).trans_le hM, hX⟩ fun l => alg.isAlgebraic _
  have top := top_unique ((adjoin_eq_top_of_adjoin_eq_top ℚ X.top).ge.trans
    (adjoin_le_iff.2 (Set.range_subset_iff.2 mem)))
  have fd := adjoin.finiteDimensional a.isIntegral
  rw [← adjoin.finrank a.isIntegral, top, finrank_top'] at deg
  rw [top] at fd
  have := (topEquiv (F := gen fun _ : Fin X.n => X.x b) (E := X.K)).toLinearEquiv.finiteDimensional
  obtain ⟨p, p₀, root, co⟩ := alg_indep_root_poly _ (by rw [Set.range_const]) hb hφ (alg.isAlgebraic φ).isIntegral
    ((minpoly.natDegree_le φ).trans deg)
  exact valuation_algebraic_element_approximation hs h h' p₀ root co

end bounded_height_framework.valuation_transcendence
