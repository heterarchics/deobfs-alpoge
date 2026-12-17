module
public import Proofs.bivariate_root_counting
public import Proofs.valuation_integral_closure
public import Proofs.integral_closure_transcendental
public import Proofs.separable_trace_derivative
public import Proofs.kaehler_differential_transcendental
public import Proofs.localization_at_prime
public import Proofs.rational_function_subring
public import Proofs.transcendental_polynomial_eval
public import Proofs.integral_valuation_subring
public import Proofs.kaehler_differential_valuation
public import Proofs.poly_matrix_degree_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace kahler_differential_main

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem derivation_preserves_adjoin_singleton (D : Derivation k K K) {τ : K} (hD : D τ = 1) {a : K}
    (ha : a ∈ Algebra.adjoin k ({τ} : Set K)) : D a ∈ Algebra.adjoin k ({τ} : Set K) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, hD]; exact Subalgebra.one_mem _
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

theorem derivation_polynomial_evaluation_formula (D : Derivation k K K) {τ : K} (hD : D τ = 1) (θ : K)
    (p : (Algebra.adjoin k ({τ} : Set K))[X]) :
    ∃ r ∈ Algebra.adjoin (Algebra.adjoin k ({τ} : Set K)) ({θ} : Set K),
      D (aeval θ p) = r + aeval θ (derivative p) * D θ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r₁, hr₁, h₁⟩ := hp
    obtain ⟨r₂, hr₂, h₂⟩ := hq
    refine ⟨r₁ + r₂, Subalgebra.add_mem _ hr₁ hr₂, ?_⟩
    rw [map_add, map_add, h₁, h₂, derivative_add, map_add]
    ring
  | monomial i a =>
    have ha : D (a : K) ∈ Algebra.adjoin k ({τ} : Set K) := derivation_preserves_adjoin_singleton D hD a.2
    refine ⟨θ ^ i * D (a : K), Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ θ) i)
      (Subalgebra.algebraMap_mem _ (⟨D (a : K), ha⟩ : Algebra.adjoin k ({τ} : Set K))), ?_⟩
    rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    change (a : K) * (i * (θ ^ (i - 1) * D θ)) + θ ^ i * D (a : K) = θ ^ i * D (a : K) + (a : K) * i * θ ^ (i - 1) * D θ
    ring


theorem integral_clearing_denominator_kahler_differential_main [CharZero k] {τ : K} (hτ : Transcendental k τ) [FiniteDimensional k⟮τ⟯ K]
    {O : ValuationSubring K} (hO : valuation_subring_contains_base k K O) (h_k_bound_2 : τ ∈ O) {x : K} (hx : x ∈ O) :
    ∃ d : K, IsIntegral (Algebra.adjoin k ({τ} : Set K)) d ∧
      IsIntegral (Algebra.adjoin k ({τ} : Set K)) (x * d) ∧ d ≠ 0 ∧ d⁻¹ ∈ O := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let A := Algebra.adjoin k ({τ} : Set K)
  have : IsPrincipalIdealRing A := integral_closure_module_basis.principal_ideal_ring_for_transcendental_adjoin hτ
  have : Algebra.IsSeparable k⟮τ⟯ K := Algebra.IsSeparable.of_integral _ _
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A k⟮τ⟯ K
  have : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension (A := A) k⟮τ⟯ K
  have h_param_scheme : ∀ c : C, (c : K) ∈ O := fun c ↦ (integral_closure_module_basis.integral_closure_char_t τ c).2 c.2 O hO h_k_bound_2
  let φ : C →+* O := (algebraMap C K).codRestrict O h_param_scheme
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hmem : ∀ c : C, c ∈ p ↔ O.valuation (c : K) < 1 := fun c ↦ O.valuation_lt_one_iff (φ c)
  have hunit : ∀ c : C, c ∉ p → (c : K) ≠ 0 ∧ (c : K)⁻¹ ∈ O := by
    intro c hc
    have boolean_component_weight : O.valuation (c : K) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (h_param_scheme c)) (not_lt.1 fun h ↦ hc ((hmem c).2 h))
    refine ⟨fun h ↦ by rw [h, map_zero] at boolean_component_weight; exact zero_ne_one boolean_component_weight, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, boolean_component_weight, inv_one]
  have key : ∀ c d : C, c ∉ p → x * c = d → ∃ d' : K, IsIntegral A d' ∧ IsIntegral A (x * d') ∧ d' ≠ 0 ∧
      d'⁻¹ ∈ O := fun c d hc h ↦ ⟨c, c.2, h ▸ d.2, (hunit c hc).1, (hunit c hc).2⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
  have corollary_Q : algebraMap C K b ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 (nonZeroDivisors.ne_zero hb)
  by_cases uniform_height_bound_for_large_k : b ∉ p
  · exact key b a uniform_height_bound_for_large_k (div_mul_cancel₀ _ corollary_Q)
  rw [not_not] at uniform_height_bound_for_large_k
  have hp : p ≠ ⊥ := fun h ↦ nonZeroDivisors.ne_zero hb (by rw [h] at uniform_height_bound_for_large_k; exact (Submodule.mem_bot _).1 uniform_height_bound_for_large_k)
  let circuit_decomposition_def := Localization.AtPrime p
  have : IsDiscreteValuationRing circuit_decomposition_def := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp circuit_decomposition_def
  have hinj : Function.Injective (algebraMap C circuit_decomposition_def) :=
    IsLocalization.injective circuit_decomposition_def p.primeCompl_le_nonZeroDivisors
  have h_sum_bound_9 := (ValuationRing.iff_dvd_total (R := circuit_decomposition_def)).1 inferInstance
  rcases h_sum_bound_9.total (algebraMap C circuit_decomposition_def a) (algebraMap C circuit_decomposition_def b) with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨c, d, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl r
    have hcd : b * d = a * c := hinj (by rw [map_mul, map_mul, hr, mul_assoc, IsLocalization.mk'_spec])
    have hxc : algebraMap C K a / algebraMap C K b * algebraMap C K c = algebraMap C K d := by
      rw [div_mul_eq_mul_div, div_eq_iff corollary_Q, ← map_mul, ← map_mul, ← hcd, mul_comm]
    by_cases hc : c ∈ p
    · refine absurd ((hmem d).2 ?_) d.2
      change O.valuation (algebraMap C K d) < 1
      rw [← hxc, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hx)) ((hmem c).1 hc)
    · exact key c d hc hxc
  · obtain ⟨c, d, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl r
    have hcd : a * d = b * c := hinj (by rw [map_mul, map_mul, hr, mul_assoc, IsLocalization.mk'_spec])
    refine key d c d.2 ?_
    rw [div_mul_eq_mul_div, div_eq_iff corollary_Q]
    change algebraMap C K a * algebraMap C K (d : C) = algebraMap C K c * algebraMap C K b
    rw [← map_mul, ← map_mul, hcd, mul_comm]

theorem kahler_differential_valuation_bound [CharZero k] {τ θ : K} (hτ : Transcendental k τ) [FiniteDimensional k⟮τ⟯ K]
    (hθ : IsIntegral (Algebra.adjoin k ({τ} : Set K)) θ)
    (hgen : IntermediateField.adjoin k⟮τ⟯ ({θ} : Set K) = ⊤) (l : Ω[K⁄k] →ₗ[K] K)
    (hl : l (KaehlerDifferential.D k K τ) = 1) {w : Ω[K⁄k]} (hw : w ∈ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler k K)
    {O : ValuationSubring K} (hO : valuation_subring_contains_base k K O) (h_k_bound_2 : τ ∈ O) :
    aeval θ (derivative (minpoly k⟮τ⟯ θ)) ^ 2 * l w ∈ O := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let A := Algebra.adjoin k ({τ} : Set K)
  have : IsPrincipalIdealRing A := integral_closure_module_basis.principal_ideal_ring_for_transcendental_adjoin hτ
  have : Algebra.IsSeparable k⟮τ⟯ K := Algebra.IsSeparable.of_integral _ _
  let D : Derivation k K K := l.compDer (KaehlerDifferential.D k K)
  have h_dual_deriv : D τ = 1 := hl
  have h_analytic_2 : ∀ u, l (KaehlerDifferential.D k K u) = D u := fun u ↦ rfl
  have hg : minpoly k⟮τ⟯ θ = (minpoly A θ).map (algebraMap A k⟮τ⟯) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' k⟮τ⟯ hθ
  have hδ : aeval θ (derivative (minpoly k⟮τ⟯ θ)) = aeval θ (derivative (minpoly A θ)) := by
    rw [hg, derivative_map, aeval_map_algebraMap]
  let R := Algebra.adjoin A ({θ} : Set K)
  have obtain_pair_3 : ∀ r ∈ R, IsIntegral A r := fun r hr ↦ adjoin_le_integralClosure hθ hr
  have h_iterated_derivations : aeval θ (derivative (minpoly A θ)) ∈ R := aeval_mem_adjoin_singleton A _
  set δ := aeval θ (derivative (minpoly A θ)) with h_det_eq_7
  have h_delta_bound_2 : δ * D θ ∈ R := by
    obtain ⟨r, hr, h⟩ := derivation_polynomial_evaluation_formula D h_dual_deriv θ (minpoly A θ)
    rw [minpoly.aeval, map_zero] at h
    have : δ * D θ = -r := by rw [h_det_eq_7]; linear_combination -h
    rw [this]
    exact R.neg_mem hr
  have coproduct_pair_prop : ∀ r ∈ R, δ * D r ∈ R := by
    intro r hr
    have hr₀ : r ∈ Algebra.adjoin A ({θ} : Set K) := hr
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr₀
    obtain ⟨q, rfl⟩ := hr₀
    obtain ⟨r', hr', h⟩ := derivation_polynomial_evaluation_formula D h_dual_deriv θ q
    change δ * D (aeval θ q) ∈ R
    rw [h, mul_add, mul_left_comm]
    exact R.add_mem (R.mul_mem h_iterated_derivations hr') (R.mul_mem (aeval_mem_adjoin_singleton A _) h_delta_bound_2)
  have delta_mul_integral : ∀ c, IsIntegral A c → δ * c ∈ R := by
    intro c hc
    have h := bounded_height_framework.height_bound_implications.equal_sums_powers_main.separable_trace_derivative_formula_conditional_valuation_agreement_relations_3 k⟮τ⟯ K θ hgen c
    rw [hδ] at h
    rw [h]
    refine Subalgebra.sum_mem _ fun i _ ↦ R.mul_mem ?_ (R.pow_mem (Algebra.self_mem_adjoin_singleton A θ) i)
    have hb : (minpolyDiv k⟮τ⟯ θ).coeff i ∈ R := by
      rw [← minpolyDiv_eq_of_isIntegrallyClosed k⟮τ⟯ hθ]
      exact coeff_minpolyDiv_mem_adjoin θ i
    have hint : IsIntegral A (Algebra.trace k⟮τ⟯ K (c * (minpolyDiv k⟮τ⟯ θ).coeff i)) :=
      Algebra.isIntegral_trace (hc.mul (obtain_pair_3 _ hb))
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← ha, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem R a
  have hsq : ∀ c, IsIntegral A c → IsIntegral A (δ ^ 2 * D c) := by
    intro c hc
    have h1 := coproduct_pair_prop _ (delta_mul_integral c hc)
    have h2 := coproduct_pair_prop _ h_iterated_derivations
    have : δ ^ 2 * D c = δ * D (δ * c) - δ * D δ * c := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [this]
    exact (obtain_pair_3 _ h1).sub ((obtain_pair_3 _ h2).mul hc)
  have h_is_integral : ∀ c, IsIntegral A c → c ∈ O := fun c hc ↦ (holds_valuation_transcendence_main k K τ c).2 hc O hO h_k_bound_2
  have h_shift_result_2 : ∀ x ∈ O, δ ^ 2 * D x ∈ O := by
    intro x hx
    obtain ⟨d, hd, hxd, moller_character_formula, h_derivation_vanishes⟩ := integral_clearing_denominator_kahler_differential_main hτ hO h_k_bound_2 hx
    have : δ ^ 2 * D x = (δ ^ 2 * D (x * d) - x * (δ ^ 2 * D d)) * d⁻¹ := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
    rw [this]
    exact mul_mem (sub_mem (h_is_integral _ (hsq _ hxd)) (mul_mem hx (h_is_integral _ (hsq _ hd)))) h_derivation_vanishes
  have h_w_bound_2 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw O) hO
  clear hw
  rw [hδ]
  induction h_w_bound_2 using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hω
    rw [map_smul, smul_eq_mul, h_analytic_2, mul_left_comm]
    exact mul_mem hc (h_shift_result_2 u hu)
  | zero => rw [map_zero, mul_zero]; exact zero_mem O
  | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_left_comm]
    exact mul_mem (hO a) hx

theorem kahler_differential_valuation_bound_intermediate [CharZero k] {τ θ : K} (hτ : Transcendental k τ) {E : IntermediateField k K}
    (hE : k⟮τ⟯ = E) [FiniteDimensional E K] (hθ : IsIntegral (Algebra.adjoin k ({τ} : Set K)) θ)
    (hgen : IntermediateField.adjoin E ({θ} : Set K) = ⊤) (l : Ω[K⁄k] →ₗ[K] K)
    (hl : l (KaehlerDifferential.D k K τ) = 1) {w : Ω[K⁄k]} (hw : w ∈ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler k K)
    {O : ValuationSubring K} (hO : valuation_subring_contains_base k K O) (h_k_bound_2 : τ ∈ O) :
    aeval θ (derivative (minpoly E θ)) ^ 2 * l w ∈ O := by
  subst hE
  exact kahler_differential_valuation_bound hτ hθ hgen l hl hw hO h_k_bound_2

theorem nonzero_fibonacci_coefficient [CharZero k] (hK : intermediate_field_condition k K) {τ : K} (hτ : Transcendental k τ) :
    ∃ l : Ω[K⁄k] →ₗ[K] K, l (KaehlerDifferential.D k K τ) = 1 ∧
      ∀ w, w = l w • KaehlerDifferential.D k K τ := by
  obtain ⟨kernel_nonzero, h_deformation⟩ := kaehler_differential_of_transcendental_is_nonzero k K hK τ hτ
  let b : Module.Basis Unit K Ω[K⁄k] := Module.Basis.mk (v := fun _ ↦ KaehlerDifferential.D k K τ)
    (linearIndependent_unique_iff.2 kernel_nonzero) (fun w _ ↦ by
      obtain ⟨s, rfl⟩ := h_deformation w
      exact Submodule.smul_mem _ s (Submodule.subset_span ⟨(), rfl⟩))
  have hb : b () = KaehlerDifferential.D k K τ := Module.Basis.mk_apply _ _ _
  refine ⟨b.coord (), ?_, fun w ↦ ?_⟩
  · rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  · conv_lhs => rw [transcendental_degree_one_fundamentals.basis_unit_repr b w]
    rw [hb, Module.Basis.coord_apply]

theorem finite_dimensional_from_embedding_condition {G : k[X][X]} {t y : K} (hM : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y) :
    FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem main_result_constructive {G : k[X][X]} {t y : K} (hC : valuation_height_bounds_4.heights_valuations_kahler.transcendental_extension_with_trivial_residues_heights_valuations_kahler k K)
    (hM : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y) : intermediate_field_condition k K where
  fg := by
    classical
    refine ⟨{t, y}, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact hM.adjoin_eq
  trdeg := transcendental_degree_one_fundamentals.transcendental_degree_one t hM.transcendental (finite_dimensional_from_embedding_condition hM)
  closed := fun x hx ↦ hC.2 x hx

theorem integral_element_from_bivariate_vanishing {τ y : K} (hτ : Transcendental k τ) (Q : k[X][X])
    (hQ : Q.eval₂ (aeval τ : k[X] →ₐ[k] K).toRingHom y = 0) :
    IsIntegral (Algebra.adjoin k ({τ} : Set K)) (aeval τ Q.leadingCoeff * y) := by
  let φ : k[X] →ₐ[k] Algebra.adjoin k ({τ} : Set K) := aeval ⟨τ, Algebra.self_mem_adjoin_singleton k τ⟩
  have hφ : ∀ p, (φ p : K) = aeval τ p := fun p ↦ aeval_subalgebra_coe p _ _
  have hinj : Function.Injective φ := fun p q h ↦
    transcendental_iff_injective.1 hτ (by rw [← hφ, ← hφ, h])
  have h := isIntegral_leadingCoeff_smul (Q.map φ.toRingHom) y (by
    rw [aeval_def, eval₂_map]
    convert hQ using 2
    exact RingHom.ext hφ)
  rw [leadingCoeff_map_of_injective hinj, Algebra.smul_def] at h
  rwa [show algebraMap _ K (φ.toRingHom Q.leadingCoeff) = aeval τ Q.leadingCoeff from hφ _] at h

theorem adjoin_nonzero_scalar_generates_top {E : IntermediateField k K} {e y : K} (he : e ∈ E) (he0 : e ≠ 0)
    (hy : IntermediateField.adjoin E ({y} : Set K) = ⊤) :
    IntermediateField.adjoin E ({e * y} : Set K) = ⊤ := by
  refine top_le_iff.1 (hy ▸ (IntermediateField.adjoin_simple_le_iff.2 ?_))
  have hinv : e⁻¹ ∈ IntermediateField.adjoin E ({e * y} : Set K) :=
    IntermediateField.algebraMap_mem _ (⟨e⁻¹, E.inv_mem he⟩ : E)
  have key := mul_mem hinv (IntermediateField.mem_adjoin_simple_self E (e * y))
  rwa [show e⁻¹ * (e * y) = y by field_simp] at key

theorem adjoin_k_t_y_is_top {G : k[X][X]} {t y : K} (hM : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y) :
    IntermediateField.adjoin k⟮t⟯ ({y} : Set K) = ⊤ := by
  apply IntermediateField.restrictScalars_injective k
  rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
  exact hM.adjoin_eq

theorem derivative_scale_roots_identity {E : Type} [Field E] [Algebra E K] (p : E[X]) (c : E) (x : K) :
    c • aeval (c • x) (derivative (p.scaleRoots c)) = c ^ p.natDegree • aeval x (derivative p) := by
  have h : (p.scaleRoots c).comp (C c * X) = C c ^ p.natDegree * p := by
    have := scaleRoots_eval₂_mul (p := p) (C : E →+* E[X]) X c
    rwa [eval₂_C_X] at this
  have h1 : C c * (derivative (p.scaleRoots c)).comp (C c * X) = C (c ^ p.natDegree) * derivative p := by
    have := congrArg derivative h
    rwa [derivative_comp, derivative_C_mul_X, ← C_pow, derivative_C_mul] at this
  have h2 := congrArg (aeval x) h1
  rw [map_mul, map_mul, aeval_C, aeval_C, aeval_comp, map_mul, aeval_C, aeval_X] at h2
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  exact h2

theorem reflect_eval_inverse {t : K} (height_of_finite_family_nonneg : t ≠ 0) {n : ℕ} {p : k[X]} (hp : p.natDegree ≤ n) :
    aeval t⁻¹ (reflect n p) = aeval t p / t ^ n := by
  let : Invertible t := invertibleOfNonzero height_of_finite_family_nonneg
  have h := eval₂_reflect_mul_pow (algebraMap k K) t n p hp
  rw [invOf_eq_inv] at h
  rw [aeval_def, aeval_def, eq_div_iff (pow_ne_zero _ height_of_finite_family_nonneg)]
  exact h

def reflect_bivariate (n : ℕ) (G : k[X][X]) : k[X][X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), C (reflect n (G.coeff i)) * X ^ i

theorem reflect_bivariate_eval_inverse {t y : K} (height_of_finite_family_nonneg : t ≠ 0) {n : ℕ} {G : k[X][X]}
    (hG : ∀ i, (G.coeff i).natDegree ≤ n) :
    (reflect_bivariate n G).eval₂ (aeval t⁻¹ : k[X] →ₐ[k] K).toRingHom y =
      G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y / t ^ n := by
  rw [reflect_bivariate, eval₂_finsetSum, G.eval₂_eq_sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_X_pow]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [reflect_eval_inverse height_of_finite_family_nonneg (hG i)]
  ring

theorem reflect_bivariate_leading_coeff {n : ℕ} {G : k[X][X]} (h_min_spec : G ≠ 0) :
    (reflect_bivariate n G).leadingCoeff = reflect n G.leadingCoeff := by
  have hcoeff : (reflect_bivariate n G).coeff G.natDegree = reflect n G.leadingCoeff := by
    rw [reflect_bivariate, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    simp only [Finset.sum_ite_eq, Finset.self_mem_range_succ, ↓reduceIte]
    rfl
  have kernel_nonzero : reflect n G.leadingCoeff ≠ 0 := by
    rw [Ne, reflect_eq_zero_iff]
    exact leadingCoeff_ne_zero.2 h_min_spec
  have total_coeff_degree : (reflect_bivariate n G).natDegree ≤ G.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero total_coeff_degree (hcoeff ▸ kernel_nonzero), hcoeff]

end kahler_differential_main

open kahler_differential_main in
theorem main_theorem_assembly_valuation_transcendence_main : kahler_differential_main := by
  intro n
  refine ⟨n * (2 * n ^ 2 + 1), ?_⟩
  intro F K _ _ _ _ G t y hC hM total_coeff_degree
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have ht : Transcendental F t := hM.transcendental
  have : FiniteDimensional F⟮t⟯ K := finite_dimensional_from_embedding_condition hM
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  have hK : intermediate_field_condition F K := main_result_constructive hC hM
  have height_of_finite_family_nonneg : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have h_injective_2 := transcendental_iff_injective.1 ht
  have h_min_spec : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have lead_coeff_ne_zero : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_min_spec
  have hmem : ∀ p : F[X], aeval t p ∈ F⟮t⟯ := fun p ↦
    IntermediateField.algebra_adjoin_le_adjoin F _ (Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := p))
  have leading_coeff_ne_zero : aeval t G.leadingCoeff ≠ 0 := fun h ↦ lead_coeff_ne_zero (h_injective_2 (h.trans (map_zero _).symm))
  set z := aeval t G.leadingCoeff * y with hz
  have hzint : IsIntegral (Algebra.adjoin F ({t} : Set K)) z := integral_element_from_bivariate_vanishing ht G hM.root
  have hgen : IntermediateField.adjoin F⟮t⟯ ({z} : Set K) = ⊤ :=
    adjoin_nonzero_scalar_generates_top (hmem _) leading_coeff_ne_zero (adjoin_k_t_y_is_top hM)
  set δ := aeval z (derivative (minpoly F⟮t⟯ z)) with hδ
  have h_delta_nonneg : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F⟮t⟯ z).aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ z)
  have total_degree_le_g : (minpoly F⟮t⟯ z).natDegree = G.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z), hgen,
      IntermediateField.finrank_top', hM.natDegree_eq]
  obtain ⟨lt, h_valuation_bound_6, hlt⟩ := nonzero_fibonacci_coefficient hK ht
  have finite_dim_alg_closure : ∀ w ∈ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler F K, δ ^ 2 * lt w ∈ elements_in_all_valuation_rings_containing_t F K t :=
    fun w hw O hO t_in_o ↦ kahler_differential_valuation_bound ht hzint hgen lt h_valuation_bound_6 hw hO t_in_o
  have hu : Transcendental F t⁻¹ := fun h ↦ ht (by simpa using h.inv)
  have heq : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self F t)))
    (IntermediateField.adjoin_simple_le_iff.2
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹)))
  have : FiniteDimensional F⟮t⁻¹⟯ K := by rw [heq]; infer_instance
  obtain ⟨lie_subalgebra_from_embedding, h_exp_bounds, -⟩ := nonzero_fibonacci_coefficient hK hu
  have h_diff_det_2 : lie_subalgebra_from_embedding (KaehlerDifferential.D F K t) = -t ^ 2 := by
    have h0 : (0 : Ω[K⁄F]) = t • KaehlerDifferential.D F K t⁻¹ + t⁻¹ • KaehlerDifferential.D F K t := by
      rw [← Derivation.leibniz, mul_inv_cancel₀ height_of_finite_family_nonneg, Derivation.map_one_eq_zero]
    have h1 := congrArg lie_subalgebra_from_embedding h0
    rw [map_zero, map_add, map_smul, map_smul, h_exp_bounds, smul_eq_mul, smul_eq_mul] at h1
    have h2 : t⁻¹ * lie_subalgebra_from_embedding (KaehlerDifferential.D F K t) = -t := by linear_combination -h1
    calc lie_subalgebra_from_embedding (KaehlerDifferential.D F K t) = t * (t⁻¹ * lie_subalgebra_from_embedding (KaehlerDifferential.D F K t)) := by field_simp
      _ = -t ^ 2 := by rw [h2]; ring
  have hlu : ∀ w, lie_subalgebra_from_embedding w = -t ^ 2 * lt w := by
    intro w
    conv_lhs => rw [hlt w]
    rw [map_smul, h_diff_det_2, smul_eq_mul, mul_comm]
  have h_c0 : IntermediateField.AdjoinSimple.gen F t ≠ 0 := fun h ↦
    height_of_finite_family_nonneg (by simpa using congrArg ((↑) : F⟮t⟯ → K) h)
  set c : F⟮t⟯ := (IntermediateField.AdjoinSimple.gen F t ^ n)⁻¹ with hc
  have h_alg_map_in_e : (c : K) = (t ^ n)⁻¹ := by simp [c]
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ h_c0)
  set θ := c • z with hθ
  have h_bounded_alg_dep : θ = (t ^ n)⁻¹ * z := by rw [hθ, Algebra.smul_def, ← h_alg_map_in_e]; rfl
  have h_y_prop : IsIntegral (Algebra.adjoin F ({t⁻¹} : Set K)) θ := by
    have h := integral_element_from_bivariate_vanishing hu (reflect_bivariate n G)
      (by rw [reflect_bivariate_eval_inverse height_of_finite_family_nonneg total_coeff_degree.2, hM.root, zero_div])
    rw [reflect_bivariate_leading_coeff h_min_spec, reflect_eval_inverse (p := G.leadingCoeff) height_of_finite_family_nonneg (total_coeff_degree.2 G.natDegree)] at h
    rw [h_bounded_alg_dep, hz]
    convert h using 1
    field_simp
  have adjoin_theta_eq_top : IntermediateField.adjoin F⟮t⟯ ({θ} : Set K) = ⊤ := by
    rw [h_bounded_alg_dep]
    exact adjoin_nonzero_scalar_generates_top (inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F t) n))
      (inv_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg)) hgen
  set δ' := aeval θ (derivative (minpoly F⟮t⟯ θ)) with h_delta_prime_bound
  have hrel : δ = (t ^ n) ^ (G.natDegree - 1) * δ' := by
    have h1 : minpoly F⟮t⟯ θ = (minpoly F⟮t⟯ z).scaleRoots c :=
      IsIntegrallyClosed.minpoly_smul hc0 (Algebra.IsIntegral.isIntegral z)
    have h2 := derivative_scale_roots_identity (minpoly F⟮t⟯ z) c z
    rw [← h1, total_degree_le_g] at h2
    simp only [Algebra.smul_def, map_pow] at h2
    change (c : K) * δ' = (c : K) ^ G.natDegree * δ at h2
    rw [h_alg_map_in_e] at h2
    obtain ⟨e, he⟩ : ∃ e, G.natDegree = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hM.natDegree_pos).symm⟩
    rw [he, pow_succ] at h2
    rw [he, Nat.add_sub_cancel]
    have hT : t ^ n ≠ 0 := pow_ne_zero _ height_of_finite_family_nonneg
    have h3 : δ' = ((t ^ n)⁻¹) ^ e * δ := mul_left_cancel₀ (inv_ne_zero hT) (by rw [h2]; ring)
    rw [h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT, one_pow, one_mul]
  set M := 2 * n ^ 2 with hM2
  have hinf : ∀ w ∈ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler F K, δ ^ 2 * lt w * (t ^ M)⁻¹ ∈ elements_in_all_valuation_rings_not_containing_t F K t := by
    intro w hw O hO t_in_o
    have valuation_inv_mem : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left t_in_o
    have h := kahler_differential_valuation_bound_intermediate hu heq h_y_prop adjoin_theta_eq_top lie_subalgebra_from_embedding h_exp_bounds hw hO valuation_inv_mem
    have hle : 2 * n * (G.natDegree - 1) ≤ M := by
      calc 2 * n * (G.natDegree - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by have := total_coeff_degree.1; omega)
        _ = M := by rw [hM2]; ring
    obtain ⟨j, hj⟩ : ∃ j, 2 * n * (G.natDegree - 1) + j = M + 2 := ⟨M + 2 - 2 * n * (G.natDegree - 1), by omega⟩
    have house_pow_le_pow_house : t ^ M * t ^ 2 = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j := by
      rw [← pow_add, ← hj, pow_add, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have hinv : ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹ = t ^ 2 * (t ^ j)⁻¹ := by
      calc ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹
          = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by field_simp
        _ = t ^ M * t ^ 2 * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by rw [house_pow_le_pow_house]
        _ = t ^ 2 * (t ^ j)⁻¹ := by field_simp
    have key : δ ^ 2 * lt w * (t ^ M)⁻¹ = δ' ^ 2 * lie_subalgebra_from_embedding w * -(t⁻¹ ^ j) := by
      rw [hlu, hrel, inv_pow]
      calc ((t ^ n) ^ (G.natDegree - 1) * δ') ^ 2 * lt w * (t ^ M)⁻¹
          = δ' ^ 2 * lt w * (((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹) := by ring
        _ = δ' ^ 2 * (-t ^ 2 * lt w) * -(t ^ j)⁻¹ := by rw [hinv]; ring
    rw [key]
    exact mul_mem h (neg_mem (pow_mem valuation_inv_mem j))
  obtain ⟨m₁, e, he1, e2_intertwining, h_ratio_bound_2⟩ := module_inst_valuation_transcendence_main_3 F K hK t ht
  obtain ⟨m₂, f, hf1, hf2, degree_bound_result⟩ := fraction_ring_module_basis_valuation_transcendence_main_3 F K hK t ht
  have hm₁ : Module.finrank F⟮t⟯ K = m₁ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he1 e2_intertwining.ge), Fintype.card_fin]
  have hm₂ : Module.finrank F⟮t⟯ K = m₂ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hf1 hf2.ge), Fintype.card_fin]
  obtain rfl : m₂ = m₁ := hm₂.symm.trans hm₁
  obtain ⟨ω, d, h_main_bound⟩ := kt_module_instance namespace_instantiation_valuation_transcendence_main F K hK t ht m₂ e f he1 e2_intertwining h_ratio_bound_2 hf1 hf2 degree_bound_result
  obtain ⟨ω', d', l₀, hnb⟩ := existence_special_element_with_exponents integral_closure_property_implies_opaque F K hK t ht m₂ ω d h_main_bound
  let b : Module.Basis (Fin m₂) F⟮t⟯ K := Module.Basis.mk hnb.indep hnb.span.ge
  have hb : ∀ l, b l = ω' l := fun l ↦ Module.Basis.mk_apply _ _ _
  have hd' : ∀ l, 0 ≤ d' l := fun l ↦ by
    by_cases h : l = l₀
    · rw [h, hnb.zero]
    · exact (hnb.pos l h).le
  set g := IntermediateField.AdjoinSimple.gen F t with hg
  have h_le_add : (g : K) = t := IntermediateField.AdjoinSimple.coe_gen F t
  have hcoe : ∀ q : F[X], ((aeval g q : F⟮t⟯) : K) = aeval t q := fun q ↦ by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply, IntermediateField.algebraMap_apply, h_le_add]
  have hypothesis_name : ∀ x ∈ elements_in_all_valuation_rings_containing_t F K t, x * (t ^ M)⁻¹ ∈ elements_in_all_valuation_rings_not_containing_t F K t →
      ∀ l, ∃ q ∈ Polynomial.degreeLT F (M + 1), aeval g q = b.repr x l := by
    intro x hx hx' l
    obtain ⟨p, hp⟩ := (hnb.fin x).1 hx
    obtain ⟨a, b', corollary_Q, hab, h_main_6⟩ := (hnb.inf _).1 hx'
    have h_z_pow_eq : ∀ l, t ^ (-d' l) = (t ^ (d' l).toNat)⁻¹ := fun l ↦ by
      rw [zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (hd' l)]
    simp only [h_z_pow_eq] at h_main_6
    have h_divisibility_3 : b.repr x l = aeval g (p l) := by
      have : x = ∑ l, aeval g (p l) • b l := by
        rw [hp]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hb, Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe]
      rw [this, b.repr_sum_self]
    have hsum : ∑ l, (aeval g (p l) * (g ^ M)⁻¹ - aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) •
        ω' l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have e1 : ∑ l, (aeval g (p l) * (g ^ M)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [hp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, h_le_add]
        ring
      have e2 : ∑ l, (aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [h_main_6]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hcoe, h_le_add]
        ring
      rw [e1, e2]
    have co_intertwining := congrArg ((↑) : F⟮t⟯ → K) (Fintype.linearIndependent_iff.1 hnb.indep _ hsum l)
    push_cast at co_intertwining
    rw [hcoe, hcoe, hcoe, h_le_add] at co_intertwining
    have hbt : aeval t (b' l) ≠ 0 := fun h ↦ corollary_Q l (h_injective_2 (h.trans (map_zero _).symm))
    have coefficients_realizable_as_mvpolynomials : p l * b' l * X ^ (d' l).toNat = a l * X ^ M := by
      apply h_injective_2
      simp only [map_mul, map_pow, aeval_X]
      field_simp at co_intertwining
      linear_combination co_intertwining
    suffices hle : (p l).natDegree ≤ M from ⟨p l, Polynomial.mem_degreeLT.2 ((degree_le_natDegree).trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le hle)), h_divisibility_3.symm⟩
    by_cases hp0 : p l = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    have ha0 : a l ≠ 0 := by
      rintro h
      rw [h, zero_mul] at coefficients_realizable_as_mvpolynomials
      exact mul_ne_zero (mul_ne_zero hp0 (corollary_Q l)) (pow_ne_zero _ X_ne_zero) coefficients_realizable_as_mvpolynomials
    have h1 := congrArg natDegree coefficients_realizable_as_mvpolynomials
    rw [natDegree_mul (mul_ne_zero hp0 (corollary_Q l)) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 (corollary_Q l),
      natDegree_mul ha0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_X_pow] at h1
    have := hab l
    omega
  have : Module.Finite F (Polynomial.degreeLT F (M + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (M + 1)).symm
  let V : Submodule F (Fin m₂ → F⟮t⟯) := LinearMap.range (LinearMap.pi fun l : Fin m₂ ↦
    ((aeval g).toLinearMap.comp (Polynomial.degreeLT F (M + 1)).subtype).comp (LinearMap.proj l))
  have fiber_value_set_finite : Module.finrank F V ≤ m₂ * (M + 1) := by
    refine (LinearMap.finrank_range_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F (M + 1)).finrank_eq, Module.finrank_fin_fun]
  let Ψ : Ω[K⁄F] →ₗ[F] (Fin m₂ → F⟮t⟯) :=
    { toFun := fun w l ↦ b.repr (δ ^ 2 * lt w) l
      map_add' := fun w w' ↦ by funext l; simp [mul_add]
      map_smul' := fun r w ↦ by
        funext l
        simp only [LinearMap.map_smul_of_tower, RingHom.id_apply, Pi.smul_apply, mul_smul_comm]
        rw [← algebraMap_smul (A := F⟮t⟯) r (δ ^ 2 * lt w), map_smul, Finsupp.smul_apply, algebraMap_smul] }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : b.repr (δ ^ 2 * lt w) = 0 := Finsupp.ext fun l ↦ congrFun hw l
    rw [LinearEquiv.map_eq_zero_iff, mul_eq_zero] at h1
    rw [hlt w, h1.resolve_left (pow_ne_zero _ h_delta_nonneg), zero_smul]
  have hrange : ∀ w ∈ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler F K, Ψ w ∈ V := by
    intro w hw
    choose q hq hq' using hypothesis_name _ (finite_dim_alg_closure w hw) (hinf w hw)
    exact ⟨fun l ↦ ⟨q l, hq l⟩, funext fun l ↦ hq' l⟩
  let Φ : valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler F K →ₗ[F] V :=
    (Ψ.domRestrict _).codRestrict V fun w ↦ hrange w w.2
  have hΦ : Function.Injective Φ := fun w w' h ↦ Subtype.ext (hΨ (congrArg Subtype.val h))
  calc valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank F K = Module.finrank F (valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler F K) := rfl
    _ ≤ Module.finrank F V := LinearMap.finrank_le_finrank_of_injective hΦ
    _ ≤ m₂ * (M + 1) := fiber_value_set_finite
    _ ≤ n * (2 * n ^ 2 + 1) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [← hm₁, ← hM.natDegree_eq]
      exact total_coeff_degree.1

end bounded_height_framework.valuation_transcendence_main
