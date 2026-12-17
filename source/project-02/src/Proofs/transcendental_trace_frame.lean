import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped Classical

namespace transcendental_trace_and_frame

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem alg_closed_algebraic_in_k [IsAlgClosed k] {y : K} (h : IsAlgebraic k y) :
    ∃ c : k, algebraMap k K c = y := by
  have hi : IsIntegral k y := h.isIntegral
  have h1 : (minpoly k y).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
    rw [degree_eq_natDegree (minpoly.ne_zero hi)] at this
    exact_mod_cast this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩

theorem frame_gen_not_algebra_map (X : Frame k K) (c : k) : X.x ≠ algebraMap k K c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem not_in_image_implies_transcendental_valuation_ring_transcendence [alg_closed_char_zero_with_transcendental_ext k K] {y : K} (h : ∀ c : k, y ≠ algebraMap k K c) :
    Transcendental k y := by
  have := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := k) (F := K)
  intro ha
  obtain ⟨c, hc⟩ := alg_closed_algebraic_in_k ha
  exact h c hc.symm

theorem aeval_adjoin_gen_eq (y : K) (p : k[X]) : ((aeval (AdjoinSimple.gen k y) p : k⟮y⟯) : K) = aeval y p :=
  (aeval_algHom_apply k⟮y⟯.val (AdjoinSimple.gen k y) p).symm

theorem trace_is_polynomial_in_transcendental_transcendental_trace_and_frame {y : K} (hy : Transcendental k y) [FiniteDimensional k⟮y⟯ K] {ψ : K}
    (hψ : ψ ∈ integralClosure (Algebra.adjoin k {y}) K) :
    ∃ p : k[X], aeval (AdjoinSimple.gen k y) p = Algebra.trace k⟮y⟯ K ψ := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have : IsIntegrallyClosed (Algebra.adjoin k {y}) :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental k y hy).toRingEquiv
  have hi : IsIntegral (Algebra.adjoin k {y}) (Algebra.trace k⟮y⟯ K ψ) :=
    Algebra.isIntegral_trace hψ
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hmem : (a : K) ∈ (aeval y : k[X] →ₐ[k] K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact a.2
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, Subtype.ext ?_⟩
  rw [aeval_adjoin_gen_eq, ← ha]
  exact hp

theorem trace_well_defined_on_intermediate_field_transcendental_trace_and_frame {L L' : IntermediateField k K} (h : L = L') (a : K) :
    ((Algebra.trace L K a : L) : K) = ((Algebra.trace L' K a : L') : K) := by
  subst h
  rfl

theorem degree_bound_from_inverse_evaluation {y : K} (hy : Transcendental k y) {p q : k[X]} {m : ℕ}
    (h : aeval y p * y⁻¹ ^ m = aeval y⁻¹ q) : p.natDegree ≤ m := by
  have hy0 : y ≠ 0 := fun h0 => hy (by rw [h0]; exact isAlgebraic_zero)
  let _ : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy0)
  have hr := eval₂_reflect_mul_pow (algebraMap k K) y⁻¹ q.natDegree q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have coefficients_realizable_as_mvpolynomials : p * X ^ q.natDegree = reflect q.natDegree q * X ^ m := by
    apply transcendental_iff_injective.mp hy
    simp only [map_mul, map_pow, aeval_X] at h ⊢
    simp only [aeval_def] at h hr ⊢
    rw [← hr, inv_pow, inv_pow] at h
    field_simp at h
    linear_combination h
  by_cases hp0 : p = 0
  · simp [hp0]
  have h1 := congrArg natDegree coefficients_realizable_as_mvpolynomials
  rw [natDegree_mul_X_pow _ hp0] at h1
  have h2 : (reflect q.natDegree q * X ^ m).natDegree ≤ q.natDegree + m :=
    (natDegree_mul_le).trans (add_le_add (natDegree_reflect_le.trans (by simp)) (natDegree_X_pow_le m))
  omega

theorem valuation_bound_with_frame_element [alg_closed_char_zero_with_transcendental_ext k K] (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame k K) {φ : K}
    (hφ : ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x → y.upper_tail_sup 0 φ) {m : ℕ}
    (hm : ∀ y : valuation_subring_data_reduced_basis_valuation k K, ¬y.upper_tail_sup 0 X.x → y.upper_tail_sup (m * y.to_fin_conversion X.x) φ) (y : valuation_subring_data_reduced_basis_valuation k K)
    (hy : y.upper_tail_sup 0 X.x⁻¹) : y.upper_tail_sup 0 (φ * X.x⁻¹ ^ m) := by
  by_cases h0 : y.upper_tail_sup 0 X.x
  · simpa using y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (hφ y h0) (y.place_vanishes_at_power hC hy m)
  have hx0 : X.x ≠ 0 := fun h => h0 (Or.inl h)
  have ht : y.upper_tail_sup (-(m * y.to_fin_conversion X.x)) (X.x⁻¹ ^ m) := by
    rw [y.iff_le_valuation (pow_ne_zero _ (inv_ne_zero hx0)), y.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (inv_ne_zero hx0),
      y.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hx0]
    simp
  simpa using y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (hm y h0) ht

end transcendental_trace_and_frame

open transcendental_trace_and_frame in
theorem lattice_reduction_implies_frame_element_degree_bound : lattice_reduction_to_frame_degree_bound := by
  intro hC k K _ _ _ _ X φ hφ
  have hx := frame_gen_not_algebra_map X
  have : FiniteDimensional k⟮X.x⟯ K := (hC.derivation_negativity_degree k K X.x hx).1
  have hex := trace_is_polynomial_in_transcendental_transcendental_trace_and_frame (not_in_image_implies_transcendental_valuation_ring_transcendence hx)
    ((hC.integral_closure_membership_2 k K X.x φ hx).mpr hφ)
  have hIs : trace_via_adjoin_simple X φ := Classical.epsilon_spec hex
  refine ⟨hIs, fun m hm => ?_⟩
  have hx0 : X.x ≠ 0 := fun h => hx 0 (by simp [h])
  have ht : ∀ c : k, X.x⁻¹ ≠ algebraMap k K c := by
    intro c h
    apply hx c⁻¹
    rw [map_inv₀, ← h, inv_inv]
  have : FiniteDimensional k⟮X.x⁻¹⟯ K := (hC.derivation_negativity_degree k K X.x⁻¹ ht).1
  obtain ⟨q, hq⟩ := trace_is_polynomial_in_transcendental_transcendental_trace_and_frame (not_in_image_implies_transcendental_valuation_ring_transcendence ht)
    ((hC.integral_closure_membership_2 k K X.x⁻¹ _ ht).mpr (valuation_bound_with_frame_element hC X hφ hm))
  have hF : k⟮X.x⁻¹⟯ = k⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (mem_adjoin_simple_self k X.x)
    · rw [adjoin_simple_le_iff]
      simpa using inv_mem (mem_adjoin_simple_self k X.x⁻¹)
  have aeval_homogeneous_scaling_span_integrality_transcendence : φ * X.x⁻¹ ^ m = ((AdjoinSimple.gen k X.x)⁻¹ ^ m : k⟮X.x⟯) • φ := by
    rw [Algebra.smul_def, mul_comm]
    simp
  have key : aeval X.x (sqrt_eight_lambda_eta X φ) * X.x⁻¹ ^ m = aeval X.x⁻¹ q := by
    rw [← aeval_adjoin_gen_eq X.x⁻¹ q, hq, trace_well_defined_on_intermediate_field_transcendental_trace_and_frame hF, aeval_homogeneous_scaling_span_integrality_transcendence, LinearMap.map_smul, smul_eq_mul,
      IntermediateField.coe_mul, ← hIs, aeval_adjoin_gen_eq]
    simp [mul_comm]
  exact degree_bound_from_inverse_evaluation (not_in_image_implies_transcendental_valuation_ring_transcendence hx) key

end bounded_height_framework.scheme_height_bounds.Val
