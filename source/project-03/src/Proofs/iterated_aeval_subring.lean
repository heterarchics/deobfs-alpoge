module
public import Proofs.scalar_normalization_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}

private theorem aeval_aeval_eq_map_eval {S B : Type} [CommRing S] [CommRing B] [Algebra S B] (x y : B)
    (A : S[X][Y]) : aevalAeval x y A = (A.map (aeval x : S[X] →ₐ[S] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : S[X][Y] →ₐ[S] B) : S[X][Y] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : S[X] →ₐ[S] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : S[X][Y] →+* B => φ A) h

private theorem aevalAeval_expand {S B : Type} [CommRing S] [CommRing B] [Algebra S B] (x y : B) {n : ℕ}
    {A : S[X][Y]} (hA : A.degree < n) :
    aevalAeval x y A = ∑ j : Fin n, aeval x (A.coeff j) * y ^ (j : ℕ) := by
  rcases eq_or_ne A 0 with rfl | h0
  · simp
  have hN : (A.map (aeval x : S[X] →ₐ[S] B).toRingHom).natDegree < n :=
    natDegree_map_le.trans_lt ((natDegree_lt_iff_degree_lt h0).mpr hA)
  rw [aeval_aeval_eq_map_eval, eval_eq_sum_range' hN, ← Fin.sum_univ_eq_sum_range]
  simp [coeff_map]

theorem base_change_fiber_data.aeval_aeval_mem_ring_iff {x y : L} {n : ℕ} (h : R.base_change_fiber_data x fun j : Fin n => y ^ (j : ℕ))
    {A : k[X][Y]} (hA : A.degree < n) :
    aevalAeval x y A ∈ R.W ↔ ∀ j i, (A.coeff j).coeff i ∈ R.base_valuation_subring := by
  rw [aevalAeval_expand x y hA]
  constructor
  · intro hW j i
    rw [ValuationSubring.mem_comap, mem_ring_iff_val_le_one]
    by_cases hj : j < n
    · exact (h.val_sum_geq_coeff_val (fun j : Fin n => A.coeff j) ⟨j, hj⟩ i).trans (mem_ring_iff_val_le_one.mp hW)
    · rw [coeff_eq_zero_of_degree_lt (hA.trans_le (by exact_mod_cast not_lt.mp hj))]
      simp
  · intro hc
    refine R.W.sum_mem fun j _ => mul_mem ?_ (h.mem j)
    obtain ⟨q, hq, -⟩ := lift_polynomial_coefficients_derivation_preserves_valuation_lt_one_group (R := R) (hc j)
    rw [← hq, aeval_map_algebraMap]
    exact (aeval_mem_W_and_valuation h.transcendental_element.mem q).1

theorem coefficients_lift_to_subring {A : k[X][Y]} (hA : ∀ j i, (A.coeff j).coeff i ∈ R.base_valuation_subring) :
    ∃ A' : R.base_valuation_subring[X][Y], A'.map (mapRingHom (algebraMap R.base_valuation_subring k)) = A := by
  have hl : A ∈ lifts (mapRingHom (algebraMap R.base_valuation_subring k)) := (lifts_iff_coeff_lifts A).2 fun j => by
    obtain ⟨q, hq, -⟩ := lift_polynomial_coefficients_derivation_preserves_valuation_lt_one_group (R := R) (hA j)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  exact (mem_lifts A).1 hl

theorem aeval_mem_ring_iff_transcendental {x : L} (hx : Transcendental index_degree (R.reduce_element x)) {p : k[X]} :
    aeval x p ∈ R.W ↔ ∀ i, p.coeff i ∈ R.base_valuation_subring := by
  have hxW : x ∈ R.W := mem_ring_iff_val_le_one.mpr (transcendental_element_maps_to_one hx).le
  constructor
  · intro hW i
    rw [ValuationSubring.mem_comap, mem_ring_iff_val_le_one]
    exact ((valuation_aeval_coefficient_bounds hx p).1 i).trans (mem_ring_iff_val_le_one.mp hW)
  · intro hc
    obtain ⟨q, hq, -⟩ := lift_polynomial_coefficients_derivation_preserves_valuation_lt_one_group (R := R) hc
    rw [← hq, aeval_map_algebraMap]
    exact (aeval_mem_W_and_valuation hxW q).1

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem aeval_aeval_commutes_with_algebra_map (x y : K) (A : F[X][Y]) :
    algebraMap K L (aevalAeval x y A) =
      aevalAeval (algebraMap K L x) (algebraMap K L y) (A.map (mapRingHom (algebraMap F k))) := by
  have h : (algebraMap K L).comp ((aevalAeval x y : F[X][Y] →ₐ[F] K) : F[X][Y] →+* K) =
      ((aevalAeval (algebraMap K L x) (algebraMap K L y) : k[X][Y] →ₐ[k] L) : k[X][Y] →+* L).comp
        (mapRingHom (mapRingHom (algebraMap F k))) := by
    refine ringHom_ext (fun p => ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.coe_coe, aevalAeval_C, coe_mapRingHom, map_C, aeval_map_algebraMap]
      exact (aeval_algebraMap_apply L x p).symm
    · simp
  exact congrArg (fun φ : F[X][Y] →+* L => φ A) h

theorem base_change_fiber_data.aeval_aeval_mem_W_algebra_map_iff {x y : K} {n : ℕ}
    (h : R.base_change_fiber_data (algebraMap K L x) fun j : Fin n => algebraMap K L y ^ (j : ℕ)) {A : F[X][Y]}
    (hA : A.degree < n) :
    algebraMap K L (aevalAeval x y A) ∈ R.W ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  have hA' : (A.map (mapRingHom (algebraMap F k))).degree < n := degree_map_le.trans_lt hA
  rw [aeval_aeval_commutes_with_algebra_map (k := k), h.aeval_aeval_mem_ring_iff hA']
  simp only [coeff_map, coe_mapRingHom, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply F k L]

theorem aeval_mem_W_algebra_map_transcendental {x : K} (hx : Transcendental index_degree (R.reduce_element (algebraMap K L x))) {p : F[X]} :
    algebraMap K L (aeval x p) ∈ R.W ↔ ∀ i, algebraMap F L (p.coeff i) ∈ R.W := by
  rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap k, aeval_mem_ring_iff_transcendental hx]
  simp only [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply F k L]

variable (F) in
theorem base_change_fiber_data.aeval_aeval_pushout_lifting [Algebra.IsPushout F K k L] {x y f : K} {n : ℕ}
    (h : R.base_change_fiber_data (algebraMap K L x) fun j : Fin n => algebraMap K L y ^ (j : ℕ)) {A : k[X][Y]}
    (hA : A.degree < n) (hf : aevalAeval (algebraMap K L x) (algebraMap K L y) A = algebraMap K L f) :
    ∃ A' : F[X][Y], A'.map (mapRingHom (algebraMap F k)) = A ∧ aevalAeval x y A' = f := by
  have h' : R.base_change_fiber_data (algebraMap K L x) fun j : Fin n => algebraMap K L (y ^ (j : ℕ)) := by
    simpa only [map_pow] using h
  have hc : algebraMap K L f =
      ∑ j : Fin n, aeval (algebraMap K L x) (A.coeff j) * algebraMap K L (y ^ (j : ℕ)) := by
    rw [← hf, aevalAeval_expand _ _ hA]
    simp only [map_pow]
  obtain ⟨c', hc'⟩ := h'.coeffs_in_range_implies_lift (y := fun j : Fin n => y ^ (j : ℕ)) F hc
  have hl : A ∈ lifts (mapRingHom (algebraMap F k)) := (lifts_iff_coeff_lifts A).2 fun j => by
    by_cases hj : j < n
    · exact ⟨c' ⟨j, hj⟩, hc' ⟨j, hj⟩⟩
    · rw [coeff_eq_zero_of_degree_lt (hA.trans_le (by exact_mod_cast not_lt.mp hj))]
      exact ⟨0, map_zero _⟩
  obtain ⟨A', rfl⟩ := (mem_lifts A).1 hl
  refine ⟨A', rfl, (algebraMap K L).injective ?_⟩
  rw [aeval_aeval_commutes_with_algebra_map (k := k), hf]

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
