module
public import Proofs.weighted_homogeneous_reduction_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main

open MvPolynomial

section Reduction

variable {σ k : Type*} [CommRing k] (w : σ → ℕ) (q : σ → Polynomial ℤ)

private theorem eval_X_is_weighted_homogeneous_zero {v : σ} (boolean_component_weight : w v = 0) (r : Polynomial k) :
    (r.eval₂ C (X v) : MvPolynomial σ k).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  simpa [boolean_component_weight] using ((isWeightedHomogeneous_X k w v).pow i).C_mul (r.coeff i)

private theorem eval_X_totalDegree_le (v : σ) (r : Polynomial k) :
    (r.eval₂ C (X v) : MvPolynomial σ k).totalDegree ≤ r.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  rw [C_mul_X_pow_eq_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  simpa [Nat.lt_succ_iff] using hi

private def weighted_homogeneous_basis_element (m : σ →₀ ℕ) : MvPolynomial σ k :=
  m.prod fun v e => if w v = 0 then
    ((Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else X v ^ e

private theorem weighted_homogeneous_basis_element_is_homogeneous {u : σ → ℕ} (hu : ∀ v, w v = 0 → u v = 0)
    (m : σ →₀ ℕ) :
    (weighted_homogeneous_basis_element (k := k) w q m).IsWeightedHomogeneous u (Finsupp.weight u m) := by
  rw [Finsupp.weight_apply, weighted_homogeneous_basis_element, Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  split_ifs with boolean_component_weight
  · simpa [hu v boolean_component_weight] using eval_X_is_weighted_homogeneous_zero u (hu v boolean_component_weight) _
  · exact (isWeightedHomogeneous_X k u v).pow _

private theorem total_degree_bound_graded_kernel_cone {s : Finset σ}
    (hs : ∀ v, w v = 0 → v ∈ s ∧ (q v).Monic) (m : σ →₀ ℕ) :
    (weighted_homogeneous_basis_element (k := k) w q m).totalDegree ≤
      Finsupp.weight w m + ∑ v ∈ s, (q v).natDegree := by
  classical
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ m.support, (if w v = 0 then
          ((Polynomial.X ^ m v %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else
          X v ^ m v : MvPolynomial σ k).totalDegree
      ≤ ∑ v ∈ m.support, (m v * w v + if w v = 0 then (q v).natDegree else 0) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with boolean_component_weight
        · refine le_add_left ((eval_X_totalDegree_le v _).trans ?_)
          exact (Polynomial.natDegree_modByMonic_le _ ((hs v boolean_component_weight).2.map _)).trans
            Polynomial.natDegree_map_le
        · rw [add_zero, X_pow_eq_monomial]
          refine (totalDegree_monomial_le _ _).trans ?_
          simpa using Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero boolean_component_weight)
    _ ≤ Finsupp.weight w m + ∑ v ∈ s, (q v).natDegree := by
        rw [Finset.sum_add_distrib, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_filter]
        exact add_le_add (by simp) (Finset.sum_le_sum_of_subset fun v boolean_component_weight =>
          (hs v (Finset.mem_filter.mp boolean_component_weight).2).1)

private theorem aeval_of_weighted_homogeneous_polynomial {A : Type*} [CommRing A] [Algebra k A] (z : σ → A)
    (hz : ∀ v, w v = 0 → Polynomial.aeval (z v) (q v) = 0) (m : σ →₀ ℕ) :
    aeval z (weighted_homogeneous_basis_element (k := k) w q m) = m.prod fun v e => z v ^ e := by
  rw [weighted_homogeneous_basis_element, Finsupp.prod, map_prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with boolean_component_weight
  · have h := congrArg (Polynomial.aeval (z v))
      (Polynomial.modByMonic_add_div (Polynomial.X ^ m v) ((q v).map (Int.castRingHom k)))
    rw [map_add, map_mul, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, hz v boolean_component_weight,
      zero_mul, add_zero, map_pow, Polynomial.aeval_X] at h
    rw [← algebraMap_eq, ← Polynomial.aeval_def, ← Polynomial.aeval_algHom_apply, aeval_X,
      ← algebraMap_int_eq, h]
  · simp

end Reduction

private theorem sum_weighted_total_degree_bound {σ ι R : Type*} [CommSemiring R] {w : σ → ℕ}
    (s : Finset ι) (T : ι → MvPolynomial σ R) (n : ι → ℕ) {N : ℕ}
    (hT : ∀ i ∈ s, (T i).IsWeightedHomogeneous w (n i)) (hn : ∀ i ∈ s, n i ≤ N) :
    (∑ i ∈ s, T i).weightedTotalDegree w ≤ N := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
  rw [hT i hi (mem_support_iff.mp hd)]
  exact hn i hi

theorem weighted_homogeneous_reduction_holds : weighted_homogeneous_reduction := by
  classical
  intro σ k _ w w' q s hs d G hG
  have hw : ∀ m ∈ G.support, Finsupp.weight w m = d := fun m hm => hG (mem_support_iff.mp hm)
  refine ⟨∑ m ∈ G.support, C (G.coeff m) * weighted_homogeneous_basis_element w q m, ?_, ?_, ?_, ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
    exact hw m hm ▸ (weighted_homogeneous_basis_element_is_homogeneous w q (fun _ h => h) m).C_mul _
  · refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, ← hw m hm]
    exact total_degree_bound_graded_kernel_cone w q (fun v boolean_component_weight => ⟨(hs v boolean_component_weight).1, (hs v boolean_component_weight).2.1⟩) m
  · refine sum_weighted_total_degree_bound _ _ (Finsupp.weight w') (fun m _ => ?_)
      (fun m hm => le_weightedTotalDegree w' hm)
    exact (weighted_homogeneous_basis_element_is_homogeneous w q (fun v boolean_component_weight => (hs v boolean_component_weight).2.2) m).C_mul _
  · intro A _ _ z hz
    conv_rhs => rw [G.as_sum]
    simp only [map_sum, map_mul, aeval_C, aeval_monomial, aeval_of_weighted_homogeneous_polynomial w q z hz]

end bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main
