module
public import Proofs.cone_lift_realizability

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

private theorem finsupp_weight_eq_zero_iff {σ : Type*} (w : σ → ℕ) (s : σ →₀ ℕ) :
    Finsupp.weight w s = 0 ↔ ∀ v ∈ s.support, w v = 0 := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_eq_zero_iff,
    mul_eq_zero, Finsupp.mem_support_iff]
  exact forall_congr' fun v => ⟨fun h boolean_component_weight => (h boolean_component_weight).resolve_left boolean_component_weight, fun h boolean_component_weight => .inr (h boolean_component_weight)⟩

private theorem weighted_homogeneous_component_zero {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (φ : MvPolynomial σ R) :
    weightedHomogeneousComponent w 0 φ = aeval (fun v => if w v = 0 then X v else 0) φ := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w s a rfl),
      aeval_monomial, algebraMap_eq]
    by_cases hs : Finsupp.weight w s = 0
    · simp only [hs, ↓reduceIte, monomial_eq]
      congr 1
      refine Finsupp.prod_congr fun v boolean_component_weight => ?_
      simp only [(finsupp_weight_eq_zero_iff w s).mp hs v boolean_component_weight, ↓reduceIte]
    · simp only [Ne.symm hs, ↓reduceIte]
      obtain ⟨v, boolean_component_weight, hwv⟩ := not_forall₂.mp (mt (finsupp_weight_eq_zero_iff w s).mpr hs)
      rw [Finsupp.prod, Finset.prod_eq_zero boolean_component_weight (by
        simp only [hwv, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp boolean_component_weight)]), mul_zero]
  | add p q hp hq => simp [hp, hq]

private theorem cone_exists_monic_poly_eval (𝒞 : Cone) (v : 𝒞.θ ⊕ 𝒞.η)
    (boolean_component_weight : 𝒞.action_2 v = 0) : ∃ q : Polynomial ℤ, q.Monic ∧ q.eval₂ C (X v) ∈ 𝒞.I := by
  obtain t | y := v
  · simp [Cone.action_2] at boolean_component_weight
  obtain ⟨q, hq, hI⟩ := 𝒞.integral y
  refine ⟨q.map constantCoeff, hq.map _, ?_⟩
  have h := 𝒞.cohomology_at_zero _ hI 0
  rw [weighted_homogeneous_component_zero, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [show 𝒞.wt y = 0 by simpa [Cone.action_2] using boolean_component_weight]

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

private def weighted_homogeneous_basis_element (s : σ →₀ ℕ) : MvPolynomial σ k :=
  s.prod fun v e => if w v = 0 then
    ((Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else X v ^ e

private theorem weighted_homogeneous_basis_element_is_homogeneous (s : σ →₀ ℕ) :
    (weighted_homogeneous_basis_element (k := k) w q s).IsWeightedHomogeneous w (Finsupp.weight w s) := by
  rw [Finsupp.weight_apply, weighted_homogeneous_basis_element, Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  split_ifs with boolean_component_weight
  · simpa [boolean_component_weight] using eval_X_is_weighted_homogeneous_zero w boolean_component_weight _
  · exact (isWeightedHomogeneous_X k w v).pow _

private theorem total_degree_bound_graded_kernel_cone [Fintype σ] (hq : ∀ v, (q v).Monic)
    (s : σ →₀ ℕ) :
    (weighted_homogeneous_basis_element (k := k) w q s).totalDegree ≤ Finsupp.weight w s + ∑ v, (q v).natDegree := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ s.support, (if w v = 0 then
          ((Polynomial.X ^ s v %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else
          X v ^ s v : MvPolynomial σ k).totalDegree
      ≤ ∑ v ∈ s.support, (s v * w v + (q v).natDegree) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with boolean_component_weight
        · refine le_add_left ((eval_X_totalDegree_le v _).trans ?_)
          exact (Polynomial.natDegree_modByMonic_le _ ((hq v).map _)).trans
            (Polynomial.natDegree_map_le)
        · refine le_add_right ?_
          rw [X_pow_eq_monomial]
          refine (totalDegree_monomial_le _ _).trans ?_
          simpa using Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero boolean_component_weight)
    _ ≤ Finsupp.weight w s + ∑ v, (q v).natDegree := by
        rw [Finset.sum_add_distrib, Finsupp.weight_apply, Finsupp.sum]
        exact add_le_add (by simp) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

private theorem eval_poly_mod_in_ideal {I : Ideal (MvPolynomial σ ℤ)} {v : σ}
    (hI : (q v).eval₂ C (X v) ∈ I) (e : ℕ) :
    X v ^ e - (Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) ∈
      I.map (map (Int.castRingHom k)) := by
  have h := congrArg (Polynomial.eval₂ C (X v : MvPolynomial σ k))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ e) ((q v).map (Int.castRingHom k)))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  have is_unit_preserved_under_ring_map : ((q v).map (Int.castRingHom k)).eval₂ C (X v) =
      map (Int.castRingHom k) ((q v).eval₂ C (X v)) := by
    rw [Polynomial.hom_eval₂, map_X, map_comp_C, Polynomial.eval₂_map]
  rw [show X v ^ e - (Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) =
      ((q v).map (Int.castRingHom k)).eval₂ C (X v) *
        (Polynomial.X ^ e /ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) by
    rw [← h]; ring, is_unit_preserved_under_ring_map]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hI)

private theorem monomial_minus_correction_in_ideal {I : Ideal (MvPolynomial σ ℤ)}
    (hI : ∀ v, w v = 0 → (q v).eval₂ C (X v) ∈ I) (s : σ →₀ ℕ) :
    monomial s 1 - weighted_homogeneous_basis_element (k := k) w q s ∈ I.map (map (Int.castRingHom k)) := by
  rw [← Ideal.Quotient.eq, monomial_eq, C_1, one_mul, weighted_homogeneous_basis_element, Finsupp.prod,
    Finsupp.prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with boolean_component_weight
  · exact Ideal.Quotient.eq.mpr (eval_poly_mod_in_ideal q (hI v boolean_component_weight) _)
  · rfl

end Reduction

theorem bounded_degree_representative_exists : bounded_degree_representative_property := by
  classical
  intro 𝒞
  have key : ∀ v, ∃ q : Polynomial ℤ, q.Monic ∧ (𝒞.action_2 v = 0 → q.eval₂ C (X v) ∈ 𝒞.I) := by
    intro v
    by_cases boolean_component_weight : 𝒞.action_2 v = 0
    · obtain ⟨q, hq, hI⟩ := cone_exists_monic_poly_eval 𝒞 v boolean_component_weight
      exact ⟨q, hq, fun _ => hI⟩
    · exact ⟨1, Polynomial.monic_one, fun h => absurd h boolean_component_weight⟩
  choose q hq hI using key
  refine ⟨∑ v, (q v).natDegree, fun k _ d G hG => ?_⟩
  have hw : ∀ s ∈ G.support, Finsupp.weight 𝒞.action_2 s = d := fun s hs =>
    hG (mem_support_iff.mp hs)
  refine ⟨∑ s ∈ G.support, C (G.coeff s) * weighted_homogeneous_basis_element 𝒞.action_2 q s, ?_, ?_, ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
    exact hw s hs ▸ (weighted_homogeneous_basis_element_is_homogeneous _ q s).C_mul _
  · refine totalDegree_finsetSum_le fun s hs => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, ← hw s hs]
    exact total_degree_bound_graded_kernel_cone _ q hq s
  · have h : G - ∑ s ∈ G.support, C (G.coeff s) * weighted_homogeneous_basis_element 𝒞.action_2 q s =
        ∑ s ∈ G.support, C (G.coeff s) * (monomial s 1 - weighted_homogeneous_basis_element 𝒞.action_2 q s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, C_mul_monomial, mul_one,
        support_sum_monomial_coeff]
    rw [h]
    exact Ideal.sum_mem _ fun s _ =>
      Ideal.mul_mem_left _ _ (monomial_minus_correction_in_ideal _ q hI s)

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
