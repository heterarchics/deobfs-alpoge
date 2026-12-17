import Proofs.irreducibility_height_bounds
import Proofs.homogenize_dehomogenize_poly
import Proofs.bivariate_wronskian_bounds
import Proofs.house_norm_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial

theorem weighted_shape_condition.monic_coeff_one {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : weighted_shape_condition a N G) : G.coeff N = 1 := by
  have h := hG.monic.leadingCoeff
  rwa [leadingCoeff, hG.deg] at h

namespace system_height_transfer
variable {R : Type} [CommRing R]

def submodule_x (d : ℕ) (c : R[X]) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

def scaled_polynomial (a N : ℕ) (H : R[X][X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ i ∈ Finset.range (N + 1), monomial i (submodule_x (a * (N - i)) (H.coeff i))

theorem iterated_homogenization_coeff (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    (scaled_polynomial a N H).coeff i = if i ≤ N then submodule_x (a * (N - i)) (H.coeff i) else 0 := by
  simp only [scaled_polynomial, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem homogenize_is_homogeneous_iterated_homogenization (d : ℕ) (c : R[X]) : (submodule_x d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [D.finsupp_degree_fin2_eq_sum_root_height_bounds_3]; simp at hj ⊢; omega

theorem coeff_of_bivariate_embedding_eq_zero_or_coeff (d : ℕ) (c : R[X]) (m : Fin 2 →₀ ℕ) :
    (submodule_x d c).coeff m = 0 ∨ (submodule_x d c).coeff m = c.coeff (m 1) := by
  have h : (submodule_x d c).coeff m = ∑ j ∈ Finset.range (d + 1),
      if j = m 1 then (if Finsupp.single 0 (d - j) + Finsupp.single 1 j = m then c.coeff j else 0) else 0 := by
    simp only [submodule_x, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = m 1
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right]
      intro he
      apply hj
      rw [← he]
      simp
  rw [h, Finset.sum_ite_eq']
  split_ifs <;> simp

theorem aeval_monomial_eq_c_mul_x_pow (m : Fin 2 →₀ ℕ) (c : R) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

theorem aeval_bivariate_embedding_eq_self {d : ℕ} {c : R[X]} (hc : c.natDegree ≤ d) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (submodule_x d c) = c := by
  have e : MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (submodule_x d c) =
      ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [submodule_x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_monomial_eq_c_mul_x_pow]
    simp
  rw [e]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem coeff_of_homogeneous_construction_is_homogeneous (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    ((scaled_polynomial a N H).coeff i).IsHomogeneous (a * (N - i)) := by
  rw [iterated_homogenization_coeff]
  split_ifs
  · exact homogenize_is_homogeneous_iterated_homogenization _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_of_homogeneous_construction_coeff_structure (a N : ℕ) (H : R[X][X]) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    ((scaled_polynomial a N H).coeff i).coeff m = 0 ∨ ((scaled_polynomial a N H).coeff i).coeff m = (H.coeff i).coeff (m 1) := by
  rw [iterated_homogenization_coeff]
  split_ifs
  · exact coeff_of_bivariate_embedding_eq_zero_or_coeff _ _ _
  · exact Or.inl (by simp)

theorem natDegree_of_homogeneous_construction_le_N (a N : ℕ) (H : R[X][X]) : (scaled_polynomial a N H).natDegree ≤ N :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [iterated_homogenization_coeff, ite_eq_right (by omega)]

theorem homogeneous_construction_inverse {a N : ℕ} {H : R[X][X]} (hN : H.natDegree ≤ N)
    (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) : D.eval_substitute (scaled_polynomial a N H) = H := by
  refine Polynomial.ext fun i => ?_
  rw [D.eval_substitute, Polynomial.coeff_map, iterated_homogenization_coeff]
  split_ifs with hi
  · exact aeval_bivariate_embedding_eq_self (hc i)
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem bivariate_embedding_map_commutes {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (c : R[X]) :
    MvPolynomial.map f (submodule_x d c) = submodule_x d (c.map f) := by
  simp [submodule_x, map_sum, MvPolynomial.map_monomial, Polynomial.coeff_map]

theorem weighted_eval_homomorphism {S : Type} [CommRing S] (f : R →+* S) (a N : ℕ) (H : R[X][X]) :
    (scaled_polynomial a N H).map (MvPolynomial.map f) = scaled_polynomial a N (H.map (mapRingHom f)) := by
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.coeff_map, iterated_homogenization_coeff, iterated_homogenization_coeff, Polynomial.coeff_map, coe_mapRingHom]
  split_ifs
  · exact bivariate_embedding_map_commutes f _ _
  · exact map_zero _

theorem homogeneous_construction_is_monic [Nontrivial R] {a N : ℕ} {G : R[X][X]} (hG : weighted_shape_condition a N G) : D.monic_homogeneous_degree_structure a N (scaled_polynomial a N G) := by
  have h1 : (scaled_polynomial a N G).coeff N = 1 := by
    rw [iterated_homogenization_coeff, ite_eq_left le_rfl, hG.monic_coeff_one, Nat.sub_self, Nat.mul_zero]
    simp [submodule_x]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one N (natDegree_of_homogeneous_construction_le_N a N G) h1,
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_of_homogeneous_construction_le_N a N G) (by rw [h1]; exact one_ne_zero),
    fun i _ => coeff_of_homogeneous_construction_is_homogeneous a N G i⟩

theorem coeff_aeval_homogeneous {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (j : ℕ) :
    (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] P).coeff j =
      P.coeff (Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, finsetSum_coeff]
  simp only [aeval_monomial_eq_c_mul_x_pow, coeff_C_mul_X_pow]
  have h1 : (Finsupp.single 0 (n - j) + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by simp
  rw [Finset.sum_eq_single (Finsupp.single 0 (n - j) + Finsupp.single 1 j)]
  · rw [h1, ite_eq_left rfl]
  · intro m hm kernel_nonzero
    rw [ite_eq_right]
    intro hj
    apply kernel_nonzero
    have hsum := hP (MvPolynomial.mem_support_iff.mp hm)
    rw [bounded_height_framework.D.finsupp_weight_fin2_eq_sum_root_height_bounds_3_3] at hsum
    ext k
    fin_cases k <;> simp <;> omega
  · intro hm
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

end system_height_transfer

theorem weighted_shape_condition.map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : weighted_shape_condition a N G) : weighted_shape_condition a N (G.map (mapRingHom f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  wt i := by rw [Polynomial.coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)

theorem bounded_by_m.nonneg_s {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : bounded_by_m K Λ) : 0 ≤ Λ := by
  have h := hK 0 0
  unfold height_bound_monomial_system.log_house at h
  exact (Real.log_nonneg (le_max_left _ _)).trans h

theorem bounded_by_m.scaled_polynomial {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : bounded_by_m K Λ) (a N : ℕ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((system_height_transfer.scaled_polynomial a N K).coeff i).coeff m : NumberField.RingOfIntegers F) : F))) ≤ Λ := by
  rcases system_height_transfer.coeff_of_homogeneous_construction_coeff_structure a N K i m with h | h
  · rw [h, bounded_height_framework.D.house_zero_root_height_bounds_3_3]
    simpa using hK.nonneg_s
  · rw [h]
    exact hK i (m 1)

end bounded_height_framework.irreducibility_height_bounds

