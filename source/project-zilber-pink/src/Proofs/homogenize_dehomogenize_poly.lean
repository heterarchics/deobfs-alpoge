import Proofs.witt_vector_weight_bounds_2

noncomputable section
namespace bounded_height_framework.D
open Polynomial

variable {K : Type} [Field K]

def transported_element (d : ℕ) (c : K[X]) : symplectic_change_of_basis K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

theorem finsupp_weight_fin2_eq_sum_root_height_bounds_3_3 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem finsupp_degree_fin2_eq_sum_root_height_bounds_3 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_weight_one]; exact finsupp_weight_fin2_eq_sum_root_height_bounds_3_3 m

theorem homogeneous_support_degree_sum_root_height_bounds_3 {F : symplectic_change_of_basis K} {d : ℕ} (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← finsupp_weight_fin2_eq_sum_root_height_bounds_3_3]; exact hF (MvPolynomial.mem_support_iff.mp hm)

theorem dehomogenize_monomial (m : Fin 2 →₀ ℕ) (c : K) : aeval_to_polynomial (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [aeval_to_polynomial, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.algebraMap_apply]

theorem dehomogenize_sum_formula (F : symplectic_change_of_basis K) : aeval_to_polynomial F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  simp only [aeval_to_polynomial, map_sum]
  exact Finset.sum_congr rfl fun m _ => dehomogenize_monomial m _

theorem dehomogenize_mul (F F' : symplectic_change_of_basis K) : aeval_to_polynomial (F * F') = aeval_to_polynomial F * aeval_to_polynomial F' := map_mul _ _ _

theorem homogenize_is_homogeneous_root_height_bounds_3_3 (d : ℕ) (c : K[X]) : (transported_element d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [finsupp_degree_fin2_eq_sum_root_height_bounds_3]; simp at hj ⊢; omega

theorem dehomogenize_homogenize_id_root_height_bounds_3 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) : aeval_to_polynomial (transported_element d c) = c := by
  have e : aeval_to_polynomial (transported_element d c) = ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [transported_element, aeval_to_polynomial, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change aeval_to_polynomial _ = _
    rw [dehomogenize_monomial]; simp
  rw [e]; conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem dehomogenize_degree_bound {F : symplectic_change_of_basis K} {d : ℕ} (hF : F.IsHomogeneous d) : (aeval_to_polynomial F).natDegree ≤ d := by
  rw [dehomogenize_sum_formula]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := homogeneous_support_degree_sum_root_height_bounds_3 hF hm; omega

theorem dehomogenize_leading_coeff_root_height_bounds_3 {F : symplectic_change_of_basis K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (aeval_to_polynomial F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [dehomogenize_sum_formula, finset_sum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := homogeneous_support_degree_sum_root_height_bounds_3 hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · have : m 0 = 0 := by omega
    simp [h, this]
  · have : m 0 ≠ 0 := by omega
    simp [h, zero_pow this]

theorem dehomogenize_degree_exact {F : symplectic_change_of_basis K} {d : ℕ} (hF : F.IsHomogeneous d) (height_zero_one_bound_2 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (aeval_to_polynomial F).natDegree = d :=
  le_antisymm (dehomogenize_degree_bound hF) (le_natDegree_of_ne_zero (by rwa [dehomogenize_leading_coeff_root_height_bounds_3 hF]))

def dehom_ring_hom : K[X] →+* FractionRing (symplectic_change_of_basis K) :=
  eval₂RingHom ((algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K))).comp MvPolynomial.C)
    (algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)) (MvPolynomial.X 1) /
      algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)) (MvPolynomial.X 0))

theorem x0_ne_zero_in_fraction_ring : algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)) (MvPolynomial.X 0) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)))).mpr (MvPolynomial.X_ne_zero 0)

theorem homogeneous_decomposition_root_height_bounds_3_3 {F : symplectic_change_of_basis K} {d : ℕ} (hF : F.IsHomogeneous d) :
    algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)) F =
      algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)) (MvPolynomial.X 0) ^ d * dehom_ring_hom (aeval_to_polynomial F) := by
  have hx := (x0_ne_zero_in_fraction_ring : algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)) (MvPolynomial.X 0) ≠ 0)
  conv_lhs => rw [F.as_sum]
  rw [dehomogenize_sum_formula, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e := homogeneous_support_degree_sum_root_height_bounds_3 hF hm
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul,
    map_pow, map_pow]
  simp only [dehom_ring_hom, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply, div_pow]
  rw [← e, pow_add]
  field_simp

theorem homogeneous_dehomogenization_injective {F F' : symplectic_change_of_basis K} {d : ℕ} (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d)
    (h : aeval_to_polynomial F = aeval_to_polynomial F') : F = F' :=
  IsFractionRing.injective (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)) (by
    rw [homogeneous_decomposition_root_height_bounds_3_3 hF, homogeneous_decomposition_root_height_bounds_3_3 hF', h])

theorem homogeneous_divisibility_by_homogenization {D : symplectic_change_of_basis K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]} (hh : h ∣ aeval_to_polynomial D) :
    transported_element h.natDegree h ∣ D := by
  by_cases h0 : aeval_to_polynomial D = 0
  · have : D = 0 := homogeneous_dehomogenization_injective hD (MvPolynomial.isHomogeneous_zero _ _ _) (by rw [h0]; simp [aeval_to_polynomial])
    rw [this]; exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have transition_matrix_existence : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h0 hk
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; rw [zero_mul] at hk; exact h0 hk
  have total_coeff_degree : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul height_bound_with_discriminant_height_and_lattice_definitions transition_matrix_existence, ← hk]; exact dehomogenize_degree_bound hD
  refine ⟨transported_element (δ - h.natDegree) k, homogeneous_dehomogenization_injective hD ?_ ?_⟩
  · have := (homogenize_is_homogeneous_root_height_bounds_3_3 h.natDegree h).mul (homogenize_is_homogeneous_root_height_bounds_3_3 (δ - h.natDegree) k)
    rwa [show h.natDegree + (δ - h.natDegree) = δ by omega] at this
  · rw [dehomogenize_mul, dehomogenize_homogenize_id_root_height_bounds_3 le_rfl, dehomogenize_homogenize_id_root_height_bounds_3 (by omega), hk]

theorem homogenization_total_degree_eq_nat_degree {h : K[X]} (h0 : h ≠ 0) : (transported_element h.natDegree h).totalDegree = h.natDegree :=
  (homogenize_is_homogeneous_root_height_bounds_3_3 _ _).totalDegree fun e => h0 (by
    have := dehomogenize_homogenize_id_root_height_bounds_3 (c := h) le_rfl; rw [e] at this; rw [← this]; simp [aeval_to_polynomial])

theorem perm_coeff_monomial (G : (symplectic_change_of_basis K)[X]) (i : ℕ) : (eval_option_to_var G).coeff i = aeval_to_polynomial (G.coeff i) := by
  simp [eval_option_to_var, aeval_to_polynomial]

theorem dehomogenization_monic {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) : (eval_option_to_var G).Monic := hG.monic.map _

theorem dehomogenization_nat_degree {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) : (eval_option_to_var G).natDegree = N := by
  rw [eval_option_to_var, hG.monic.natDegree_map, hG.deg]

theorem scale_roots_dehomogenization_identity {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) :
    ((eval_option_to_var G).map dehom_ring_hom).scaleRoots (algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)) (MvPolynomial.X 0) ^ a) =
      G.map (algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, perm_coeff_monomial, (dehomogenization_monic hG).natDegree_map, dehomogenization_nat_degree hG]
  by_cases hi : i ≤ N
  · rw [homogeneous_decomposition_root_height_bounds_3_3 (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp [aeval_to_polynomial]

theorem dehomogenization_preserves_irreducibility {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) (hi : Irreducible G) :
    Irreducible (eval_option_to_var G) := by
  have ik_le_jk_plus_lk : Irreducible (G.map (algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)))) :=
    (hG.monic.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hG.monic hG.deg]; exact isUnit_one)
  refine ((dehomogenization_monic hG).irreducible_iff_natDegree).mpr ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := dehomogenization_nat_degree hG; rw [h1, natDegree_one] at this; exact hN this.symm
  have H_product_rule : G.map (algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K))) =
      (f.map dehom_ring_hom).scaleRoots (algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)) (MvPolynomial.X 0) ^ a) *
        (g.map dehom_ring_hom).scaleRoots (algebraMap (symplectic_change_of_basis K) (FractionRing (symplectic_change_of_basis K)) (MvPolynomial.X 0) ^ a) := by
    rw [← scale_roots_dehomogenization_identity hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map dehom_ring_hom).leadingCoeff, (hg.map dehom_ring_hom).leadingCoeff, mul_one]; exact one_ne_zero
  rcases ik_le_jk_plus_lk.isUnit_or_isUnit H_product_rule with hu | hu
  · left; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hf.natDegree_map] at this
  · right; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hg.natDegree_map] at this

end bounded_height_framework.D
