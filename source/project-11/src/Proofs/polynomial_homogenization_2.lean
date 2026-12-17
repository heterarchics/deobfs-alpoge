import Proofs.root_height_homogenization_2

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

variable {K : Type} [Field K]

def homogenize_polynomial_root_height_bound_homogenization (d : ℕ) (c : K[X]) : bounded_height_framework.D.analytic_growth_bounds K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j)
    + Finsupp.single 1 j) (c.coeff j)

private theorem finsupp_weight_two_var (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem homogeneous_support_degree_root_height_bound_homogenization {F : bounded_height_framework.D.analytic_growth_bounds K} {d : ℕ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← finsupp_weight_two_var]; exact hF (MvPolynomial.mem_support_iff.mp hm)

private theorem monomial_to_homogenized (m : Fin 2 →₀ ℕ) (c : K) :
    aeval_delta_to_polynomial (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [aeval_delta_to_polynomial, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

private theorem eval_to_univ_poly_sum (F : bounded_height_framework.D.analytic_growth_bounds K) :
    aeval_delta_to_polynomial F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  rw [aeval_delta_to_polynomial, map_sum]
  exact Finset.sum_congr rfl fun m _ => monomial_to_homogenized m _

private theorem eval_to_univ_poly_mul (F F' : bounded_height_framework.D.analytic_growth_bounds K) :
    aeval_delta_to_polynomial (F * F') = aeval_delta_to_polynomial F * aeval_delta_to_polynomial F' :=
  map_mul (MvPolynomial.aeval _) F F'

theorem homogenize_is_homogeneous_root_height_bound_homogenization (d : ℕ) (c : K[X]) : (homogenize_polynomial_root_height_bound_homogenization d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact (finsupp_weight_two_var _).trans (by simp at hj ⊢; omega)

theorem dehomogenize_homogenize_id_root_height_bound_homogenization {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) :
    aeval_delta_to_polynomial (homogenize_polynomial_root_height_bound_homogenization d c) = c := by
  rw [homogenize_polynomial_root_height_bound_homogenization, aeval_delta_to_polynomial, map_sum]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => (monomial_to_homogenized _ _).trans ?_
  simp [C_mul_X_pow_eq_monomial]

theorem homogeneous_dehomogenize_natDegree_le {F : bounded_height_framework.D.analytic_growth_bounds K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (aeval_delta_to_polynomial F).natDegree ≤ d := by
  rw [eval_to_univ_poly_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := homogeneous_support_degree_root_height_bound_homogenization hF hm
  omega

private theorem homogeneous_dehomogenize_coeff_eq_eval {F : bounded_height_framework.D.analytic_growth_bounds K} {d : ℕ}
    (hF : F.IsHomogeneous d) : (aeval_delta_to_polynomial F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [eval_to_univ_poly_sum, finsetSum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := homogeneous_support_degree_root_height_bound_homogenization hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · simp [h, show m 0 = 0 by omega]
  · simp [h, zero_pow (show m 0 ≠ 0 by omega)]

theorem homogeneous_dehomogenize_natDegree_eq {F : bounded_height_framework.D.analytic_growth_bounds K} {d : ℕ} (hF : F.IsHomogeneous d)
    (height_zero_one_bound : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (aeval_delta_to_polynomial F).natDegree = d :=
  (homogeneous_dehomogenize_natDegree_le hF).antisymm
    (le_natDegree_of_ne_zero (by rwa [homogeneous_dehomogenize_coeff_eq_eval hF]))

private def frac_ring_X0 : FractionRing (bounded_height_framework.D.analytic_growth_bounds K) :=
  algebraMap (bounded_height_framework.D.analytic_growth_bounds K) (FractionRing (bounded_height_framework.D.analytic_growth_bounds K)) (MvPolynomial.X 0)

private def frac_ring_dehom_ring_hom : K[X] →+* FractionRing (bounded_height_framework.D.analytic_growth_bounds K) :=
  eval₂RingHom ((algebraMap (bounded_height_framework.D.analytic_growth_bounds K) (FractionRing (bounded_height_framework.D.analytic_growth_bounds K))).comp MvPolynomial.C)
    (algebraMap (bounded_height_framework.D.analytic_growth_bounds K) (FractionRing (bounded_height_framework.D.analytic_growth_bounds K)) (MvPolynomial.X 1) / frac_ring_X0)

private theorem homogeneous_frac_ring_decomposition {F : bounded_height_framework.D.analytic_growth_bounds K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    algebraMap (bounded_height_framework.D.analytic_growth_bounds K) (FractionRing (bounded_height_framework.D.analytic_growth_bounds K)) F =
      frac_ring_X0 ^ d * frac_ring_dehom_ring_hom (aeval_delta_to_polynomial F) := by
  have hx : (frac_ring_X0 : FractionRing (bounded_height_framework.D.analytic_growth_bounds K)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
  conv_lhs => rw [F.as_sum]
  rw [eval_to_univ_poly_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    map_mul, map_pow, map_pow, ← homogeneous_support_degree_root_height_bound_homogenization hF hm, pow_add]
  simp only [frac_ring_dehom_ring_hom, frac_ring_X0, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow,
    RingHom.comp_apply, div_pow] at hx ⊢
  field_simp

private theorem homogeneous_dehomogenize_injective {F F' : bounded_height_framework.D.analytic_growth_bounds K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hF' : F'.IsHomogeneous d) (h : aeval_delta_to_polynomial F = aeval_delta_to_polynomial F') : F = F' :=
  IsFractionRing.injective (bounded_height_framework.D.analytic_growth_bounds K) (FractionRing (bounded_height_framework.D.analytic_growth_bounds K)) (by
    rw [homogeneous_frac_ring_decomposition hF, homogeneous_frac_ring_decomposition hF', h])

theorem divisibility_homogenize {D : bounded_height_framework.D.analytic_growth_bounds K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]}
    (hh : h ∣ aeval_delta_to_polynomial D) :
    homogenize_polynomial_root_height_bound_homogenization h.natDegree h ∣ D := by
  by_cases h0 : aeval_delta_to_polynomial D = 0
  · rw [homogeneous_dehomogenize_injective hD (MvPolynomial.isHomogeneous_zero _ _ _)
      (by rw [h0, aeval_delta_to_polynomial, map_zero])]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have transition_matrix_existence : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_mul])
  have total_coeff_degree : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul height_bound_with_discriminant_height_and_lattice_definitions transition_matrix_existence, ← hk]; exact homogeneous_dehomogenize_natDegree_le hD
  refine ⟨homogenize_polynomial_root_height_bound_homogenization (δ - h.natDegree) k, homogeneous_dehomogenize_injective hD ?_ ?_⟩
  · have := (homogenize_is_homogeneous_root_height_bound_homogenization h.natDegree h).mul
      (homogenize_is_homogeneous_root_height_bound_homogenization (δ - h.natDegree) k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · rw [eval_to_univ_poly_mul, dehomogenize_homogenize_id_root_height_bound_homogenization le_rfl,
      dehomogenize_homogenize_id_root_height_bound_homogenization (by omega), hk]

theorem homogenize_totalDegree_eq_natDegree {h : K[X]} (h0 : h ≠ 0) :
    (homogenize_polynomial_root_height_bound_homogenization h.natDegree h).totalDegree = h.natDegree :=
  (homogenize_is_homogeneous_root_height_bound_homogenization _ _).totalDegree fun e => h0 (by
    rw [← dehomogenize_homogenize_id_root_height_bound_homogenization (c := h) le_rfl, e, aeval_delta_to_polynomial, map_zero])

theorem poly_coeff_dehomogenize (G : (bounded_height_framework.D.analytic_growth_bounds K)[X]) (i : ℕ) :
    (alg_hom_option_elim G).coeff i = aeval_delta_to_polynomial (G.coeff i) := by
  simp [alg_hom_option_elim, aeval_delta_to_polynomial]

theorem dehomogenize_monic {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]} (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) :
    (alg_hom_option_elim G).Monic :=
  hG.monic.map _

theorem dehomogenize_natDegree_eq_root_height_bound_homogenization {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]} (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) :
    (alg_hom_option_elim G).natDegree = N := by
  rw [alg_hom_option_elim, hG.monic.natDegree_map, hG.deg]

private theorem scale_roots_map_eq_map_algebra_map {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]}
    (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) :
    ((alg_hom_option_elim G).map frac_ring_dehom_ring_hom).scaleRoots (frac_ring_X0 ^ a) =
      G.map (algebraMap (bounded_height_framework.D.analytic_growth_bounds K) (FractionRing (bounded_height_framework.D.analytic_growth_bounds K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, poly_coeff_dehomogenize,
    (dehomogenize_monic hG).natDegree_map, dehomogenize_natDegree_eq_root_height_bound_homogenization hG]
  by_cases hi : i ≤ N
  · rw [homogeneous_frac_ring_decomposition (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    simp [aeval_delta_to_polynomial]

theorem irreducible_of_hG_condition {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]} (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G)
    (hi : Irreducible G) :
    Irreducible (alg_hom_option_elim G) := by
  have ik_le_jk_plus_lk : Irreducible (G.map (algebraMap (bounded_height_framework.D.analytic_growth_bounds K) (FractionRing (bounded_height_framework.D.analytic_growth_bounds K)))) :=
    hG.monic.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (eq_one_of_monic_natDegree_zero hG.monic hG.deg ▸ isUnit_one)
  refine (dehomogenize_monic hG).irreducible_iff_natDegree.mpr
    ⟨fun h1 => hN (by rw [← dehomogenize_natDegree_eq_root_height_bound_homogenization hG, h1, natDegree_one]), fun f g hf hg hfg => ?_⟩
  have H_product_rule : G.map (algebraMap (bounded_height_framework.D.analytic_growth_bounds K) (FractionRing (bounded_height_framework.D.analytic_growth_bounds K))) =
      (f.map frac_ring_dehom_ring_hom).scaleRoots (frac_ring_X0 ^ a) *
        (g.map frac_ring_dehom_ring_hom).scaleRoots (frac_ring_X0 ^ a) := by
    rw [← scale_roots_map_eq_map_algebra_map hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map _).leadingCoeff, (hg.map _).leadingCoeff, mul_one]
    exact one_ne_zero
  refine (ik_le_jk_plus_lk.isUnit_or_isUnit H_product_rule).imp (fun hu => ?_) (fun hu => ?_)
  · rw [← hf.natDegree_map frac_ring_dehom_ring_hom, ← natDegree_scaleRoots _ (frac_ring_X0 ^ a)]
    exact natDegree_eq_zero_of_isUnit hu
  · rw [← hg.natDegree_map frac_ring_dehom_ring_hom, ← natDegree_scaleRoots _ (frac_ring_X0 ^ a)]
    exact natDegree_eq_zero_of_isUnit hu

end multivariate_polynomial_homogeneous.heights_valuations_kahler
