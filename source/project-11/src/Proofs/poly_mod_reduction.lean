import Proofs.polynomial_coeff_decomposition
import Proofs.iterate_leibniz_rule
import Proofs.frobenius_semilinear_derivative

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

section
variable {K : Type} [Field K]

private theorem eval_mod_poly_eq {G : K[X][X]} {t0 s0 : K} (h0 : eval_pair_root_height_bound_homogenization G t0 s0 = 0)
    (u : K[X][X]) : eval_pair_root_height_bound_homogenization (u %ₘ G) t0 s0 = eval_pair_root_height_bound_homogenization u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [eval_pair_root_height_bound_homogenization, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem divisibility_pair.val_mod_x {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs vanishing_of_t_entries R R' : K[X][X]} (h : divisibility_pair p G b c Δ q qs vanishing_of_t_entries R R') :
    divisibility_pair p G b c Δ q qs vanishing_of_t_entries (R %ₘ G) (R' %ₘ G) := by
  constructor
  · convert dvd_sub h.1 (dvd_modByMonic_sub R G) using 1
    ring
  · convert dvd_sub h.2 (dvd_modByMonic_sub R' G) using 1
    ring

private theorem coeff_wise_mod_decomposition (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have key (f : K[X] → K[X]) (hf : f 0 = 0) (i : ℕ) :
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hi
    · rfl
    · rw [not_not.mp hi, hf]
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, key (· % h) (by simp)⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, key (· / h) (by simp), key (· % h) (by simp)]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem mod_reduced_poly_bound {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]}
    (hu : u.natDegree < N) (hρ : ∀ i, ρ.coeff i = u.coeff i % h) :
    weighted_degree_bound_root_height_bound_homogenization_3 a (h.natDegree + a * N - a - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := fun h0 => hi (by rw [hρ, h0, EuclideanDomain.zero_mod])
  have epsilon_bound_v2 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (le_natDegree_of_ne_zero hui).trans_lt hu
  have total_coeff_degree : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ h.natDegree := by
    exact_mod_cast natDegree_lt_natDegree hi (hρ i ▸ degree_mod_lt _ hh)
  nlinarith [mul_le_mul_of_nonneg_left epsilon_bound_v2 (Int.natCast_nonneg a)]

private theorem norm_has_inverse {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  classical
  let b := Module.Free.chooseBasis R S
  set χ := (Algebra.leftMulMatrix b x).charpoly
  have hχ : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex R S) * aeval x χ.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add χ)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card (Module.Free.ChooseBasisIndex R S)) * e

private theorem coprime_bezout_mod {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G)
    (hH : ¬ G ∣ H) : ∃ h : K[X], h ≠ 0 ∧ ∃ lattice_reindexing_linear_maps : K[X][X], G ∣ C h - H * lattice_reindexing_linear_maps := by
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rwa [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
  · obtain ⟨y, hy⟩ := norm_has_inverse (R := K[X]) (AdjoinRoot.mk G H)
    obtain ⟨lattice_reindexing_linear_maps, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨lattice_reindexing_linear_maps, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem weighted_degree_bound_root_height_bound_homogenization_3.iterated_mod_degree_shift {a N : ℕ} {G u : K[X][X]} {n : ℤ}
    (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) (hG : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N) G) :
    weighted_degree_bound_root_height_bound_homogenization_3 a (n + a * N - a - 1) (iterated_mod_degree_shift G u) :=
  weighted_degree_bound_root_height_bound_homogenization_3.sub_2 ((hG.valuation_derivative_shifted.mul hu.valuation_derivative).mono (by linarith))
    ((hG.valuation_derivative.mul hu.valuation_derivative_shifted).mono (by linarith))

private theorem remainder_growth_from_divisibility {a N : ℕ} {G Y Z : K[X][X]} {h : K[X]} {n : ℤ}
    (hG : G.Monic) (hN : G.natDegree = N) (hwG : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N) G) (hh : h ≠ 0)
    (hd : G ∣ C h * Y - Z) (morphism_evaluation_at_points : weighted_degree_bound_root_height_bound_homogenization_3 a n Z) : weighted_degree_bound_root_height_bound_homogenization_3 a (n - h.natDegree) (Y %ₘ G) := by
  have e : C h * (Y %ₘ G) = Z %ₘ G := by
    rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (weighted_degree_bound_root_height_bound_homogenization_3.valuation_mod_div hG hN hwG morphism_evaluation_at_points).1
  rw [← e] at hw
  exact (weighted_degree_bound_root_height_bound_homogenization_3.valuation_const_mul_iff_valuation_properties_3 hh).mp (hw.mono (by linarith))

end

theorem main_existence_theorem_root_height_bound_homogenization {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : setup_conditions_root_height_bound_homogenization p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {t0 s0 t1 : K} (h_min_spec : eval_pair_root_height_bound_homogenization G t0 s0 = 0) (hΔ : Δ.eval t0 ≠ 0) :
    ∃ q qs vanishing_of_t_entries R R' : K[X][X], divisibility_pair p G b c Δ q qs vanishing_of_t_entries R R' ∧
      degree_bound_pair p a N (ceil_ratio_p_over_4N p N : ℤ) R R' ∧
      eval_pair_root_height_bound_homogenization R t0 s0 + eval_pair_root_height_bound_homogenization R' t0 s0 * t1 ≠ 0 := by
  obtain ⟨q, qs, vanishing_of_t_entries, R, R', hrep, ⟨h_partial_choice, vanishing_pair⟩, hR'⟩ := existence_of_factorization_with_irreducible_remainder hA hp
  have imaginary_part_inequality : (1 : ℤ) ≤ a := by exact_mod_cast hA.one_le
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.two_le
  have haN : (1 : ℤ) ≤ a * N - a := by nlinarith
  have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := (Fact.out : p.Prime).pos; omega
  have hk : ((ceil_ratio_p_over_4N p N + 2 * a * N : ℕ) : ℤ) =
      ceil_ratio_p_over_4N p N + 2 * a * N := by push_cast; ring
  rw [hk] at h_partial_choice vanishing_pair
  have ad_Z_nilpotent_and_orthogonality : weighted_degree_bound_root_height_bound_homogenization_3 a ((p - 1 : ℕ) : ℤ) (c_x_pow_p_minus_one p : K[X][X]) := by
    have := weighted_degree_bound_root_height_bound_homogenization_3.valuation_monomial_valuation_properties_3 (K := K) (a := a) (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have dioph_bound := (h_partial_choice.iterated_mod_degree_shift hA.valuation_property_2).sub_2
    (((hA.valuation_property_2.valuation_derivative_shifted.mul ad_Z_nilpotent_and_orthogonality).mul vanishing_pair).mono (by linarith))
  have composition_degree_eq := vanishing_pair.iterated_mod_degree_shift hA.valuation_property_2
  have moller_formula := hrep.iterated_mod_degree_shift hA
  obtain ⟨h, hh, lattice_reindexing_linear_maps, hHs⟩ := coprime_bezout_mod hA.monic hA.irreducible
    (nondivisibility_wronskian_identity hA hp hR')
  have wronskian_valuation_bounds_2 : G ≠ 1 := fun e => by
    have h1 := hA.natDegree_eq
    rw [e, natDegree_one] at h1
    have := hA.two_le
    omega
  have total_coeff_degree (u : K[X][X]) : (u %ₘ G).natDegree < N :=
    hA.natDegree_eq ▸ natDegree_modByMonic_lt u hA.monic wronskian_valuation_bounds_2
  obtain ⟨m1, product_triple_le, hA1, rho_cont_diff⟩ :=
    coeff_wise_mod_decomposition h ((C (Δ ^ p) * lattice_reindexing_linear_maps * R') %ₘ G)
  obtain ⟨double_poly_map, rho_eq_s_on_G2, hA2, h_pow_bound_4⟩ :=
    coeff_wise_mod_decomposition h ((-(C (Δ ^ p) * lattice_reindexing_linear_maps * iterated_mod_degree_shift G R')) %ₘ G)
  have coeff_mod_bound := mod_reduced_poly_bound (a := a) hh (total_coeff_degree _) rho_cont_diff
  have h_coeff_bound_9 := mod_reduced_poly_bound (a := a) hh (total_coeff_degree _) h_pow_bound_4
  have d1 : G ∣ C h * m1 + product_triple_le - C (Δ ^ p) * lattice_reindexing_linear_maps * R' := hA1 ▸ dvd_modByMonic_sub _ _
  have d2 : G ∣ C h * double_poly_map + rho_eq_s_on_G2 + C (Δ ^ p) * lattice_reindexing_linear_maps * iterated_mod_degree_shift G R' := by
    simpa only [hA2, sub_neg_eq_add] using dvd_modByMonic_sub
      (-(C (Δ ^ p) * lattice_reindexing_linear_maps * iterated_mod_degree_shift G R')) G
  have poly_f := ((trivial_root_height_bound_homogenization.add (moller_formula.le_mul_left_mono (-m1))).add (hrep.le_mul_left_mono (-double_poly_map))).val_mod_x
  set extended_derivation_iterated_derivations_taylor_expansion := iterated_mod_degree_shift G R - derivative G * c_x_pow_p_minus_one p * R'
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * extended_derivation_iterated_derivations_taylor_expansion + -double_poly_map * R) - (product_triple_le * extended_derivation_iterated_derivations_taylor_expansion + rho_eq_s_on_G2 * R) := by
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs (C (Δ ^ p)))
      (dvd_mul_of_dvd_right d1 extended_derivation_iterated_derivations_taylor_expansion)) (dvd_mul_of_dvd_right d2 R) using 1
    ring
  have formalDerivative2 : G ∣ C h * (0 + -m1 * iterated_mod_degree_shift G R' + -double_poly_map * R') -
      (product_triple_le * iterated_mod_degree_shift G R' + rho_eq_s_on_G2 * R') := by
    convert dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 (iterated_mod_degree_shift G R')))
      (dvd_mul_of_dvd_right d2 R') using 1
    ring
  have h_degree_bound_11 := remainder_growth_from_divisibility hA.monic hA.natDegree_eq hA.valuation_property_2 hh dX
    ((coeff_mod_bound.mul dioph_bound).add ((h_coeff_bound_9.mul h_partial_choice).mono (by linarith)))
  have remainder_degree_bound := remainder_growth_from_divisibility hA.monic hA.natDegree_eq hA.valuation_property_2 hh formalDerivative2
    ((coeff_mod_bound.mul composition_degree_eq).add ((h_coeff_bound_9.mul vanishing_pair).mono (by linarith)))
  by_cases boolean_component_weight : eval_pair_root_height_bound_homogenization R t0 s0 + eval_pair_root_height_bound_homogenization R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, vanishing_of_t_entries, R, R', hrep, ⟨h_partial_choice.mono (by linarith), vanishing_pair.mono (by linarith)⟩, boolean_component_weight⟩
  by_cases h_forall_k_j : eval_pair_root_height_bound_homogenization extended_derivation_iterated_derivations_taylor_expansion t0 s0 + eval_pair_root_height_bound_homogenization (iterated_mod_degree_shift G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, moller_formula, ⟨dioph_bound.mono (by linarith), composition_degree_eq.mono (by linarith)⟩, h_forall_k_j⟩
  refine ⟨_, _, _, _, _, poly_f, ⟨h_degree_bound_11.mono (by linarith), remainder_degree_bound.mono (by linarith)⟩, ?_⟩
  rw [eval_mod_poly_eq h_min_spec, eval_mod_poly_eq h_min_spec]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [eval_pair_root_height_bound_homogenization, eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_zero] at hz boolean_component_weight h_forall_k_j
  linear_combination hz + ((m1.eval (C s0)).eval t0) * h_forall_k_j + ((double_poly_map.eval (C s0)).eval t0) * boolean_component_weight

end multivariate_polynomial_homogeneous.heights_valuations_kahler
