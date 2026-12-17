import Proofs.weighted_homogenization_witt
import Proofs.weighted_homogeneity_operators
import Proofs.poly_derivative_coefficients
import Proofs.homogeneous_poly_decomposition

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

section Level
variable {K : Type} [Field K]

private theorem rename_preserves_weighted_homogeneity_root_height_bound_homogenization_3 {σ τ R M : Type} [CommRing R] [AddCommMonoid M]
    {w : τ → M} {f : σ → τ} {φ : MvPolynomial σ R} {m : M}
    (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra kernel_nonzero
  refine hd (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_)
  by_contra hu0
  exact kernel_nonzero (by rw [← hu, weight_map_domain_formula]; exact h hu0)

private theorem preserves_weighted_homogeneity {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (weight_vector_a_root_height_bound_homogenization a j : ℤ)) e) :
    (lift_to_power_ring K h).IsWeightedHomogeneous (fun v => (combined_weight a p v : ℤ)) e := by
  have hw : (fun v => (combined_weight a p v : ℤ)) ∘ (fun j : Fin 3 => (j, (0 : Fin 2))) =
      fun j => (weight_vector_a_root_height_bound_homogenization a j : ℤ) := by
    funext j
    simp [combined_weight]
  exact rename_preserves_weighted_homogeneity_root_height_bound_homogenization_3 (hw ▸ hh)

private theorem commutes_with_pderiv_first (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (lift_to_power_ring K h) =
      lift_to_power_ring K (MvPolynomial.pderiv i h) := by
  unfold lift_to_power_ring
  exact MvPolynomial.pderiv_rename (f := fun j : Fin 3 => (j, (0 : Fin 2)))
    (fun _ _ e => congrArg Prod.fst e) i h

private theorem pderiv_second_is_zero (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (lift_to_power_ring K h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [lift_to_power_ring]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf => simp [lift_to_power_ring, Derivation.leibniz, hf, MvPolynomial.pderiv_X] at hf ⊢

private theorem equals_pderiv (p : ℕ) (h : MvPolynomial (Fin 3) K) :
    pderiv_difference_derivation p K (lift_to_power_ring K h) = lift_to_power_ring K (MvPolynomial.pderiv 1 h) := by
  rw [partial_derivative_formula, commutes_with_pderiv_first, pderiv_second_is_zero, mul_zero, sub_zero]

private theorem sum_formula_root_height_bound_homogenization (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (h_bound_22 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1)
      - f ^ (p - 1) * MvPolynomial.pderiv j f) :
    pderiv_difference_derivation p K (∑ j, lift_to_power_ring K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) +
      lift_to_power_ring K C0) = -(lift_to_power_ring K f ^ (p - 1) * pderiv_difference_derivation p K (lift_to_power_ring K f)) := by
  have house_pow_le_pow_house (u : mv_poly_fin3_fin2_root_height_bound_homogenization K) (v) : MvPolynomial.pderiv v (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [equals_pderiv, partial_derivative_formula]
  simp only [map_add, Derivation.leibniz, commutes_with_pderiv_first, pderiv_second_is_zero, h_bound_22,
    map_pow, MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, house_pow_le_pow_house]
  simp [lift_to_power_ring]
  ring

end Level

section Point
variable {K : Type} [Field K]

theorem derivative_coeff_vanishes_above_degree_root_height_bound_homogenization {a N : ℕ} {G : (bounded_height_framework.D.analytic_growth_bounds K)[X]}
    (hG : bounded_height_framework.D.monic_homogeneous_degree_condition a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 :=
  derivative_coeff_vanishes_high_degree hG hi

private theorem eval_homogeneous_decompose {φ : bounded_height_framework.D.analytic_growth_bounds K} {n : ℕ} (hφ : φ.IsHomogeneous n)
    {x0 : K} (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n :=
    (finsupp_weight_fin_two d).symm.trans <| hφ <| MvPolynomial.mem_support_iff.1 hd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

private theorem eval2_homogeneous_decompose {H : (bounded_height_framework.D.analytic_growth_bounds K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K}
    (hx : x0 ≠ 0) (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (mem_support_iff.1 hi)
  rw [eval_homogeneous_decompose hh hx, ← Nat.sub_add_cancel hle, pow_add, mul_pow, ← pow_mul,
    Nat.add_sub_cancel]
  ring

private theorem evalRingHom_comp_aeval_eq_eval (t0 : K) :
    (evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] :=
  MvPolynomial.ringHom_ext (fun c => by simp) fun i => by fin_cases i <;> simp

theorem eval_univariate_eq_mvpolynomial (Δ : bounded_height_framework.D.analytic_growth_bounds K) (t0 : K) : (aeval_delta_to_polynomial Δ).eval t0
    = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (evalRingHom_comp_aeval_eq_eval t0) Δ

private theorem eval2_composition_identity (H : (bounded_height_framework.D.analytic_growth_bounds K)[X]) (t0 s0 : K) :
    eval_pair_root_height_bound_homogenization (alg_hom_option_elim H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [eval_pair_root_height_bound_homogenization, alg_hom_option_elim, eval_map, ← coe_evalRingHom, hom_eval₂, evalRingHom_comp_aeval_eq_eval,
    coe_evalRingHom, eval_C]

private theorem mvpolynomial_eval (ξ : Fin 3 × Fin 2 → K) (H : (bounded_height_framework.D.analytic_growth_bounds K)[X]) :
    MvPolynomial.eval ξ (lift_to_power_ring K (eval_G_at_X1 H)) =
      H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [lift_to_power_ring, MvPolynomial.eval_rename, eval_G_at_X1, hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval_rename]
    rw [show (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2] = ![ξ (0, 0), ξ (2, 0)]
      from funext fun i => by fin_cases i <;> rfl]
  · simp

private theorem pderiv_rename_zero_root_height_bound_homogenization (c : bounded_height_framework.D.analytic_growth_bounds K) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X]

private theorem pderiv_eq_derivative (H : (bounded_height_framework.D.analytic_growth_bounds K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (eval_G_at_X1 H) = eval_G_at_X1 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [eval_G_at_X1, eval₂_add, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [eval_G_at_X1, eval_G_at_X1, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_rename_zero_root_height_bound_homogenization, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring

end Point

theorem main_frobenius_congruence {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N : ℕ}
    {index_type_a_index_type_construction : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K} {b : K[X][X]}
    (hL : main_hypothesis_structure_root_height_bound_homogenization p K a N index_type_a_index_type_construction C0)
    (hw : (eval_G_at_X1 index_type_a_index_type_construction).IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) (a * N))
    (hA : setup_conditions_root_height_bound_homogenization p a N (alg_hom_option_elim (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))) b
      (aeval_C0_to_bivariate C0)
      (aeval_delta_to_polynomial (bounded_height_framework.D.project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom)) (derivative
        (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))))))
    (hΔ : (bounded_height_framework.D.project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom)) (derivative (index_type_a_index_type_construction.map
      (MvPolynomial.map witt_constant_coeff_ring_hom)))).IsHomogeneous (a * N * (N - 1)))
    (ξ : Fin 3 × Fin 2 → K) :
    pderiv_difference_derivation p K (witt_coefficient_extraction_root_height_bound_homogenization p K index_type_a_index_type_construction 1) = -(lift_to_power_ring K (eval_G_at_X1 (index_type_a_index_type_construction.map
      (MvPolynomial.map witt_constant_coeff_ring_hom))) ^ (p - 1) *
      pderiv_difference_derivation p K (lift_to_power_ring K (eval_G_at_X1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))))) ∧
    (pderiv_difference_derivation p K (lift_to_power_ring K (eval_G_at_X1 (index_type_a_index_type_construction.map
      (MvPolynomial.map witt_constant_coeff_ring_hom))))).IsWeightedHomogeneous
      (combined_weight a p) (a * (N - 1)) ∧
    (lift_to_power_ring K (eval_G_at_X1 (index_type_a_index_type_construction.map
      (MvPolynomial.map witt_constant_coeff_ring_hom)))).IsWeightedHomogeneous (combined_weight a p) (a * N) ∧
    (witt_coefficient_extraction_root_height_bound_homogenization p K index_type_a_index_type_construction 1).IsWeightedHomogeneous (combined_weight a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (lift_to_power_ring K (eval_G_at_X1 (index_type_a_index_type_construction.map
      (MvPolynomial.map witt_constant_coeff_ring_hom)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (bounded_height_framework.D.project_x (index_type_a_index_type_construction.map
        (MvPolynomial.map witt_constant_coeff_ring_hom)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))))
          ≠ 0 →
      eval_pair_root_height_bound_homogenization (alg_hom_option_elim (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))) (ξ (2, 0) / ξ (0, 0)) (ξ
        (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (aeval_delta_to_polynomial (bounded_height_framework.D.project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom)) (derivative
        (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))))).eval (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (pderiv_difference_derivation p K (lift_to_power_ring K (eval_G_at_X1 (index_type_a_index_type_construction.map
        (MvPolynomial.map witt_constant_coeff_ring_hom))))) ≠ 0) := by
  set G := index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom)
  obtain ⟨_, _, _, hD⟩ := hL.h_frobenius_lift
  have hN : 1 ≤ N := by have := hD.two_le; omega
  have hG := hD.monic_homog_deg_cond
  have logHeight_nat_bound := map_commutes_root_height_bound_homogenization (witt_constant_coeff_ring_hom (p := p) (K := K)) index_type_a_index_type_construction
  have hf : (MvPolynomial.map witt_constant_coeff_ring_hom (eval_G_at_X1 index_type_a_index_type_construction)).IsWeightedHomogeneous
      (fun j => (weight_vector_a_root_height_bound_homogenization a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (weighted_homogeneous_nat_to_int_cast _ _ _).2 fun d hd => hw ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have implies_sum_bounds : witt_coefficient_extraction_root_height_bound_homogenization p K index_type_a_index_type_construction 1 = ∑ j, lift_to_power_ring K (MvPolynomial.pderiv j
      (MvPolynomial.map witt_constant_coeff_ring_hom (eval_G_at_X1 index_type_a_index_type_construction)) ^ p) * MvPolynomial.X (j, 1) +
      lift_to_power_ring K C0 := hL.eval_witt_gen
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← logHeight_nat_bound, implies_sum_bounds]
    exact sum_formula_root_height_bound_homogenization p _ C0 hL.pderiv_j_c0
  · rw [← logHeight_nat_bound, equals_pderiv, ← weighted_homogeneous_nat_to_int_cast]
    convert preserves_weighted_homogeneity (p := p) (partial_derivative_shifts_weighted_degree hf 1) using 1
    simp [weight_vector_a_root_height_bound_homogenization, Nat.cast_sub hN]
    ring
  · rw [← logHeight_nat_bound, ← weighted_homogeneous_nat_to_int_cast]
    exact preserves_weighted_homogeneity hf
  · rw [implies_sum_bounds, ← weighted_homogeneous_nat_to_int_cast]
    refine (weighted_homogeneous_finset_sum_multivariate_polynomial_homogeneous _ _ fun j _ => ?_).add
      (preserves_weighted_homogeneity ((weighted_homogeneous_nat_to_int_cast _ _ _).2
        hL.mem_implies_is_weighted_homogeneous))
    convert (preserves_weighted_homogeneity (p := p)
      ((partial_derivative_shifts_weighted_degree hf j).pow p)).mul
      (MvPolynomial.isWeightedHomogeneous_X K (fun v => (combined_weight a p v : ℤ)) (j, 1))
      using 1
    simp [combined_weight]
    ring
  · intro h0 hx cone_delta_ne_zero
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have power_series_homogenized_eval : ∀ i, G.coeff i ≠ 0 → (G.coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have epsilon_bound_v2 : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      exact ⟨Nat.mul_sub a N i ▸ hG.hom i epsilon_bound_v2, Nat.mul_le_mul_left a epsilon_bound_v2⟩
    have h_entropy_bound_5 : ∀ i, (derivative G).coeff i ≠ 0 →
        ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧ a * i ≤ a * (N - 1) :=
      fun i hi => ⟨derivative_coeff_weighted_homogeneous hG i,
        not_lt.1 fun h => hi (derivative_coeff_vanishes_high_degree hG h)⟩
    have hat : eval_pair_root_height_bound_homogenization (alg_hom_option_elim G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [mvpolynomial_eval, hy, eval2_homogeneous_decompose power_series_homogenized_eval hx] at h0
      rw [eval2_composition_identity]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (aeval_delta_to_polynomial (bounded_height_framework.D.project_x G (derivative G))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [eval_univariate_eq_mvpolynomial]
      rw [eval_homogeneous_decompose hΔ hx] at cone_delta_ne_zero
      exact right_ne_zero_of_mul cone_delta_ne_zero
    refine ⟨hat, hd, ?_⟩
    rw [equals_pderiv, pderiv_eq_derivative, mvpolynomial_eval, hy,
      eval2_homogeneous_decompose h_entropy_bound_5 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← eval2_composition_identity, alg_hom_option_elim, ← derivative_map, ← alg_hom_option_elim]
    obtain ⟨q, hq⟩ := hA.divisibility_condition
    have hE := congrArg (fun u : K[X][X] => eval_pair_root_height_bound_homogenization u (ξ (2, 0) / ξ (0, 0))
      (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [eval_pair_root_height_bound_homogenization, eval_sub, eval_mul, eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end multivariate_polynomial_homogeneous.heights_valuations_kahler
