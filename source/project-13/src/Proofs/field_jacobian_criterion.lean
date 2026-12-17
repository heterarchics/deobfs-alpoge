import Proofs.etale_point_height_bound
import Proofs.nonarchimedean_valuation_lemmas
import Proofs.nonarchimedean_valuation_step
import Proofs.monic_pseudo_remainder_roots
import Proofs.polynomial_derivative_truncation
import Proofs.factorial_coefficient_height
import Proofs.unit_poly_coeff_bounds

namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial bounded_height_framework.One bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

private theorem main_theorem_from_hypotheses_field_jacobian_criterion_main (hU : power_series_order) (hT : hasse_deriv_taylor_vanishing) (hN : comp_linear_taylor)
    (hP : group_one_implication)
    (hC : nonarchimedean_integer_valuation) (h₂ : root_valuation_from_polynomial) (h₃ : linear_combination_valuation_bound_field_jacobian_criterion_main) (hS : nonarchimedean_valuation_bounds_2) :
        main_implication_chain_1_field_jacobian_criterion_main := by
  intro cone_element_from_finset hSp hB L _ _ _ w d n q N ρ g x hn hg total_coeff_degree hx hx0 hsym hq h_q_in_omega_set hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp cone_element_from_finset hU) h₂ h₃
  have base : root_valuation_property_field_jacobian_criterion_main w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, root_valuation_property_field_jacobian_criterion_main w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg total_coeff_degree (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem main_implication_chain_one_field_jacobian_criterion_main : main_implication_chain_1_field_jacobian_criterion_main :=
  main_theorem_from_hypotheses_field_jacobian_criterion_main monic_root_nonzero_constant_nonarchimedean_height_main_2 hasse_deriv_sum_identity_nonarchimedean_height_main_3 taylor_instance namespace_exists_schanuel_height_assembly nonarchimedean_coprime_valuation_result root_valuation_from_polynomial_result
      linear_combination_valuation_bound_result main_theorem_implication_chain_instance

end bounded_height_framework.field_jacobian_criterion_main

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial bounded_height_framework.One
open bounded_height_framework.One.vandermonde_dual_numbers (vandermonde_monic_degree vandermonde_map_ring_hom_vandermonde_dual_numbers roots_of_split_product filter_card_eq_multiset_count
  multiset_map_eq_implies_permutation ideal_all_coeffs triv_sq_zero_ext_power_series_truncation dual_number_eval_snd dual_number_inr_eq_eps_mul_inl)

namespace vandermonde_dual_numbers

theorem charpoly_eq_lmul_charpoly {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    {d : ℕ} (x₀ : F) (hd : Module.finrank k F = d) :
    monic_poly_from_coeffs_hensel_lift_main_2 (charpoly_coeff_vector k d x₀) = (Algebra.lmul k F x₀).charpoly := by
  have hm := LinearMap.charpoly_monic (Algebra.lmul k F x₀)
  have hn : (Algebra.lmul k F x₀).charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, hd]
  conv_rhs => rw [hm.as_sum, hn]
  rw [monic_poly_from_coeffs_hensel_lift_main_2, ← Fin.sum_univ_eq_sum_range
      (fun i => C ((Algebra.lmul k F x₀).charpoly.coeff i) * X ^ i) d]
  rfl

theorem basis_matrix_factorization {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L]
    [Algebra k L]
    {d : ℕ} (σ : Fin d → (F →ₐ[k] L)) (e : Module.Basis (Fin d) k F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap k L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ l, σ i (e l) * algebraMap k L (e.repr (x * e j) l) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

theorem embedding_matrix_nonsingular_vandermonde_charpoly_embeddings {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L))
    (e : Module.Basis (Fin d) k F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex k L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two k L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap k L)] at h
  exact Algebra.discr_not_zero_of_basis k e ((algebraMap k L).injective h)

theorem charpoly_lmul_factors {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (x : F)
    (hd : Module.finrank k F = d) :
    (Algebra.lmul k F x).charpoly.map (algebraMap k L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) k F := Module.finBasisOfFinrankEq k F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (embedding_matrix_nonsingular_vandermonde_charpoly_embeddings σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap k L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← basis_matrix_factorization (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul k F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]

end vandermonde_dual_numbers

open vandermonde_dual_numbers in
theorem main_implication_chain_two_field_jacobian_criterion_main : vandermonde_dual_numbers := by
  intro main_implication_2 h_intro_var k F L _ _ _ _ _ _ _ _ _ d x₀ σ u γ hd h_min_bound
  classical
  set t := charpoly_coeff_vector k d x₀ with ht
  set U : k[X] := ∑ l, C (u l) * X ^ (l : ℕ) with hU
  set G : (PowerSeries L)[X] := monic_poly_from_coeffs_hensel_lift_main_2 (fun l => PowerSeries.map (algebraMap k L) (γ l)) with hG
  have g_in_closure : (monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap k L) = ∏ i, (X - C (σ i x₀)) := by
    rw [ht, charpoly_eq_lmul_charpoly x₀ hd, charpoly_lmul_factors σ x₀ hd]
  have hsym : ∀ s ∈ hasse_derivative_list d G, PowerSeries.coeff 0 s = 0 → s = 0 := by
    intro s hs h0
    let φ : PowerSeries k →ₐ[ℚ] PowerSeries L := (PowerSeries.map (algebraMap k L)).toRatAlgHom
    have hmem : s ∈ reversed_hasse_list (φ ∘ γ) := List.mem_append_left _ hs
    rw [main_implication_2.1 _ _ φ d γ] at hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    have rational_in_zmultiples_implies_zero : PowerSeries.coeff 0 f = 0 := by
      apply (algebraMap k L).injective
      simpa [φ] using h0
    rw [h_min_bound.2 f hf rational_in_zmultiples_implies_zero, map_zero]
  obtain ⟨a, w_analytic_at, -, h_c_prime⟩ := h_intro_var L d G (vandermonde_monic_degree _).1 (vandermonde_monic_degree _).2 hsym
  have hconst : ∏ j, (X - C (PowerSeries.coeff 0 (a j))) = ∏ i, (X - C (σ i x₀)) := by
    have h := congrArg (Polynomial.map (PowerSeries.constantCoeff (R := L))) w_analytic_at
    have h1 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (algebraMap k L) (γ l)) =
        algebraMap k L (t l) :=
      fun l => by rw [← (h_min_bound.1 l).1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
                    PowerSeries.coeff_map]
    rw [hG, vandermonde_map_ring_hom_vandermonde_dual_numbers] at h
    simp only [h1] at h
    rw [← g_in_closure, vandermonde_map_ring_hom_vandermonde_dual_numbers, h]
    simp [Polynomial.map_prod]
  have hroots : Multiset.map (fun j => PowerSeries.coeff 0 (a j)) Finset.univ.val =
      Multiset.map (fun i => σ i x₀) Finset.univ.val := by
    rw [← roots_of_split_product, hconst, roots_of_split_product]
  obtain ⟨e, he⟩ := multiset_map_eq_implies_permutation _ _ hroots.symm
  refine ⟨fun i => a (e i), ?_, fun i => ⟨he i, ?_⟩⟩
  · rw [w_analytic_at]
    exact (Equiv.prod_comp e fun j => X - C (a j)).symm
  set y := σ i x₀ with hy
  set m := rootMultiplicity x₀ ((monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap k F)) with hm
  have h_support_finite_2 : m = Multiset.count y (Multiset.map (fun i => σ i x₀) Finset.univ.val) := by
    rw [← roots_of_split_product, ← g_in_closure, count_roots, hm,
      eq_rootMultiplicity_map (σ i : F →+* L).injective x₀, Polynomial.map_map]
    congr 2
    exact (σ i).comp_algebraMap
  have hm1 : 1 ≤ m := by
    rw [h_support_finite_2]
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have hdvd : (X - C (a (e i))) ^ m ∣ G := by
    rw [w_analytic_at, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => PowerSeries.coeff 0 (a j) = y)]
    refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
    have h : ∀ j ∈ Finset.univ.filter (fun j => PowerSeries.coeff 0 (a j) = y),
        X - C (a j) = X - C (a (e i)) := fun j hj => by
      rw [h_c_prime j (e i) ((Finset.mem_filter.1 hj).2.trans (he i).symm)]
    rw [Finset.prod_congr rfl h, Finset.prod_const,
        filter_card_eq_multiset_count (fun j => PowerSeries.coeff 0 (a j)) y,
      hroots, ← h_support_finite_2]
  have bounded_integral_power_and_root : eval (a (e i)) (hasseDeriv (m - 1) G) = 0 := by
    have h_min_spec : G ≠ 0 := (vandermonde_monic_degree _).1.ne_zero
    have hlt : m - 1 < rootMultiplicity (a (e i)) G := by
      have := (le_rootMultiplicity_iff h_min_spec).2 hdvd
      omega
    have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [← factorial_smul_hasseDeriv, IsRoot.def, LinearMap.smul_apply, eval_smul,
        nsmul_eq_mul] at h1
    have kernel_nonzero : ((m - 1).factorial : PowerSeries L) ≠ 0 := fun h => by
      have h2 := congrArg (PowerSeries.coeff 0) h
      simp [Nat.factorial_ne_zero] at h2
    exact (mul_eq_zero.1 h1).resolve_left kernel_nonzero
  have h_map_eq_meet : G.map (ideal_all_coeffs L) =
      ((monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) +
        C DualNumber.eps * (U.map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) := by
    have h1 : ∀ l, ideal_all_coeffs L (PowerSeries.map (algebraMap k L) (γ l)) =
        TrivSqZeroExt.inl (algebraMap k L (t l)) + DualNumber.eps * TrivSqZeroExt.inl
            (algebraMap k L (u l)) :=
      fun l => by rw [triv_sq_zero_ext_power_series_truncation, PowerSeries.coeff_map, PowerSeries.coeff_map, (h_min_bound.1 l).1,
                    (h_min_bound.1 l).2,
        dual_number_inr_eq_eps_mul_inl]
    rw [hG, vandermonde_map_ring_hom_vandermonde_dual_numbers, vandermonde_map_ring_hom_vandermonde_dual_numbers, vandermonde_map_ring_hom_vandermonde_dual_numbers, hU]
    simp only [h1, monic_poly_from_coeffs_hensel_lift_main_2, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X,
        map_C, C_add, C_mul,
      Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [TrivSqZeroExt.inlHom_apply]
    ring
  have hfo := congrArg (fun z => (ideal_all_coeffs L z).snd) bounded_integral_power_and_root
  simp only [map_zero, TrivSqZeroExt.snd_zero] at hfo
  rw [← eval_map_apply, ← hasseDeriv_map, h_map_eq_meet, triv_sq_zero_ext_power_series_truncation, he i, map_add, ← smul_eq_C_mul,
      map_smul,
    smul_eq_C_mul, hasseDeriv_map (TrivSqZeroExt.inlHom L L),
        hasseDeriv_map (TrivSqZeroExt.inlHom L L), dual_number_eval_snd,
    hasseDeriv_map, hasseDeriv_map, derivative_map,
    eval_map_algebraMap, eval_map_algebraMap] at hfo
  have hσ : ∀ P : k[X], aeval (σ i x₀) P = σ i (aeval x₀ P) :=
      fun P => aeval_algHom_apply (σ i) x₀ P
  rw [hσ, hσ] at hfo
  have hF0 : (monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap k F) ≠ 0 := ((vandermonde_monic_degree t).1.map _).ne_zero
  have hD : aeval x₀ (derivative (hasseDeriv (m - 1) (monic_poly_from_coeffs_hensel_lift_main_2 t))) ≠ 0 := by
    intro h0
    rw [← eval_map_algebraMap, ← derivative_map, ← hasseDeriv_map] at h0
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := F) 1 (m - 1))
        ((monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap k F))
    rw [LinearMap.comp_apply, hasseDeriv_one', show 1 + (m - 1) = m by omega, Nat.choose_one_right,
      LinearMap.smul_apply] at hcomp
    rw [hcomp, eval_smul, smul_eq_zero] at h0
    have h3 := eval_iterate_derivative_rootMultiplicity (p := (monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap k F))
        (t := x₀)
    rw [← hm, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul] at h3
    have h4 := eval_divByMonic_pow_rootMultiplicity_ne_zero x₀ hF0
    rw [← hm] at h4
    rcases h0 with h0 | h0
    · omega
    · rw [h0, smul_zero] at h3
      exact h4 (by simpa [Nat.factorial_ne_zero] using h3.symm)
  show PowerSeries.coeff 1 (a (e i)) =
    σ i (-aeval x₀ (hasseDeriv (m - 1) U) / aeval x₀ (derivative (hasseDeriv (m - 1) (monic_poly_from_coeffs_hensel_lift_main_2 t))))
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (σ i)).2 hD)]
  linear_combination hfo

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial NumberField bounded_height_framework.One

namespace polynomial_evaluation_bounds

theorem constant_coeff_aeval_commutes_polynomial_evaluation_bounds_2 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem linear_coeff_aeval_power_series {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp [PowerSeries.coeff_one]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
      Finset.sum_cons, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constant_coeff_aeval_commutes_polynomial_evaluation_bounds_2]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.aeval _), map_zero, mul_ite,
        mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

theorem existence_polynomial_approximation (hS : divisibility_height_bounds_2) {k L : Type} [Field k] [NumberField k] [Field L]
    [CharZero L] [Algebra k L]
    {d : ℕ} {t u : Fin d → k} {γ : Fin d → PowerSeries k} (hγ : power_series_initial_conditions t u γ) {s : PowerSeries L}
    (hs : s ∈ reversed_hasse_list (fun l => PowerSeries.map (algebraMap k L) (γ l))) :
    ∃ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s =
          algebraMap k L (MvPolynomial.aeval t f) ∧
        power_series_log_derivative_at_zero s = algebraMap k L (partial_derivative_log_ratio t u f) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap k L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries k) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap k L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap k L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : (fun l => PowerSeries.constantCoeff (γ l)) = t :=
    funext fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have k_nonneg_2 : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.aeval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constant_coeff_aeval_commutes_polynomial_evaluation_bounds_2, hc]
  have h_coeff_eq_4 : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l := by
    rw [linear_coeff_aeval_power_series, hc]
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap k L)).toRatAlgHom
      (MvPolynomial.aeval γ f)) =
      algebraMap k L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) :=
          fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, k_nonneg_2, map_eq_zero_iff _ (algebraMap k L).injective] at h0
    rw [hγ.2 _ hs₀ (k_nonneg_2.trans h0), map_zero]
  · rw [hm, k_nonneg_2]
  · rw [power_series_log_derivative_at_zero, hm, hm, k_nonneg_2, h_coeff_eq_4, partial_derivative_log_ratio, map_div₀]

theorem product_linear_factors_monic_roots {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem comp_one_minus_X_product_shift {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring

theorem extension_nonarchimedean_valuation (hE : bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly.absolute_value_extension) {F : Type} [Field F]
    [NumberField F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ,
        fun z => ?_,
      Or.inr fun n => ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_natCast]
      simp

theorem main_bound_valuation (hS : divisibility_height_bounds_2) (hA : power_series_factorization_lift_field_jacobian_criterion_main_3) (hR : root_valuation_bound_hensel_lift_transcendence) (hT : nonarchimedean_root_valuation_bound)
    (hC : p_adic_rational_exponent) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
        [Algebra k F]
    (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k)
    (hd : Module.finrank k F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (h_intro_b : power_series_initial_conditions (charpoly_coeff_vector k d x₀) u γ)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L) (w' : AbsoluteValue L ℝ)
    (group_morphism_eq_of_hom_eq : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n)
    (nonvanishing_log_representation : ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f)) ≤ 1) :
    w (ratio_mod_p x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (ratio_mod_p x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
        (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
          ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)) = N ^ (-e) ∧
            w (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f - ρ * e)) < 1) →
        w x₀ = 1 → w (ratio_mod_p x₀ u) < 1 := by
  let : Algebra k L := (ι.comp (algebraMap k F)).toAlgebra
  have hk : ∀ z : k, w' (algebraMap k L z) = w (algebraMap k F z) := fun z => group_morphism_eq_of_hom_eq _
  let alg_hom_lift : F →ₐ[k] L := { ι with commutes' := fun _ => rfl }
  have hcard : Fintype.card (F →ₐ[k] L) = d := (AlgHom.card k F L).trans hd
  obtain ⟨η, hη, h_coeff_eq_2⟩ := hA k F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd h_intro_b
  set i₀ := Fintype.equivFinOfCardEq hcard alg_hom_lift
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀, alg_hom_lift]
  have h_cc_nonzero : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(h_coeff_eq_2 i₀).1, hσ]
  have eta_le_one_2 : PowerSeries.coeff 1 (η i₀) = ι (ratio_mod_p x₀ u) := by rw [(h_coeff_eq_2 i₀).2, hσ]
  have hsym : ∀ s ∈ reversed_hasse_list (fun l => PowerSeries.map (algebraMap k L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (power_series_log_derivative_at_zero s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := existence_polynomial_approximation hS h_intro_b hs
    exact ⟨h0, by rw [hj, hk]; exact nonvanishing_log_representation f hf⟩
  obtain ⟨hm₁, hn₁, he₁⟩ := product_linear_factors_monic_roots η
  obtain ⟨hm₂, hn₂, he₂⟩ := product_linear_factors_monic_roots fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← comp_one_minus_X_product_shift, ← hη] at hm₂ hn₂ he₂
  have h_sym_2 := fun s hs => hsym s (List.mem_append_left _ hs)
  have sym_mem_right := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using h_cc_nonzero
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (ratio_mod_p x₀ u) := by
    simp [eta_le_one_2, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← h_cc_nonzero, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm
      (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (power_series_log_derivative_at_zero (η i₀)) = w (ratio_mod_p x₀ u) / w x₀ := by
    rw [power_series_log_derivative_at_zero, h_cc_nonzero, eta_le_one_2, map_div₀, group_morphism_eq_of_hom_eq, group_morphism_eq_of_hom_eq]
  have hj₂ : w' (power_series_log_derivative_at_zero (1 - η i₀)) = w (ratio_mod_p x₀ u) / w (1 - x₀) := by
    rw [power_series_log_derivative_at_zero, hy0, hy1, map_div₀, AbsoluteValue.map_neg, group_morphism_eq_of_hom_eq, group_morphism_eq_of_hom_eq]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, group_morphism_eq_of_hom_eq]
  refine ⟨?_, fun q hq h_q_in_omega_set hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx h_sym_2).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy sym_mem_right).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have h_val_lt_one_5 : w' (q : L) < 1 := by rw [← map_natCast ι, group_morphism_eq_of_hom_eq]; exact hwq
  have h_le_add_eq : IsNonarchimedean w' := by
    refine hna.resolve_right fun h => ?_
    have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [h q] at hwq
    linarith
  have h_factorization_3 : w' (d.factorial : L) = 1 :=
    nonarchimedean_coprime_valuation_result L w' q d.factorial hq h_le_add_eq h_val_lt_one_5 fun h =>
        absurd (hq.dvd_factorial.1 h) (not_le.2 h_q_in_omega_set)
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) h_le_add_eq h_factorization_3 h_sym_2
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) h_le_add_eq h_factorization_3 sym_mem_right
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun N ρ hN hρ hcong h_x_nonzero => ?_⟩
  have h_one_le_rho : w' (algebraMap k L ρ) ≤ 1 := by rw [hk]; exact hρ
  have hc : ∀ s ∈ hasse_derivative_list d (monic_poly_from_coeffs_hensel_lift_main_2 fun l => PowerSeries.map (algebraMap k L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = N ^ (-e) ∧
          w' (power_series_log_derivative_at_zero s - algebraMap k L ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := existence_polynomial_approximation hS h_intro_b (List.mem_append_left _ hs)
    have boolean_component_weight : MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 :=
        fun boolean_component_weight => hs0 (h0 (by rw [hc0, boolean_component_weight, map_zero]))
    obtain ⟨e, he0, he1⟩ := hcong f hf boolean_component_weight
    refine ⟨e, by rw [hc0, hk]; exact he0, ?_⟩
    rw [hj, ← map_intCast (algebraMap k L), ← map_mul, ← map_sub, hk]
    exact he1
  obtain ⟨e, -, he0, he1⟩ := hC L w' d d q N (algebraMap k L ρ) _ (η i₀) le_rfl hm₁ hn₁
      (he₁ i₀) hx h_sym_2 hq h_q_in_omega_set
    h_le_add_eq h_val_lt_one_5 hN h_one_le_rho hc
  rw [h_cc_nonzero, group_morphism_eq_of_hom_eq, h_x_nonzero] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by linarith)] at h
    have h_mem_cast : Real.log N ≠ 0 := (Real.log_pos hN).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' h_mem_cast
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, h_x_nonzero, div_one] at he1
  exact he1

end polynomial_evaluation_bounds

theorem main_implication_conclusion_field_jacobian_criterion_main : polynomial_evaluation_bounds := by
  intro hS hA hR hT hC k F _ _ _ _ _ w d x₀ u γ hd hx0 hx1 h_intro_b hw 𝒮 nonvanishing_log_representation
  obtain ⟨L, _, _, _, ι, w', group_morphism_eq_of_hom_eq, hna⟩ :=
    polynomial_evaluation_bounds.extension_nonarchimedean_valuation bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly.nonarchimedean_extension_to_alg_closed_nonarchimedean_height_main_2 w hw
  exact polynomial_evaluation_bounds.main_bound_valuation hS hA hR hT hC w x₀ u γ hd hx0 hx1 h_intro_b ι w' group_morphism_eq_of_hom_eq hna nonvanishing_log_representation

end bounded_height_framework.field_jacobian_criterion_main

end
