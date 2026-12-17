module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.weighted_homogeneous_decomp_2
public import Proofs.root_of_unity_cone_maps

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.graded_localization_algebra bounded_height_framework.ring_localization_derivation bounded_height_framework.gaussian_theta_transformations Fintype
open scoped Nat

variable {g M : ℕ}

section Bounds

variable {σ : Type}

private theorem monotone_nat {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : main_estimates_and_descent a P) : main_estimates_and_descent b P :=
  (bounded_poly_closure_properties_holds σ σ a b P P).1 hab h

private theorem scalar_mul_bounded_degree {a : ℕ} (m : ℕ) {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) :
    main_estimates_and_descent (m + a) (C (m : ℤ) * P) :=
  (bounded_poly_closure_properties_holds σ σ m a (C (m : ℤ)) P).2.2.2.2.2.2.1
    ((bounded_poly_closure_properties_holds σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)) hP

private theorem finite_sum_simultaneous_vanishing_lift {ι : Type} [Fintype ι] {a : ℕ} (p : ι → Prop) [DecidablePred p]
    (f : ι → MvPolynomial σ ℤ) (h : ∀ i, main_estimates_and_descent a (f i)) :
    main_estimates_and_descent (a + Fintype.card ι) (∑ i, if p i then f i else 0) := by
  refine ((bounded_poly_closure_properties_holds σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun i _ => ?_).1
  split_ifs
  · exact h i
  · exact (bounded_poly_closure_properties_holds σ σ a a 0 0).2.1

end Bounds

private theorem ring_hom_sum_fiber_decomposition {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (h_dense : A →+* B) (hv_snd : B →+* R) (pr : X → L) (f : X → A) (w : L → R) :
    ∑ p, hv_snd (h_dense (∑ x, if pr x = p then f x else 0)) * w p = ∑ x, hv_snd (h_dense (f x)) * w (pr x) := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [apply_ite h_dense, apply_ite hv_snd, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem derivation_quotient_wronskian_identity_simultaneous_vanishing_lift {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (D : Derivation B K K)
    (y : ι → K) {c : ι} (hc : y c ≠ 0) : ∀ (n : ℕ) (β : Fin n → ι),
    y c ^ (n + 2) * D (finsupp_single_sum y β / y c ^ n) =
      ∑ i, finsupp_single_sum y (Function.update β i c) * (y c * D (y (β i)) - y (β i) * D (y c))
  | 0, β => by simp [finsupp_single_sum]
  | n + 1, β => by
    have ih := derivation_quotient_wronskian_identity_simultaneous_vanishing_lift D y hc n (Fin.tail β)
    have hm : finsupp_single_sum y β = y (β 0) * finsupp_single_sum y (Fin.tail β) := by
      rw [finsupp_single_sum, Fin.prod_univ_succ]
      rfl
    have e : finsupp_single_sum y β / y c ^ (n + 1) = y (β 0) / y c * (finsupp_single_sum y (Fin.tail β) / y c ^ n) := by
      rw [hm]
      field_simp
      ring
    have key : y c ^ (n + 1 + 2) * (y (β 0) / y c * D (finsupp_single_sum y (Fin.tail β) / y c ^ n) +
        finsupp_single_sum y (Fin.tail β) / y c ^ n * D (y (β 0) / y c)) =
        y (β 0) * (y c ^ (n + 2) * D (finsupp_single_sum y (Fin.tail β) / y c ^ n)) +
        finsupp_single_sum y (Fin.tail β) * y c * (y c ^ 2 * D (y (β 0) / y c)) := by
      field_simp
      ring
    have h0 : finsupp_single_sum y (Function.update β 0 c) = y c * finsupp_single_sum y (Fin.tail β) := by
      rw [finsupp_single_sum, Fin.prod_univ_succ, Function.update_self, ← Fin.tail_update_zero β c]
      rfl
    have hs : ∀ i : Fin n, finsupp_single_sum y (Function.update β i.succ c) =
        y (β 0) * finsupp_single_sum y (Function.update (Fin.tail β) i c) := by
      intro i
      rw [finsupp_single_sum, Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm, ← Fin.tail_update_succ]
      rfl
    have hsum : ∑ i, y (β 0) * (finsupp_single_sum y (Function.update (Fin.tail β) i c) *
        (y c * D (y (Fin.tail β i)) - y (Fin.tail β i) * D (y c))) =
        ∑ i : Fin n, finsupp_single_sum y (Function.update β i.succ c) * (y c * D (y (β i.succ)) - y (β i.succ) * D (y c)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hs]
        simp only [Fin.tail]
        ring
    rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, key, ih, derivation_quotient_rule_graded_localization_algebra D (y (β 0)) hc, Fin.sum_univ_succ,
      h0, Finset.mul_sum, hsum]
    ring

theorem main_existence_bound_theorem_simultaneous_vanishing_lift {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hA : group_hypotheses_conjunction G) {s : ℕ} {T : ConeData g M}
    (hL : valid_params_simultaneous_vanishing_lift g M) (hs : cone_structure_simultaneous_vanishing_lift T s) {N : ℕ} (valuation_bound_submodule_2 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r)
    (P : structure_data_graded_localization_algebra (T.localization_away_type N k) (derivation_rank_kernel_structure g M) g (algebra_map_coefficient (g := g) M))
    (h_divides_2 : ∀ j f, P.deriv j f = derivation_for_index j f) (hPc : P.grading_map = evaluation_via_monomial_map M)
    (h_matrix_identity : P.volume = scaled_squared_generator g T.c) (c₀ : derivation_rank_kernel_structure g M) (n : ℕ) (hn : n ≤ G^[21] s)
    (E : Fin g → derivation_rank_kernel_structure g M) (j : Fin g) (β : Fin n → derivation_rank_kernel_structure g M) :
    ∃ (C : (Fin (n + 2) → derivation_rank_kernel_structure g M) → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (e m : ℕ),
      (∀ γ, main_estimates_and_descent (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m ∧ m ∣ (G^[10] s)! ∧
      algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.mk_n_pair m k) ^ e *
        (algebra_map_coefficient M c₀ ^ (n + 2) * P.field E j (finsupp_single_sum (algebra_map_coefficient (g := g) M) β / algebra_map_coefficient M c₀ ^ n)) =
        ∑ γ, algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (C γ)) * finsupp_single_sum (algebra_map_coefficient (g := g) M) γ := by
  classical
  choose Q hQb hQ using fun a => main_polynomial_identity_simultaneous_vanishing_lift hG hA hL hs k P h_divides_2 hPc h_matrix_identity E j a c₀
  set m : ℕ := 2 ^ g * ((G^[2] s)!) ^ 2 with hm
  set word : Fin n × (derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) → Fin (n + 2) → derivation_rank_kernel_structure g M :=
    fun x => Fin.append (Function.update β x.1 c₀) ![x.2.1, x.2.2] with h_intro_58
  have hgs : g ≤ s := by have := hs.level; omega
  have ext_2 : (G^[2] s)! ≤ G^[3] s := good_function_structure_probabilistic_independence_bounds.factorial_le_iterate_succ_iterate_growth_coefficient hG le_rfl
  have h_max_lt_chain : m ≤ G^[5] s := by
    have h2g : 2 ^ g ≤ G^[4] s := (pow_le_pow_right₀ (by norm_num) hgs).trans
      ((good_function_structure_probabilistic_independence_bounds.two_pow_le_next_iterate hG (i := 0) le_rfl).trans (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (by norm_num) le_rfl))
    have coord_projection_conv : ((G^[2] s)!) ^ 2 ≤ G^[4] s := by rw [sq]; exact good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG ext_2 ext_2
    exact good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG h2g coord_projection_conv
  have floor_log_pos : 0 < m := by positivity
  refine ⟨fun γ => ∑ x, if word x = γ then C (m : ℤ) * Q (β x.1) x.2 else 0, 2, m, fun γ => ?_, ?_, floor_log_pos,
    Nat.dvd_factorial floor_log_pos (h_max_lt_chain.trans (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (by norm_num) le_rfl)), ?_⟩
  · have hcard : Fintype.card (Fin n × (derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M)) ≤ G^[22] s := by
      rw [Fintype.card_prod (Fin n), Fintype.card_prod (derivation_rank_kernel_structure g M) (derivation_rank_kernel_structure g M), Fintype.card_fin]
      have hcc := hs.cardinality_bound_from_derivation_rank_parameter
      have h1 : card (derivation_rank_kernel_structure g M) * card (derivation_rank_kernel_structure g M) ≤ G^[21] s :=
        (Nat.mul_le_mul hcc hcc).trans ((good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG (i := 0) le_rfl le_rfl).trans
          (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (by norm_num) le_rfl))
      exact good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG hn h1
    have log_height_bound_2 : ∀ x : Fin n × (derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M),
        main_estimates_and_descent (G^[8] s) (C (m : ℤ) * Q (β x.1) x.2) := fun x =>
      monotone_nat (good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (h_max_lt_chain.trans (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (by norm_num) le_rfl)) le_rfl)
        (scalar_mul_bounded_degree m (hQb (β x.1) x.2))
    exact monotone_nat ((good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (show 8 ≤ 22 by norm_num) le_rfl) hcard).trans
      (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (by norm_num) le_rfl)) (finite_sum_simultaneous_vanishing_lift _ _ log_height_bound_2)
  · exact (show 2 ≤ 1000 by norm_num).trans ((good_function_structure_probabilistic_independence_bounds.thousand_le_double_iterate hG s).trans (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (by norm_num) le_rfl))
  · have h_finsupp_sum_eq : ∀ x, finsupp_single_sum (algebra_map_coefficient (g := g) M) (word x) =
        finsupp_single_sum (algebra_map_coefficient (g := g) M) (Function.update β x.1 c₀) *
          (algebra_map_coefficient M x.2.1 * algebra_map_coefficient M x.2.2) := by
      intro x
      rw [h_intro_58]
      simp [finsupp_single_sum, Fin.prod_univ_add, Fin.prod_univ_two]
    rw [ConeData.scaled_generator_alg_map, derivation_quotient_wronskian_identity_simultaneous_vanishing_lift (P.field E j) (algebra_map_coefficient M)
      (algebra_map_coefficient_nonzero M c₀) n β, ring_hom_sum_fiber_decomposition (Ideal.Quotient.mk T.cone.I)
      (algebraMap T.cone.quotient_ring_2 (complex_extension_type g)) word, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = (m : complex_extension_type g) * finsupp_single_sum (algebra_map_coefficient (g := g) M) (Function.update β i c₀) *
          ((m : complex_extension_type g) * algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.ch k)) ^ 2 *
            (algebra_map_coefficient M c₀ * P.field E j (algebra_map_coefficient M (β i)) -
              algebra_map_coefficient M (β i) * P.field E j (algebra_map_coefficient M c₀))) := by ring
      _ = _ := by
        rw [hQ (β i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [h_finsupp_sum_eq]
        simp only [map_mul, map_natCast]
        ring

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
