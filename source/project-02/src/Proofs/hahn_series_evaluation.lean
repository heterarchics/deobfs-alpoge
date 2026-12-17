import Proofs.hypothesis_implication_chain_2
import Proofs.ring_span_coeff_tsum

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.ring_span_characterization.hasse_deriv_factorization

variable {R : Type} [CommRing R] {g : ℕ}

private theorem laurent_series_vanishes_at_neg_infinity (y : R⸨X⸩) : ∃ N : ℕ, ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0 := by
  obtain ⟨N, hN⟩ := (hahn_series_neg_coeff_finite_support y).bddAbove
  refine ⟨N + 1, fun l hl => ?_⟩
  by_contra h
  have := hN h
  omega

private theorem derivation_action_expansion (p : ℕ → R) {y : R⸨X⸩} {N : ℕ} (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    gen_element_of_index_schanuel_main_existence p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private def eval_neg_coeff_linear_map (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := gen_element_of_index_schanuel_main_existence p
  map_add' y z := by
    obtain ⟨M, hM⟩ := laurent_series_vanishes_at_neg_infinity y
    obtain ⟨N, hN⟩ := laurent_series_vanishes_at_neg_infinity z
    rw [derivation_action_expansion p (N := M + N) fun l hl => by
        rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
      derivation_action_expansion p (N := M + N) fun l hl => hM l (by omega),
      derivation_action_expansion p (N := M + N) fun l hl => hN l (by omega), ← Finset.sum_add_distrib]
    simp [add_mul]
  map_smul' r y := by
    obtain ⟨N, hN⟩ := laurent_series_vanishes_at_neg_infinity y
    rw [derivation_action_expansion p (N := N) fun l hl => by rw [HahnSeries.coeff_smul, hN l hl, smul_zero],
      derivation_action_expansion p hN, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    simp [mul_assoc]

private theorem eval_neg_add (p : ℕ → R) (y z : R⸨X⸩) : gen_element_of_index_schanuel_main_existence p (y + z) = gen_element_of_index_schanuel_main_existence p y + gen_element_of_index_schanuel_main_existence p z :=
  (eval_neg_coeff_linear_map p).map_add y z

private theorem hahn_series_eval_finite_linear_combination (p : ℕ → R) (s : Finset ℕ) (c : ℕ → R) (y : ℕ → R⸨X⸩) :
    gen_element_of_index_schanuel_main_existence p (∑ l ∈ s, c l • y l) = ∑ l ∈ s, c l * gen_element_of_index_schanuel_main_existence p (y l) := by
  show eval_neg_coeff_linear_map p _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => (eval_neg_coeff_linear_map p).map_smul (c l) (y l)

private theorem hahn_series_eval_truncated_plus_leading (p : ℕ → R) {j : ℕ} {y : R⸨X⸩} (hy : leading_term_at_k j y) :
    gen_element_of_index_schanuel_main_existence p y = ∑ l ∈ Finset.range j, y.coeff (-(l : ℤ)) * p l + p j := by
  rw [derivation_action_expansion p (N := j + 1) fun l hl => hy.2 _ (by omega), Finset.sum_range_succ, hy.1, one_mul]

private theorem hahn_series_eval_basis_element {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {p : ℕ → R} (hp : ∀ j ∈ C.cardinality_delta_norm_bounds, p j = 0) (a : ℕ) :
    gen_element_of_index_schanuel_main_existence p (C.f a) = p a := by
  by_cases ha : a ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero a ha, hp a ha]
    simp [gen_element_of_index_schanuel_main_existence]
  · refine (finsum_eq_single _ a fun l hl => ?_).trans ?_
    · by_cases hlg : l ∈ C.cardinality_delta_norm_bounds
      · rw [hp l hlg, mul_zero]
      · rw [hC.valuation_subring_span_decomposition a ha l hlg]
        simp [hl]
    · rw [hC.valuation_subring_span_decomposition a ha a ha]
      simp

private theorem element_in_completion_span {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {y : R⸨X⸩} (hy : y ∈ C.ring) {N : ℕ}
    (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) : y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  refine ((ring_iff_finite_sum_expansion C hC y).mp hy).trans (finsum_eq_sum_of_support_subset _ fun l hl => ?_)
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private theorem config_element_in_ring (C : step_function_structure_matrix_step_filtration_foundations R g) (a : ℕ) : C.f a ∈ C.ring := Algebra.subset_adjoin ⟨a, rfl⟩

private theorem hahn_series_eval_mul_by_f_2g {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {p : ℕ → R}
    (hs : ∀ k, gen_element_of_index_schanuel_main_existence p (C.f (2 * g) * C.f k) = p (2 * g) * gen_element_of_index_schanuel_main_existence p (C.f k)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    gen_element_of_index_schanuel_main_existence p (C.f (2 * g) * y) = p (2 * g) * gen_element_of_index_schanuel_main_existence p y := by
  obtain ⟨N, hN⟩ := laurent_series_vanishes_at_neg_infinity y
  have hy' := element_in_completion_span hC hy hN
  calc gen_element_of_index_schanuel_main_existence p (C.f (2 * g) * y)
      = gen_element_of_index_schanuel_main_existence p (∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • (C.f (2 * g) * C.f l)) := by
        conv_lhs => rw [hy']
        simp only [Finset.mul_sum, ← HahnSeries.C_mul_eq_smul]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
    _ = p (2 * g) * gen_element_of_index_schanuel_main_existence p y := by
        conv_rhs => rw [hy']
        rw [hahn_series_eval_finite_linear_combination, hahn_series_eval_finite_linear_combination, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hs]; ring

private theorem support_condition_for_f_2g_times_f {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {j : ℕ} (hj : 4 * g ≤ j) :
    leading_term_at_k j (C.f (2 * g) * C.f (j - 2 * g)) := by
  have := weierstrass_mul (f_k_weierstrass C hC le_rfl) (f_k_weierstrass C hC (j := j - 2 * g) (by omega))
  rwa [show 2 * g + (j - 2 * g) = j by omega] at this

private theorem characterization_of_multiplicative_functional (hg : 0 < g) {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (p : ℕ → R) :
    is_cone_point C p ↔ p 0 = 1 ∧ (∀ j ∈ C.cardinality_delta_norm_bounds, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = gen_element_of_index_schanuel_main_existence p (C.f a * C.f b) := by
  constructor
  · rintro ⟨h0, sieve_nonzero_cond, hmul⟩
    refine ⟨h0, sieve_nonzero_cond, fun j hj => ?_, fun a _ b _ => hmul a b⟩
    rw [hmul, hahn_series_eval_truncated_plus_leading p (support_condition_for_f_2g_times_f hC (by omega))]
    ring
  · rintro ⟨h0, sieve_nonzero_cond, hrec, hmul⟩
    refine ⟨h0, sieve_nonzero_cond, ?_⟩
    have hs : ∀ k, gen_element_of_index_schanuel_main_existence p (C.f (2 * g) * C.f k) = p (2 * g) * gen_element_of_index_schanuel_main_existence p (C.f k) := fun k => by
      rw [hahn_series_eval_basis_element hC sieve_nonzero_cond k]
      by_cases hk : k ≤ 4 * g + 1
      · exact (hmul _ (by omega) _ hk).symm
      · have hm := support_condition_for_f_2g_times_f hC (j := 2 * g + k) (by omega)
        have hr := hrec (2 * g + k) (by omega)
        rw [show 2 * g + k - 2 * g = k by omega] at hm hr
        rw [hahn_series_eval_truncated_plus_leading p hm, hr]
        ring
    have key : ∀ n a b, a + b < n → gen_element_of_index_schanuel_main_existence p (C.f a * C.f b) = p a * p b := by
      intro n
      induction n with
      | zero => intro a b h; omega
      | succ n ih =>
        have sigma_tendsto_at_top : ∀ a b, a + b < n + 1 → 4 * g + 1 < a → gen_element_of_index_schanuel_main_existence p (C.f a * C.f b) = p a * p b := by
          intro a b hab ha
          obtain ⟨r, hr⟩ : ∃ r, r = C.f a - C.f (2 * g) * C.f (a - 2 * g) := ⟨_, rfl⟩
          have monomial_in_a := f_k_weierstrass C hC (j := a) (by omega)
          have h_abs_m_bound := support_condition_for_f_2g_times_f hC (j := a) (by omega)
          have hrN : ∀ l, a ≤ l → r.coeff (-(l : ℤ)) = 0 := by
            intro l hl
            rcases hl.lt_or_eq with hl | rfl
            · rw [hr, HahnSeries.coeff_sub, monomial_in_a.2 _ (by omega), h_abs_m_bound.2 _ (by omega), sub_zero]
            · rw [hr, HahnSeries.coeff_sub, monomial_in_a.1, h_abs_m_bound.1, sub_self]
          have hrmem : r ∈ C.ring := hr ▸ sub_mem (config_element_in_ring C a) (mul_mem (config_element_in_ring C _) (config_element_in_ring C _))
          have bilinear_form_add_left_pointwise_product_bilinear_shift : C.f a = C.f (2 * g) * C.f (a - 2 * g) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • C.f l := by
            rw [← element_in_completion_span hC hrmem hrN, hr]
            ring
          have hpa : p a = p (2 * g) * p (a - 2 * g) + ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) * p l := by
            rw [← hahn_series_eval_basis_element hC sieve_nonzero_cond a, bilinear_form_add_left_pointwise_product_bilinear_shift, eval_neg_add, hs, hahn_series_eval_finite_linear_combination, hahn_series_eval_basis_element hC sieve_nonzero_cond]
            exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [hahn_series_eval_basis_element hC sieve_nonzero_cond])
          have H_product_rule : C.f a * C.f b = C.f (2 * g) * (C.f (a - 2 * g) * C.f b) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • (C.f l * C.f b) := by
            rw [bilinear_form_add_left_pointwise_product_bilinear_shift, add_mul, Finset.sum_mul, mul_assoc]
            simp only [← HahnSeries.C_mul_eq_smul, mul_assoc]
          rw [H_product_rule, eval_neg_add, hahn_series_eval_mul_by_f_2g hC hs (mul_mem (config_element_in_ring C _) (config_element_in_ring C _)),
            ih _ _ (by omega), hahn_series_eval_finite_linear_combination, hpa, add_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun l hl => by
              rw [ih _ _ (by simp at hl; omega)]
              ring
        intro a b hab
        by_cases ha : 4 * g + 1 < a
        · exact sigma_tendsto_at_top a b hab ha
        by_cases hb : 4 * g + 1 < b
        · rw [mul_comm, sigma_tendsto_at_top b a (by omega) hb, mul_comm]
        · exact (hmul a (by omega) b (by omega)).symm
    exact fun a b => (key (a + b + 1) a b (by omega)).symm

private theorem ring_equiv_preserves_smul (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (x : R⸨X⸩) : Φ (r • x) = r • Φ x := by
  have hC : (HahnSeries.C r : R⸨X⸩) = algebraMap R R⸨X⸩ r := by simp [HahnSeries.algebraMap_apply']
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul, hC, AlgEquiv.commutes]

private theorem scheme_uniqueness {C C₀ : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hC₀ : C₀.good_hypotheses) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C₀.matroid_isomorphism C μ Φ) {p p' : ℕ → R} (sieve_nonzero_cond : ∀ j ∈ C.cardinality_delta_norm_bounds, p j = 0 ∧ p' j = 0)
    (complex_sign_to_zmod2 : ∀ l ≤ 4 * g + 1, gen_element_of_index_schanuel_main_existence p (Φ (C₀.f l)) = gen_element_of_index_schanuel_main_existence p' (Φ (C₀.f l))) {j : ℕ} (hj : j ≤ 4 * g + 1) :
    p j = p' j := by
  by_cases h_partition_prop : j ∈ C.cardinality_delta_norm_bounds
  · rw [(sieve_nonzero_cond j h_partition_prop).1, (sieve_nonzero_cond j h_partition_prop).2]
  have h_filter_cond : C.f j ∈ C₀.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hiso.2 ▸ config_element_in_ring C j
  obtain ⟨y, hy, h_rxj_in_o⟩ := Subalgebra.mem_map.mp h_filter_cond
  replace h_rxj_in_o : Φ y = C.f j := h_rxj_in_o
  have hbound : ∀ l, 4 * g + 1 < l → (C.f j).coeff (-(l : ℤ)) = 0 := fun l hl => by
    have hl' : l ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range l h).2; omega
    rw [hC.valuation_subring_span_decomposition j h_partition_prop l hl']
    simp only [show l ≠ j by omega, ↓reduceIte]
  have h_19 : ∀ l, 4 * g + 2 ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    by_contra kernel_nonzero
    have hy0 : y ≠ 0 := fun h => kernel_nonzero (by rw [h, HahnSeries.coeff_zero])
    have add_order_eq_n : y.order ≤ -(l : ℤ) := HahnSeries.order_le_of_coeff_ne_zero kernel_nonzero
    have hch := hiso.1 y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    have hne' : (C.f j).coeff y.order ≠ 0 := by
      rw [← h_rxj_in_o, hch.2]
      exact (Units.mul_right_eq_zero _).not.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hy0)
    have hm : (((-y.order).toNat : ℕ) : ℤ) = -y.order := Int.toNat_of_nonneg (by omega)
    apply hne'
    have := hbound (-y.order).toNat (by omega)
    rwa [hm, neg_neg] at this
  have h_c_f_sum : C.f j = ∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • Φ (C₀.f l) := by
    calc C.f j = Φ y := h_rxj_in_o.symm
      _ = Φ (∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • C₀.f l) :=
          congrArg Φ (element_in_completion_span hC₀ hy h_19)
      _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun l _ => ring_equiv_preserves_smul Φ _ _
  rw [← hahn_series_eval_basis_element hC (fun i hi => (sieve_nonzero_cond i hi).1) j, ← hahn_series_eval_basis_element hC (fun i hi => (sieve_nonzero_cond i hi).2) j, h_c_f_sum,
    hahn_series_eval_finite_linear_combination, hahn_series_eval_finite_linear_combination]
  exact Finset.sum_congr rfl fun l hl => by rw [complex_sign_to_zmod2 l (by simp at hl; omega)]

theorem main_result_hahn_series_coefficients_and_embeddings : implication_a_to_d_hahn_series_coefficients_and_embeddings := fun _ _ _ _ _ _ hg hC =>
  ⟨characterization_of_multiplicative_functional hg hC _, fun _ _ _ _ hC₀ hiso sieve_nonzero_cond complex_sign_to_zmod2 _ hj => scheme_uniqueness hC hC₀ hiso sieve_nonzero_cond complex_sign_to_zmod2 hj⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
