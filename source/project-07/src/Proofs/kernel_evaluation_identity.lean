module

public import Proofs.lagrange_interpolation_factors

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
namespace kernel_evaluation_identities

open Polynomial omega_dual_trace alg_hom_evaluation derivation_localization_and_maximal_ideal degree_constraint_predicates lagrange_interpolation Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P)

theorem evaluation_map_summation {α : Type} (s : Finset α) (G : α → Fin (𝓑.m + 1) → P.L[X]) :
    lifted_linear_combination 𝓑 Y.y (fun l => ∑ p ∈ s, G p l) = ∑ p ∈ s, lifted_linear_combination 𝓑 Y.y (G p) := by
  simp only [lifted_linear_combination, map_sum, sum_mul]
  exact sum_comm

theorem y_ne_zero (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.uniformizer_x p ≠ 0 := by
  rw [thm_aeval]; exact aeval_t_nonzero Y (X_sub_C_ne_zero _)

def x_at_t (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : P.L := P.x p 𝓑.t

def action_2 (r : 𝓑.witt_polynomial_data_index_type ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : P.L := r p * P.x p (𝓑.dual l)

theorem aeval_kernel_identity (r : 𝓑.witt_polynomial_data_index_type ⊕ ι →₀ P.L) :
    aeval (Y.y 𝓑.t) (prod_linear_factors_lagrange_interpolation r.support (x_at_t (P := P))) * (r.sum fun p c => c • Y.kernel p) =
      lifted_linear_combination 𝓑 Y.y (fun l => lagrange_numerator_lagrange_interpolation r.support (x_at_t (P := P)) (action_2 r l)) := by
  simp only [lagrange_numerator_lagrange_interpolation, evaluation_map_summation, Finsupp.sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have e1 : (fun l => C (action_2 r l p) * prod_linear_factors_erase_lagrange_interpolation r.support (x_at_t (P := P)) p) =
      fun l => prod_linear_factors_erase_lagrange_interpolation r.support (x_at_t (P := P)) p * (C (r p) * C (P.x p (𝓑.dual l))) := by
    funext l; rw [action_2, map_mul]; ring
  rw [e1, mul_compat_derivation_localization_and_maximal_ideal, lifted_combination_smul, ← factor_erase_decomposition _ _ hp, map_mul, kernel_quotient_eq, x_at_t, ← thm_aeval]
  change _ = _ * (_ * dual_element_at_p Y p)
  rw [Algebra.smul_def]
  field_simp [y_ne_zero Y p]

theorem sum_kernel_coefficient (r : 𝓑.witt_polynomial_data_index_type ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (j : Fin (𝓑.d l - 1)) :
    (r.sum fun p c => c • one_point_coords P p) ⟨l, j⟩ = power_sum_x r.support (x_at_t (P := P)) (action_2 r l) j := by
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, power_sum_x, action_2, x_at_t, one_point_coords, witt_polynomial_data.s,
    map_mul, map_pow]
  exact sum_congr rfl fun p _ => by ring

theorem sum_kernel_eq_zero_iff (r : 𝓑.witt_polynomial_data_index_type ⊕ ι →₀ P.L) : (r.sum fun p c => c • one_point_coords P p) = 0 ↔
    ∀ l j, j + 1 < 𝓑.d l → power_sum_x r.support (x_at_t (P := P)) (action_2 r l) j = 0 := by
  constructor
  · intro h l j hj
    have := congrFun h ⟨l, ⟨j, by omega⟩⟩
    rwa [sum_kernel_coefficient] at this
  · intro h
    funext ⟨l, j⟩
    rw [sum_kernel_coefficient]
    exact h l j (by have := j.2; omega)

theorem product_ne_zero (r : 𝓑.witt_polynomial_data_index_type ⊕ ι →₀ P.L) : prod_linear_factors_lagrange_interpolation r.support (x_at_t (P := P)) ≠ 0 :=
  (prod_linear_factors_monic_lagrange_interpolation _ _).ne_zero

theorem kernel_sum_in_module_iff (r : 𝓑.witt_polynomial_data_index_type ⊕ ι →₀ P.L) :
    (r.sum fun p c => c • Y.kernel p) ∈ subalgebra_2 Y ↔ (r.sum fun p c => c • one_point_coords P p) = 0 := by
  rw [sum_kernel_eq_zero_iff]
  set fixed_point_automorphism := prod_linear_factors_lagrange_interpolation r.support (x_at_t (P := P))
  have total_coeff_degree : fixed_point_automorphism.natDegree = r.support.card := prod_linear_factors_degree _ _
  constructor
  · rintro ⟨Q, hQ, c, hc, h_q_lt_two_pow⟩ l j hj
    refine divisibility_implies_vanishing_power_sums _ _ _ _ ?_ j hj
    have e : lifted_linear_combination 𝓑 Y.y (fun l => fixed_point_automorphism * c l) =
        lifted_linear_combination 𝓑 Y.y (fun l => Q * lagrange_numerator_lagrange_interpolation r.support (x_at_t (P := P)) (action_2 r l)) := by
      rw [mul_compat_derivation_localization_and_maximal_ideal, mul_compat_derivation_localization_and_maximal_ideal, ← aeval_kernel_identity, ← h_q_lt_two_pow]; ring
    have hl := congrFun (eval_single_injective_eq Y e) l
    have hf := (hc l).le_mul_left_mono fixed_point_automorphism
    rw [hl] at hf
    exact tendsto_cubic_bound.cancel_mul hQ (hf.mono le_rfl (by omega))
  · intro h
    refine ⟨fixed_point_automorphism, product_ne_zero r, _, fun l => ?_, aeval_kernel_identity Y r⟩
    rw [total_coeff_degree]
    exact vanishing_power_sums_implies_divisibility _ _ _ _ (h l)

theorem kernel_sum_plus_h_in_module (r : 𝓑.witt_polynomial_data_index_type ⊕ ι →₀ P.L) {h : Y.E} (hB : h ∈ image_subalgebra Y)
    (hinf : (r.sum fun p c => c • Y.kernel p) + h ∈ subalgebra_2 Y) : ∃ c, algebraMap P.L Y.E c = h := by
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨Q, hQ, c, hc, h_q_lt_two_pow⟩ := hinf
  set fixed_point_automorphism := prod_linear_factors_lagrange_interpolation r.support (x_at_t (P := P))
  set F := fun l => lagrange_numerator_lagrange_interpolation r.support (x_at_t (P := P)) (action_2 r l)
  have total_coeff_degree : fixed_point_automorphism.natDegree = r.support.card := prod_linear_factors_degree _ _
  have e : lifted_linear_combination 𝓑 Y.y (fun l => fixed_point_automorphism * c l) = lifted_linear_combination 𝓑 Y.y (fun l => Q * (F l + fixed_point_automorphism * b l)) := by
    have e2 : (fun l => Q * (F l + fixed_point_automorphism * b l)) = (fun l => Q * F l) + fun l => Q * (fixed_point_automorphism * b l) := by
      funext l; simp [mul_add]
    rw [e2, construction_additive, mul_compat_derivation_localization_and_maximal_ideal, mul_compat_derivation_localization_and_maximal_ideal, mul_compat_derivation_localization_and_maximal_ideal, mul_compat_derivation_localization_and_maximal_ideal, ← aeval_kernel_identity,
      ← h_q_lt_two_pow, show prod_linear_factors_lagrange_interpolation r.support (x_at_t (P := P)) = fixed_point_automorphism from rfl]
    ring
  have h_good_regime : ∀ l, tendsto_cubic_bound (F l + fixed_point_automorphism * b l) (𝓑.d l) r.support.card := by
    intro l
    have hl := congrFun (eval_single_injective_eq Y e) l
    have hf := (hc l).le_mul_left_mono fixed_point_automorphism
    rw [hl] at hf
    exact tendsto_cubic_bound.cancel_mul hQ (hf.mono le_rfl (by omega))
  have hb : ∀ l, b l ≠ 0 → 𝓑.d l = 0 ∧ (b l).natDegree = 0 := by
    intro l hbl
    have hPb : (fixed_point_automorphism * b l).natDegree = r.support.card + (b l).natDegree := by
      rw [natDegree_mul (product_ne_zero r) hbl, total_coeff_degree]
    have hsum : (F l + fixed_point_automorphism * b l).natDegree = r.support.card + (b l).natDegree ∧ F l + fixed_point_automorphism * b l ≠ 0 := by
      rcases lagrange_numerator_divisibility r.support (x_at_t (P := P)) (action_2 r l) with h0 | h0
      · change F l = 0 at h0
        rw [h0, zero_add]
        exact ⟨hPb, mul_ne_zero (product_ne_zero r) hbl⟩
      · have hlt : (F l).natDegree < (fixed_point_automorphism * b l).natDegree := by rw [hPb]; change (F l).natDegree + 1 ≤ _ at h0; omega
        refine ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hlt,    hPb], fun h1 => ?_⟩
        have := natDegree_add_eq_right_of_natDegree_lt hlt
        rw [h1, natDegree_zero, hPb] at this
        have hpos : 0 < (F l).natDegree + 1 := by omega
        omega
    rcases h_good_regime l with h1 | h1
    · exact absurd h1 hsum.2
    · rw [hsum.1] at h1; omega
  have corollary_Q : ∀ l, l ≠ 0 → b l = 0 := fun l hl => by
    by_contra h'
    exact (𝓑.d_pos l hl).ne' (hb l h').1
  refine ⟨(b 0).coeff 0, (eval_single_const_eq_algebraMap 𝓑 Y.y _).symm.trans ?_⟩
  congr 1
  funext l
  by_cases hl : l = 0
  · subst hl
    rw [if_pos rfl]
    rcases eq_or_ne (b 0) 0 with h0 | h0
    · rw [h0]; simp
    · exact (eq_C_of_natDegree_eq_zero (hb 0 h0).2).symm
  · rw [if_neg hl, corollary_Q l hl]

end kernel_evaluation_identities
end valuation_height_bounds_4.heights_valuations_kahler
