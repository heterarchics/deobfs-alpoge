module

public import Proofs.sieve_weighted_measure
import Proofs.transport_shift_bounds
import Proofs.inner_product_monotonicity
import Proofs.convex_finsum_properties
import Proofs.admissible_density_projection
import Proofs.entropy_dependence_restriction
import Proofs.independent_family_props
import Proofs.kernel_equivariance_local
import Proofs.zmod_approximation_equidistribution
import Proofs.convex_cone_partial_sums
import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.modular_top_low_decomposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space

theorem div_mod_decomposition_modular_top_low_decomposition {Q a b : ℕ} (hb : b < Q) : (a * Q + b) / Q = a ∧ (a * Q + b) % Q = b := by
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem val_truncation_bound {q₀ m k : ℕ} [NeZero q₀] (main_conjunction_third_group_holds : m ≤ k) (c : ZMod (q₀ ^ k)) {x : ℕ} (hx : x < q₀ ^ m) :
    c.val / q₀ ^ m * q₀ ^ m + x < q₀ ^ k := by
  have hN : q₀ ^ k = q₀ ^ (k - m) * q₀ ^ m := by rw [← pow_add, Nat.sub_add_cancel main_conjunction_third_group_holds]
  have hV : c.val / q₀ ^ m < q₀ ^ (k - m) :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt c) (by rw [hN, mul_comm]))
  calc c.val / q₀ ^ m * q₀ ^ m + x < c.val / q₀ ^ m * q₀ ^ m + q₀ ^ m := Nat.add_lt_add_left hx _
    _ = (c.val / q₀ ^ m + 1) * q₀ ^ m := by ring
    _ ≤ q₀ ^ (k - m) * q₀ ^ m := Nat.mul_le_mul_right _ hV
    _ = q₀ ^ k := hN.symm

def low (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) : ZMod (q₀ ^ m) := (c.val : ZMod (q₀ ^ m))

def top (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) : ZMod (q₀ ^ k) :=
  ((c.val / q₀ ^ m * q₀ ^ m + x.val : ℕ) : ZMod (q₀ ^ k))

section Digits

variable {q₀ m k : ℕ} [NeZero q₀]

theorem low_val_eq_mod (c : ZMod (q₀ ^ k)) : (low q₀ m k c).val = c.val % q₀ ^ m := by
  unfold low; rw [ZMod.val_natCast]

theorem top_val_formula (main_conjunction_third_group_holds : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val = c.val / q₀ ^ m * q₀ ^ m + x.val := by
  unfold top; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (val_truncation_bound main_conjunction_third_group_holds c (ZMod.val_lt x))]

theorem top_val_div_qpow (main_conjunction_third_group_holds : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val / q₀ ^ m = c.val / q₀ ^ m := by
  rw [top_val_formula main_conjunction_third_group_holds]; exact (div_mod_decomposition_modular_top_low_decomposition (ZMod.val_lt x)).1

theorem top_val_mod_qpow (main_conjunction_third_group_holds : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val % q₀ ^ m = x.val := by
  rw [top_val_formula main_conjunction_third_group_holds]; exact (div_mod_decomposition_modular_top_low_decomposition (ZMod.val_lt x)).2

theorem top_plus_low_decomposition (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    top q₀ m k c x + (((low q₀ m k c).val : ℤ) : ZMod (q₀ ^ k)) = c + (x.val : ZMod (q₀ ^ k)) := by
  rw [low_val_eq_mod, Int.cast_natCast]
  unfold top
  rw [← Nat.cast_add]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [← Nat.cast_add]
  congr 1
  rw [Nat.add_right_comm, Nat.div_add_mod']

theorem top_low_injective (main_conjunction_third_group_holds : m ≤ k) :
    Function.Injective fun p : ZMod (q₀ ^ k) × ZMod (q₀ ^ m) => (top q₀ m k p.1 p.2, low q₀ m k p.1) := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := congrArg ZMod.val h1
  have e2 : c.val % q₀ ^ m = c'.val % q₀ ^ m := by
    rw [← low_val_eq_mod, ← low_val_eq_mod, h2]
  have log_height_division_bound : c.val / q₀ ^ m = c'.val / q₀ ^ m := by
    rw [← top_val_div_qpow main_conjunction_third_group_holds c x, ← top_val_div_qpow main_conjunction_third_group_holds c' x', e1]
  have hc : c.val = c'.val :=
    calc c.val = c.val / q₀ ^ m * q₀ ^ m + c.val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
      _ = c'.val / q₀ ^ m * q₀ ^ m + c'.val % q₀ ^ m := by rw [log_height_division_bound, e2]
      _ = c'.val := Nat.div_add_mod' _ _
  have hx : x.val = x'.val := by
    rw [← top_val_mod_qpow main_conjunction_third_group_holds c x, ← top_val_mod_qpow main_conjunction_third_group_holds c' x', e1]
  exact Prod.ext (ZMod.val_injective _ hc) (ZMod.val_injective _ hx)

end Digits

theorem main_bound_with_lift (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q₀ m k : ℕ} [NeZero q₀] (main_conjunction_third_group_holds : m ≤ k)
    {a η : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc (q₀ ^ k) a) (J' : w.field_sieve_data sc (q₀ ^ k) η)
    (hle : ∀ j μ, a j μ ≤ η j μ) (height_product_bound_height_invariance_and_dependence : 4 * (q₀ : ℝ) ^ m ≤ sc.τ * (q₀ : ℝ) ^ k) {ε₀ : ℝ}
    (h_morphism_eval_4 : ∀ X : product_finite_type → ZMod (q₀ ^ k), uniform_random_variable X →
      inner_product_form (J'.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (X o).val / q₀ ^ m) ≤ ε₀)
    {M : product_finite_type → ZMod (q₀ ^ k)} {X₀ : product_finite_type → ZMod (q₀ ^ m)} (subalgebra_from_hypotheses : uniform_random_variable (shifted_pair M X₀)) :
    inner_product_form (J.Y fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant M) ≤
      ε₀ + 1000 * sc.e * sc.T + 50 * sc.e * Real.sqrt sc.T := by
  classical
  set L := fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))
  set r : product_finite_type → ZMod (q₀ ^ m) := fun o => low q₀ m k (M o)
  set L₀ : product_finite_type → ZMod (q₀ ^ k) := fun o => top q₀ m k (M o) (X₀ o)
  set V : product_finite_type → ℕ := fun o => (L₀ o).val / q₀ ^ m
  have h_mul_vec_zero : uniform_random_variable M := indep_fst subalgebra_from_hypotheses
  have hML : Loc M := h_mul_vec_zero.1
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair L₀ r) :=
    indep_equiv_map subalgebra_from_hypotheses (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (top_low_injective main_conjunction_third_group_holds)))
  obtain ⟨h_indep_pair_17, h_reduce_2, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_lift_preserves_pair
  have h_r_in_l : Loc r := h_reduce_2.1
  have hrM : measurable_wrt r M := fun ω ω' h => by
    show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h]
  have h_measurable_wrt_7 : measurable_wrt V L₀ := fun ω ω' h => by
    show (L₀ ω).val / q₀ ^ m = (L₀ ω').val / q₀ ^ m; rw [h]
  have h_approximation_4 : Loc V := Loc.pair_relation_base h_indep_pair_17.1 h_measurable_wrt_7
  have h_cvx_f_in_m0 : ∀ o, V o = (M o).val / q₀ ^ m := fun o => top_val_div_qpow main_conjunction_third_group_holds (M o) (X₀ o)
  have hN : Real.log ((q₀ ^ k : ℕ) : ℝ) ≤ sc.T := J.log_q_le_t
  have h_house_bound_9 : H M = Real.log ((q₀ ^ k : ℕ) : ℝ) := by rw [h_mul_vec_zero.H, ZMod.card]
  have h_h_bound : H r ≤ sc.G := le_trans (entropy_deterministic_map hML hrM) (by rw [h_house_bound_9]; exact hN.trans sc.t_upper_bound)
  have special_repr_impl : H V ≤ sc.T := le_trans (entropy_deterministic_map h_indep_pair_17.1 h_measurable_wrt_7) (by rw [h_indep_pair_17.H, ZMod.card]; exact hN)
  have hm_root : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant M) ≤ √sc.T := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), norm_sq_W_eq_H hML, h_house_bound_9]; exact Real.sqrt_le_sqrt hN
  have h1 := normed_smul_metric_space.additive_pairing (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant M) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r) (J.Y L)
  have h2 : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant M) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r) = H r := inner_W_eq_H hML hrM
  let infinite_place_coefficient_data : ZMod (q₀ ^ m) → ℤ := fun c => (c.val : ℤ)
  have hκ : ∀ c, |((infinite_place_coefficient_data c : ℤ) : ℝ)| ≤ sc.τ * ((q₀ ^ k : ℕ) : ℝ) / 4 := by
    intro c
    have hc : (c.val : ℝ) < (q₀ : ℝ) ^ m := by exact_mod_cast ZMod.val_lt c
    show |((c.val : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    linarith
  have h_approx_cond_14 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_local_map w J h_indep_pair_17 h_r_in_l hind h_h_bound infinite_place_coefficient_data hκ
  have h_comap_eq : shift_label L₀ (infinite_place_coefficient_data ∘ r) = L := by
    funext o; exact top_plus_low_decomposition (M o) (X₀ o)
  rw [h_comap_eq] at h_approx_cond_14
  have h3 := normed_smul_metric_space.cross_inner_product_approx (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant M) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r ⊞₂ J.Y L)
    (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r ⊞₂ J.Y L₀)
  have h4 : dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r ⊞₂ J.Y L) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r ⊞₂ J.Y L₀) ≤ 50 * sc.e := by
    rw [op_commutativity (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r), op_commutativity (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r)]; exact h_approx_cond_14
  have H_product_rule : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant M) *
      dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r ⊞₂ J.Y L) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r ⊞₂ J.Y L₀) ≤ √sc.T * (50 * sc.e) :=
    mul_le_mul hm_root h4 dist_nonneg (Real.sqrt_nonneg _)
  have h_bound_57 : Indep r V := hind.symm.mono (indep_self r) h_measurable_wrt_7
  have adjoin_le_sup : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant M = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V := by
    rw [← (indep_pair_map_add_and_orthogonal h_bound_57).1]
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h' : r ω = r ω' ∧ V ω = V ω' := Prod.mk.inj h
      have e1 : (M ω).val % q₀ ^ m = (M ω').val % q₀ ^ m :=
        (low_val_eq_mod (M ω)).symm.trans ((congrArg ZMod.val h'.1).trans (low_val_eq_mod (M ω')))
      have e2 : (M ω).val / q₀ ^ m = (M ω').val / q₀ ^ m := (h_cvx_f_in_m0 ω).symm.trans (h'.2.trans (h_cvx_f_in_m0 ω'))
      refine ZMod.val_injective _ ?_
      calc (M ω).val = (M ω).val / q₀ ^ m * q₀ ^ m + (M ω).val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
        _ = (M ω').val / q₀ ^ m * q₀ ^ m + (M ω').val % q₀ ^ m := by rw [e1, e2]
        _ = (M ω').val := Nat.div_add_mod' _ _
    · show (r ω, V ω) = (r ω', V ω')
      rw [Prod.mk.injEq]
      exact ⟨by show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h], by rw [h_cvx_f_in_m0, h_cvx_f_in_m0, h]⟩
  have ball_bounded_prop := (convex_finset_sum_and_digit_independence.inner_bary_indep_pair (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hind.symm (loc_implies_of_construction h_r_in_l) (W_Z_satisfies_predicate h_r_in_l)
    (stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_approximation_4) h_measurable_wrt_7) (J.fix L₀ h_indep_pair_17) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul] at ball_bounded_prop
  rw [norm_sq_W_eq_H h_r_in_l] at ball_bounded_prop
  have h5 : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant M) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant r ⊞₂ J.Y L₀) =
      H r + inner_product_form (J.Y L₀) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) := by
    rw [adjoin_le_sup, inner_symm_normed_cone_structure (J.Y L₀)]
    linarith [ball_bounded_prop]
  have hmono := spectral_character_approximation.jacobian_chart_compatibility_lifting.approximate_monotonicity_error_bound w J J' hle h_indep_pair_17 h_approximation_4 special_repr_impl
  have hf : inner_product_form (J'.Y L₀) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ≤ ε₀ := h_morphism_eval_4 L₀ h_indep_pair_17
  rw [inner_symm_normed_cone_structure]
  linarith [(abs_sub_le_iff.mp h3).1]

end spectral_character_approximation.jacobian_chart_compatibility_lifting.modular_top_low_decomposition
