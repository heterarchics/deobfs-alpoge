module

public import Proofs.prime_log_defect_sum
import Proofs.step_valuation_bounds
import Proofs.log_base_weight_ratio
import Proofs.asymptotic_big_o_bounds
import Proofs.lattice_step_functions

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.theory_with_continuous_lub
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem rel_bound_by_scaled_distance {y y' : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : (Set.range y.step).Finite)
    (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.conjugate_tau (y.step a)) (v.T.holds_for_small_eta (g * q) (v.conjugate_tau (y'.step (a - g))))).toReal ≤
      dist (v.step_function_map (q • y)) (v.step_function_map (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have key := step_value_bounds.rel_bound_by_scaled_distance v (step_function_structure_entropy_decomposition_determinant.finite_range_preserved_under_smul hy q) (step_function_structure_entropy_decomposition_determinant.finite_range_preserved_under_smul hy' q)
    (q * a) (φ := g * q) (mul_nonneg hg q.2)
  rwa [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hq, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hq, mul_div_cancel_left₀ _ hq',
    show (q : ℝ) * a - g * q = q * (a - g) by ring, mul_div_cancel_left₀ _ hq'] at key

end entropy_decomposition_determinant.theory_with_continuous_lub

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.neighborhood_structure}

private theorem sum_log_leq_pointwise {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) :
    ∑ ℓ ∈ support_function_set m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ support_function_set m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have hL : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have boolean_component_weight : ∀ ℓ ∈ support_function_set m, (0 : ℝ) < m.factorization ℓ := fun ℓ h => busemann_bundle_construction.factorization_pos_of_mem ⟨ℓ, h⟩
  have hl : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
  have hsum : ∑ ℓ ∈ support_function_set m, Real.log ℓ * m.factorization ℓ = Real.log m := by
    have h1 := busemann_bundle_construction.weight_factorization_sum_equals_one hm
    rw [Finset.sum_coe_sort (support_function_set m) (fun ℓ => busemann_bundle_construction.log_base_ratio m ℓ * m.factorization ℓ)] at h1
    simp only [busemann_bundle_construction.log_base_ratio, div_mul_eq_mul_div, ← Finset.sum_div] at h1
    exact (div_eq_one_iff_eq hL.ne').1 h1
  calc ∑ ℓ ∈ support_function_set m, Real.log ℓ * d ℓ
      = ∑ ℓ ∈ support_function_set m, √(Real.log ℓ * m.factorization ℓ) *
          (√(Real.log ℓ / m.factorization ℓ) * d ℓ) := by
        refine Finset.sum_congr rfl fun ℓ h => ?_
        have e : Real.log ℓ * m.factorization ℓ * (Real.log ℓ / m.factorization ℓ) =
            Real.log ℓ * Real.log ℓ := by field_simp [(boolean_component_weight ℓ h).ne']
        rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hl ℓ) (boolean_component_weight ℓ h).le), e,
          Real.sqrt_mul_self (hl ℓ)]
    _ ≤ √(∑ ℓ ∈ support_function_set m, √(Real.log ℓ * m.factorization ℓ) ^ 2) *
          √(∑ ℓ ∈ support_function_set m, (√(Real.log ℓ / m.factorization ℓ) * d ℓ) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(Real.log m) * √(∑ ℓ ∈ support_function_set m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) := by
        rw [← hsum]
        congr 2 <;> refine Finset.sum_congr rfl fun ℓ h => ?_
        · exact Real.sq_sqrt (mul_nonneg (hl ℓ) (boolean_component_weight ℓ h).le)
        · rw [mul_pow, Real.sq_sqrt (div_nonneg (hl ℓ) (boolean_component_weight ℓ h).le)]
    _ = _ := by
        rw [Real.sqrt_div' _ hL.le, mul_div_assoc', eq_div_iff (Real.sqrt_pos.2 hL).ne',
          mul_right_comm, Real.mul_self_sqrt hL.le]

private theorem step_function_bound_by_prime_sum (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.truncated_log_weighted_sum m φ (w.is_rat_of.step a) (w'.is_rat_of.step (a - φ)) ≤ ∑ ℓ ∈ support_function_set m, Real.log ℓ *
      dist ((S.A.pl ℓ).nonunit_iff_valuation_lt_one ((m.factorization ℓ : ℝ≥0) • w))
        ((S.A.pl ℓ).nonunit_iff_valuation_lt_one ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ h => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have boolean_component_weight : (m.factorization ℓ : ℝ≥0) ≠ 0 := by
    exact_mod_cast (busemann_bundle_construction.factorization_pos_of_mem ⟨ℓ, h⟩).ne'
  have hc : (Set.range w.is_rat_of.step).Finite := step_function_structure_entropy_decomposition_determinant.step_range_finite_of_scaled hw _
  have hc' : (Set.range w'.is_rat_of.step).Finite := step_function_structure_entropy_decomposition_determinant.step_range_finite_of_scaled hw' _
  have key := (S.A.pl ℓ).rel_bound_by_scaled_distance hc hc' boolean_component_weight a hφ
  rw [S.A.uniform_avg_eq, S.A.uniform_avg_eq, theory_with_continuous_lub.nonunit_iff_valuation_lt_one, theory_with_continuous_lub.nonunit_iff_valuation_lt_one, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]
  simpa only [NNReal.coe_natCast] using key

private theorem structure_lt_m.step_shift_nonpositive {u : ℕ → ℕ} (hu : (transcendental_witness.fin u).base_change_data R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.choose_bounded_ideal_data.ν (.fin u) x = S.choose_bounded_ideal_data.ν (.fin u) x') (h : S.structure_lt_m y x.1) (h' : S.structure_lt_m y' x'.1)
    (b : ℝ) : S.level_bound u g (fun i => (y i).is_rat_of.step (b * S.lam i))
      (fun i => (y' i).is_rat_of.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  have fl := S.finite_case_property hu
  obtain ⟨hb, hx⟩ := fl.homogeneous_eval_relation x y h
  obtain ⟨hb', hx'⟩ := fl.homogeneous_eval_relation x' y' h'
  have hw := fl.map_dist_formula _ _ hb hb'
  rw [← hx, ← hx', show (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).ν x = (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).ν x' from e, dist_self,
    zero_pow two_ne_zero] at hw
  set W := S.weighted_distance_sum_witness_weighted_valuation u (fun j ℓ => (S.A.pl ℓ).nonunit_iff_valuation_lt_one (((u j).factorization ℓ : ℝ≥0) • y j))
    (fun j ℓ => (S.A.pl ℓ).nonunit_iff_valuation_lt_one (((u j).factorization ℓ : ℝ≥0) • y' j)) with hW
  obtain ⟨C, hC⟩ := hu.2.1
  have hlim := hw.sqrt.const_mul (max C 0)
  rw [Real.sqrt_zero, mul_zero] at hlim
  refine le_of_tendsto_of_tendsto (S.s_normalized_tendsto hu hg _ _) hlim ?_
  filter_upwards [hu.1, hC, asymptotic_bounds_and_scaling.j_at_least_one R, asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S]
    with i h2 h_coeff_bound_12 left_kernel_of_one_minus_eps hl
  have h2 : 2 ≤ u i := h2
  have hL : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have is_homogeneous_2 : (0 : ℝ) < S.lam i := by linarith
  have h_local_bound : Real.log (u i) ≤ max C 0 * R.J i := by
    have h_u_fourth_bound : (u i : ℝ) ≤ Real.exp (C * R.J i) := by simpa [transcendental_witness.u, ring_hom_agreement_on_vanishing_elements] using h_coeff_bound_12
    refine ((Real.log_le_iff_le_exp (by positivity)).2 h_u_fourth_bound).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  set d : Nat.Primes → ℝ := fun ℓ => dist ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (((u i).factorization ℓ : ℝ≥0) • y i))
    ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (((u i).factorization ℓ : ℝ≥0) • y' i))
  have key := (step_function_bound_by_prime_sum (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i)
    (φ := g * S.lam i)
    (mul_nonneg hg (Nat.cast_nonneg _))).trans (sum_log_leq_pointwise h2 d)
  have hX : √((∑ ℓ ∈ support_function_set (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i)) =
      S.lam i * √(W i) := by
    have e2 : (∑ ℓ ∈ support_function_set (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i) =
        (S.lam i : ℝ) ^ 2 * W i := by
      rw [hW, mirror_pair_structure.weighted_distance_sum_witness_weighted_valuation]
      field_simp
      rfl
    rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq is_homogeneous_2.le]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ Real.log (u i) * (S.lam i * √(W i)) := hX ▸ key
    _ ≤ max C 0 * R.J i * (S.lam i * √(W i)) := by gcongr
    _ = _ := by ring

private theorem structure_lt_m.ratio_tendsto_b (h : S.structure_lt_m y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).step_mean) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have hlim := tendsto_const_nhds (x := b) |>.add h.1.mean.tendsto_div_nhds_zero
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S] with i hl
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem step_shift_nonpositive_general {u : ℕ → ℕ} (hu : (transcendental_witness.fin u).base_change_data R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.choose_bounded_ideal_data.ν (.fin u) x = S.choose_bounded_ideal_data.ν (.fin u) x') (h : S.zmod_char_group_homomorphism T ≤ (S.pair_shift x).step β)
    (h' : (S.pair_shift x').step (β - g) ≤ S.zmod_char_group_homomorphism T') : S.level_bound u g T T' ≤ 0 := by
  have hR := S.rep_satisfies_relation x
  have hR' := S.rep_satisfies_relation x'
  have scalar_mul_preserves_valuation : ∀ {V V' : S.neighborhood_structure}, S.zmod_char_group_homomorphism V ≤ S.zmod_char_group_homomorphism V' → S.level_bound u g V V' ≤ 0 := fun hV =>
    (s_limit_upper_bound hu hg _ _).trans (by rw [rel_zero_of_le hV, mul_zero])
  have key : ∀ b < β, S.level_bound u g T T' ≤
      (transcendental_witness.fin u).depth R * g * (val ((S.pair_shift x').step (b - g)) - val ((S.pair_shift x').step (β - g))) := by
    intro b hb
    have eY' : (fun i => (S.rep x' i).is_rat_of.step (b * S.lam i - g * S.lam i)) =
        fun i => (S.rep x' i).step ((b - g) * S.lam i - -(S.rep x' i).step_mean) := by
      funext i; simp [step_function_structure_entropy_decomposition_determinant.is_rat_of, sub_mul]
    have hY : S.zmod_char_group_homomorphism T ≤ S.zmod_char_group_homomorphism fun i => (S.rep x i).is_rat_of.step (b * S.lam i) := by
      exact h.trans (hR.step_bound_ge_case (hR.ratio_tendsto_b b) hb)
    have hY' : S.zmod_char_group_homomorphism (fun i => (S.rep x' i).is_rat_of.step (b * S.lam i - g * S.lam i)) ≤
        S.zmod_char_group_homomorphism (S.bound_witness ((S.pair_shift x').step (b - g))) := by
      rw [eY', map_left_inverse]; exact hR'.step_upper_bound (hR'.ratio_tendsto_b (b - g)) le_rfl
    have hE : (S.pair_shift x').step (β - g) ≤ (S.pair_shift x').step (b - g) := (S.pair_shift x').anti (by linarith)
    have h12 : S.level_bound u g (S.bound_witness ((S.pair_shift x').step (b - g))) (S.bound_witness ((S.pair_shift x').step (β - g))) ≤
        (transcendental_witness.fin u).depth R * g *
          (val ((S.pair_shift x').step (b - g)) - val ((S.pair_shift x').step (β - g))) := by
      refine (s_limit_upper_bound hu hg _ _).trans_eq ?_
      rw [map_left_inverse, map_left_inverse, rel, inf_eq_right.2 hE]
    have h_ramsey_bound : S.level_bound u g (S.bound_witness ((S.pair_shift x').step (β - g))) T' ≤ 0 := scalar_mul_preserves_valuation (by rwa [map_left_inverse])
    linarith [s_limit_triangle_inequality hu hg T (fun i => (S.rep x i).is_rat_of.step (b * S.lam i)) T', scalar_mul_preserves_valuation hY,
      s_limit_triangle_inequality hu hg (fun i => (S.rep x i).is_rat_of.step (b * S.lam i))
        (fun i => (S.rep x' i).is_rat_of.step (b * S.lam i - g * S.lam i)) T',
      structure_lt_m.step_shift_nonpositive hu hg e hR hR' b, scalar_mul_preserves_valuation hY',
      s_limit_triangle_inequality hu hg (fun i => (S.rep x' i).is_rat_of.step (b * S.lam i - g * S.lam i))
        (S.bound_witness ((S.pair_shift x').step (b - g))) T',
      s_limit_triangle_inequality hu hg (S.bound_witness ((S.pair_shift x').step (b - g))) (S.bound_witness ((S.pair_shift x').step (β - g))) T']
  have hsub : Tendsto (fun b => b - g) (𝓝[<] β) (𝓝[<] (β - g)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right g).tendsto β).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun b hb => sub_lt_sub_right hb g)
  have ht := (((step_function_structure_entropy_decomposition_determinant.step_val_left_continuous_dual_step_coupling_integrals (S.pair_shift x') (β - g)).comp hsub).sub_const
    (val ((S.pair_shift x').step (β - g)))).const_mul ((transcendental_witness.fin u).depth R * g)
  rw [sub_self, mul_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall key)

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
