module

public import Proofs.equidistribution_sieve_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

theorem bound_on_b_times_a_minus_b {a b Z S β m : ℝ} (hS : 0 ≤ S) (map_c4_c6 : S ≤ Z) (ha : |a - Z| ≤ β)
    (hb : |b - S| ≤ β) (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (abs_le.1 ha) (abs_le.1 hb)
  nlinarith [sq_nonneg (Z - S), sq_nonneg (a - Z - 2 * (b - S))]

def negated_fin_embedding (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem onepoint_image_injective (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (negated_fin_embedding k v : K) := by
  intro v w h
  simp only [negated_fin_embedding, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (((CharP.natCast_eq_natCast K p).1 h).eq_of_lt_of_lt (v.2.trans_le hk)
    (w.2.trans_le hk))

theorem matrix_to_one_point_identity (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    matrix_map_int_to_ring K !![1, ((v : ℕ) : ℤ); 0, 1] = matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (((negated_fin_embedding k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_map_int_to_ring, negated_fin_embedding, matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations]

def construct_diagram_data {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}
    (hk : Function.Injective fun v => (negated_fin_embedding k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) : matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g v := matrix_map_int_to_ring K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [matrix_map_int_to_ring, Matrix.det_fin_two]
  reduced_matrix_construction v w h e := h (hk (by simpa [matrix_map_int_to_ring, negated_fin_embedding, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem nonvanishing_linear_form_on_data {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k)
    (hg : ∀ v, D.g v = matrix_map_int_to_ring K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.bounded_prime_predicate ((Q : K), ((1 : ℤ) : K)) := by
  refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
  simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, hg, matrix_map_int_to_ring, add_comm] using hQ v

variable {p : ℕ} [Fact p.Prime] [NeZero p] {analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j k : ℕ} {lam η α : ℝ}
  (S : dense_embedding_data analytic_continuation_data n lam η)

theorem distance_bound_via_approximation_data_sieve_approximation_bounds_2 (hk : k ≤ p) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure analytic_continuation_data.M k)
    (hg : ∀ v, D.g v = matrix_map_int_to_ring _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.bounded_prime_predicate (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.box_sum_over_finite_set (Q, (1 : ℤ))) (S.core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding k) x Q)) ≤ ∑ v, dist (D.z v) (S.core_morphism_map (x v)) := by
  have hc := onepoint_image_injective (positive_valuation_set p) p hk
  have h := weighted_sum_equals_height p hc analytic_continuation_data.mass D (fun v => (hg v).trans (matrix_to_one_point_identity _ v)) Q
  rw [Int.cast_one] at hQ
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.h, D.step_id_on_valid hQ] at h
  rw [Int.cast_one, ← h, dense_embedding_data.core_morphism_map, ← sum_commutes_with_module_hom p hc]
  exact lipschitz_bound_probabilistic_independence_bounds p hc _ _ Q

def scaled_ker_projection {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (T : flat_sequence W n lam η) (j : ℕ) (α : ℝ) (E E' : saturation_set → ZMod (p ^ n)) : W.M.F :=
  epsilon_bound_lo η lam • (T.apply_martingale_transform j α E ⊞₂ T.G j E')

theorem distance_bound_under_group_action_sieve_approximation_bounds_2 {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : saturation_set → ℤ} (hX : Loc X)
    (hY : Loc Y) {z : analytic_continuation_data.M.F} {δ : ℝ}
    (h : ∀ E E', zmod_equidistribution_main s E X → zmod_equidistribution_main s E' Y → dist z (S.core_morphism_map (scaled_ker_projection S.T j α E E')) ≤ δ) (g : equiv_relabeling_as_monodromy_matrix)
    {E E' : saturation_set → ZMod (p ^ n)} (hE : zmod_equidistribution_main s E (loc_action g X)) (h_k_exists_3 : zmod_equidistribution_main s E' (loc_action g Y)) :
    dist (g • z) (S.core_morphism_map (scaled_ker_projection S.T j α E E')) ≤ δ := by
  have back : ∀ F : saturation_set → ZMod (p ^ n), loc_action g (loc_action g⁻¹ F) = F := fun F => by
    simpa using inverse_action_cancellation g⁻¹ F
  have h₁ := (S.T.interpolation_properties j hj α hα).eqv g _ (hE.1.loc_action g⁻¹)
  have h₂ := (S.T.G_satisfies_property j hj.le).eqv g _ (h_k_exists_3.1.loc_action g⁻¹)
  rw [back] at h₁ h₂
  have e : scaled_ker_projection S.T j α E E' = g • scaled_ker_projection S.T j α (loc_action g⁻¹ E) (loc_action g⁻¹ E') := by
    rw [scaled_ker_projection, scaled_ker_projection, smul_comm g, smul_add_distributive, flat_sequence.apply_martingale_transform, flat_sequence.apply_martingale_transform, h₁, h₂]
  rw [e, dense_embedding_data.group_smul_x, _root_.dist_smul]
  exact h _ _ (equidistribution_pullback_inverse hE hX) (equidistribution_pullback_inverse h_k_exists_3 hY)

theorem convex_combination_bound_sieve_approximation_bounds_2 {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (T : flat_sequence W n lam η) (hj : j < n)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ log_ratio_expr η) (hl : 0 ≤ lo η lam) {E E'} (hE : proper_analytic_action_data E)
    (h_k_exists_3 : proper_analytic_action_data E') : p_adic_norm_formula (scaled_ker_projection T j α E E') ≤ 2 * lo η lam * √(n * log_ratio_expr η) := by
  rw [scaled_ker_projection, norm_smul_nnreal, epsilon_bound_lo, Real.coe_toNNReal _ hl]
  nlinarith [add_subadditive_norm (T.apply_martingale_transform j α E) (T.G j E'), norm_bound_of_T T hj hα hw hE, norm_bound_of_G T hj.le hw h_k_exists_3]

theorem quadratic_expression_inequality {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν)
    (hω : 0 ≤ ω) (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (zero_set_exists : 0 ≤ Z)
    (one_point_weighted_sum_probabilistic_independence_bounds : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have h_tau0_nonneg : 0 < τ := by linarith
  have hA : 0 ≤ k * l ^ 2 * ω ^ 2 := by positivity
  have hβ' : β * ν * τ * 8 ≤ l * ω := by
    rw [le_div_iff₀ (by positivity)] at hβ; linarith
  have eta_bound : η * τ ≤ 1 := by rwa [le_div_iff₀ h_tau0_nonneg] at hη
  rw [← mul_le_mul_iff_of_pos_left h_tau0_nonneg]
  have e : τ * ((1 + 3 / τ) * (k * l ^ 2 * ω ^ 2)) = (τ + 3) * (k * l ^ 2 * ω ^ 2) := by
    field_simp
  rw [e]
  have beta_eight_bound : β * 8 ≤ l * ω := by nlinarith [mul_nonneg hβ₀ (by nlinarith : (0 : ℝ) ≤ ν * τ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left eta_bound hA, mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds (mul_nonneg h_tau0_nonneg.le hβ₀),
    mul_le_mul_of_nonneg_left hβ' (by positivity : 0 ≤ k * l * ω),
    mul_le_mul_of_nonneg_left hβ' hβ₀, mul_le_mul_of_nonneg_left beta_eight_bound (by positivity : 0 ≤ l * ω),
    mul_nonneg (by positivity : 0 ≤ β ^ 2 * τ) (by linarith : 0 ≤ ν - 1),
    mul_nonneg (by positivity : 0 ≤ l ^ 2 * ω ^ 2) (by linarith : 0 ≤ k - 1)]

variable (hw : parameter_conditions η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α)
  (hα' : α ≤ 1) {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem truncated_let_statement {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (T : flat_sequence W n lam η) :
    let x := fun v : Fin k => scaled_ker_projection T j α (height_inv_real_le_two E₁ E₂ (negated_fin_embedding k v)) E₂
    (∀ v, (k * p_adic_norm_formula (x v)) ^ 2 - p_adic_norm_formula (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding k) x Q) ^ 2 ≤
        2 * k * lo η lam * (hi_expand η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * epsilon_bound_lo η lam)⁻¹ • one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding k) x Q)
      (T.apply_martingale_transform j (α - 1 / k) (height_inv_real_le_two E₁ E₂ Q) ⊞₂ T.apply_martingale_transform j (1 / k) E₂) ≤ η * √(2 * log_ratio_expr η) / k := by
  have h₅ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hα₂ : 2 * Real.exp (log_ratio_expr η) / k ≤ α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hw.exp_bound_from_log_inequality, hw.small]
  exact T.exponential_bound_lemma_convolution_shift_and_tower_norm_bounds j hj k (negated_fin_embedding k) Q α E₁ E₂ (by omega) (onepoint_image_injective _ p hkp) hα₂ hα' hE

include hl
theorem scaled_point_distance_bound_sieve_approximation_bounds_2 {h : analytic_continuation_data.M.F} {e : ℝ}
    (hh : dist h (S.core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding k) (fun v => scaled_ker_projection S.T j α (height_inv_real_le_two E₁ E₂ (negated_fin_embedding k v)) E₂) Q)) ≤
      k * lo η lam * e) :
    dist (((k : ℝ≥0) * epsilon_bound_lo η lam)⁻¹ • h)
      (S.core_morphism_map (S.T.apply_martingale_transform j (α - 1 / k) (height_inv_real_le_two E₁ E₂ Q) ⊞₂ S.T.apply_martingale_transform j (1 / k) E₂)) ≤
      e + 2 * η * √(log_ratio_expr η) / k := by
  have hlo : 0 < lo η lam := by linarith [hw.lower_endpoint_bound]
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have h_wd_eq : 0 ≤ log_ratio_expr η := by linarith [hw.h_eta_bound_5, hw.pos]
  refine (dist_triangle _ (S.core_morphism_map (((k : ℝ≥0) * epsilon_bound_lo η lam)⁻¹ • one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding k)
    (fun v => scaled_ker_projection S.T j α (height_inv_real_le_two E₁ E₂ (negated_fin_embedding k v)) E₂) Q)) _).trans (add_le_add ?_ ?_)
  · rw [dense_embedding_data.nnonneg_smul, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_inv, NNReal.coe_mul, epsilon_bound_lo,
      Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact hh
  · rw [dense_embedding_data.embedding_is_isometry]
    refine ((truncated_let_statement hw hj hk hkp hα hα' hE Q S.T).2).trans ?_
    have : √(2 * log_ratio_expr η) ≤ 2 * √(log_ratio_expr η) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt h_wd_eq]⟩
    rw [show 2 * η * √(log_ratio_expr η) = η * (2 * √(log_ratio_expr η)) by ring]
    have := hw.pos.le
    gcongr

theorem weighted_sum_inequality_sieve_approximation_bounds_2 {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (T : flat_sequence W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t)
    (hη : η ≤ 1 / √t) (hβ : β ≤ lo η lam * √(log_ratio_expr η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - p_adic_norm_formula (scaled_ker_projection T j α (height_inv_real_le_two E₁ E₂ (negated_fin_embedding k v)) E₂)| ≤ β)
    (hb : |b - p_adic_norm_formula (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding k) (fun v => scaled_ker_projection T j α (height_inv_real_le_two E₁ E₂ (negated_fin_embedding k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * log_ratio_expr η) := by
  obtain ⟨h₁, -⟩ := truncated_let_statement hw hj hk hkp hα hα' hE Q T
  set x := fun v : Fin k => scaled_ker_projection T j α (height_inv_real_le_two E₁ E₂ (negated_fin_embedding k v)) E₂
  have hk₀ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.lower_endpoint_bound]
  have h_wd_eq : 0 ≤ log_ratio_expr η := by linarith [hw.h_eta_bound_5, hw.pos]
  have hS := bound_probabilistic_independence_bounds p (onepoint_image_injective (positive_valuation_set p) p hkp) x Q
  have hsq := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₁ v
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v => p_adic_norm_formula (x v))
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => ha v
  simp only [Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq hcs hsum
  have hab : |∑ v, a v - ∑ v, p_adic_norm_formula (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left hsum (by linarith))
  have hx : ∀ v, p_adic_norm_formula (x v) ≤ 2 * lo η lam * (√n * √(log_ratio_expr η)) := fun v => by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact convex_combination_bound_sieve_approximation_bounds_2 T hj ⟨by linarith, hα'⟩ h_wd_eq hlo (uniformity_scaled_pair hE _) (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1
  have one_point_weighted_sum_probabilistic_independence_bounds := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hx v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at one_point_weighted_sum_probabilistic_independence_bounds
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (j.zero_le.trans_lt hj)
  have key := quadratic_expression_inequality (k := k) (l := lo η lam) (η := η) (by linarith) hlo
    (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn) (Real.sqrt_nonneg _) hη
    ((abs_nonneg _).trans hb) hβ (Finset.sum_nonneg fun v _ => norm_nonneg_normed_cone_structure_3 _) one_point_weighted_sum_probabilistic_independence_bounds
  have hc := bound_on_b_times_a_minus_b (norm_nonneg_normed_cone_structure_3 _) hS hab hb (m := k * lo η lam * (hi_expand η lam - lo η lam))
    (by nlinarith)
  rw [Real.sq_sqrt h_wd_eq] at key
  nlinarith [mul_le_mul_of_nonneg_left hw.len (by positivity : (0 : ℝ) ≤ k * lo η lam)]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
