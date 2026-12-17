import Proofs.germ_height_bound
import Proofs.size_tower_growth_bounds

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open NumberField Module Height bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.distance_completeness smooth_proper_scheme_over_field
open MvPolynomial
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility)
open Fintype (card)

namespace germ_implication_e

section Norms
variable (hL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : surjective_valuation_structure F)
include hL

private theorem bound_ge_one (N : ℕ+) : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1

private theorem log_bound_nonneg_bound_function_properties (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg (bound_ge_one hL w N)

private theorem log_bound_mul_bound_function_properties (N M : ℕ+) :
    Real.log (w.bound (N * M)) = Real.log (w.bound N) + Real.log (w.bound M) := by
  rw [((hL F).2.1 w N M).2.1, Real.log_mul (zero_lt_one.trans_le (bound_ge_one hL w N)).ne'
    (zero_lt_one.trans_le (bound_ge_one hL w M)).ne']

private theorem log_bound_pow (N : ℕ+) (k : ℕ) :
    Real.log (w.bound (N ^ k)) = k * Real.log (w.bound N) := by
  induction k with
  | zero =>
    have h := log_bound_mul_bound_function_properties hL w 1 1
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ k ih =>
    rw [pow_succ, log_bound_mul_bound_function_properties hL w, ih]
    push_cast
    ring

private theorem bound_mono_dvd {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (bound_ge_one hL w N)) (bound_ge_one hL w _)

private theorem log_bound_mono_exponent (N : ℕ+) {S S' : ℕ} (h : S ≤ S') :
    Real.log (w.bound (lift_scale_factor N S)) ≤ Real.log (w.bound (lift_scale_factor N S')) := by
  refine Real.log_le_log (zero_lt_one.trans_le (bound_ge_one hL w _)) (bound_mono_dvd hL w ?_)
  simp only [lift_scale_factor, PNat.pow_coe, PNat.mul_coe]
  refine (pow_dvd_pow_of_dvd (mul_dvd_mul_left _ ?_) S).trans (pow_dvd_pow _ h)
  simp only [computable_factorial_computable_function_closure_5, PNat.mk_coe]
  exact Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h)

private theorem norm_prod_bound_function_properties {ι : Type} [Fintype ι] (f : ι → F) :
    w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem norm_pos_bound_function_properties {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x 1).2.2.1 fun h => hx ((((hL F).1 w x 1).2.2.2.1).1 h.symm)

private theorem le_bound_function_properties {ι : Type} (x : ι → F) : archimedean_correction_term w x ≤ w.mean_log_abs_norm := by
  unfold archimedean_correction_term
  split_ifs
  · exact le_rfl
  · exact ((hL F).2.1 w 1 1).2.2.1

end Norms

private theorem finite_place_one_plus_small_bound_function_properties {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F}
    (hy : v y < 1) : v (1 + y) = 1 := by
  have h1 : v 1 = 1 := by rw [FinitePlace.coe_apply]; exact map_one _
  have hn : v (-y) = v y := by
    rw [FinitePlace.coe_apply, FinitePlace.coe_apply]
    exact AbsoluteValue.map_neg _ y
  have hle : v (1 + y) ≤ 1 :=
    (FinitePlace.add_le v 1 y).trans (by rw [h1]; exact max_le le_rfl hy.le)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h2 := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, h1, hn] at h2
  exact absurd (h2.trans_lt (max_lt hlt hy)) (lt_irrefl 1)

private theorem unit_existence_for_update (hL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : surjective_valuation_structure F)
    (N : ℕ+) {n : ℕ} (y : Fin n → F) (hy : ∀ i, w.norm (y i) ≤ w.bound N) (hy0 : ∀ i, y i ≠ 0) :
    ∃ S : Finset (Fin n), (∀ i, (if i ∈ S then 1 + y i else y i) ≠ 0) ∧
      ∑ i, Real.log (w.norm (if i ∈ S then 1 + y i else y i)) +
        archimedean_correction_term w (fun i => if i ∈ S then 1 + y i else y i) ≤ (n + 1) * Real.log (w.bound N) := by
  have hB := log_bound_nonneg_bound_function_properties hL w N
  by_cases hc : ∃ v : FinitePlace F, w = Sum.inr v ∧ w.bound N = 1
  · obtain ⟨v, rfl, hb1⟩ := hc
    set S : Finset (Fin n) := Finset.univ.filter fun i => v (y i) < 1 with hS
    have house_one_le_one_house_function_and_theta_polynomials : ∀ i, v (if i ∈ S then 1 + y i else y i) = 1 := by
      intro i
      by_cases hi : v (y i) < 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [hS] using hi))]
        exact finite_place_one_plus_small_bound_function_properties v hi
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [hS] using hi))]
        have h := hy i
        rw [hb1] at h
        exact le_antisymm h (not_lt.1 hi)
    refine ⟨S, fun i => FinitePlace.pos_iff.1 (by rw [house_one_le_one_house_function_and_theta_polynomials i]; exact one_pos), ?_⟩
    have hch : archimedean_correction_term (Sum.inr v : surjective_valuation_structure F) (fun i => if i ∈ S then 1 + y i else y i) = 0 := by
      unfold archimedean_correction_term
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_exists.2 fun i h => h (house_one_le_one_house_function_and_theta_polynomials i)))]
    have hsum :
        ∑ i, Real.log (surjective_valuation_structure.norm (Sum.inr v : surjective_valuation_structure F) (if i ∈ S then 1 + y i else y i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [show surjective_valuation_structure.norm (Sum.inr v : surjective_valuation_structure F) _ = v _ from rfl, house_one_le_one_house_function_and_theta_polynomials i, Real.log_one]
    rw [hsum, hch]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hB
    linarith
  · refine ⟨∅, fun i => by simpa using hy0 i, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hsum : ∑ i, Real.log (w.norm (y i)) ≤ n * Real.log (w.bound N) := by
      calc ∑ i, Real.log (w.norm (y i)) ≤ ∑ _i : Fin n, Real.log (w.bound N) :=
            Finset.sum_le_sum fun i _ => Real.log_le_log (norm_pos_bound_function_properties hL w (hy0 i)) (hy i)
        _ = n * Real.log (w.bound N) := by simp
    have hch : archimedean_correction_term w (fun i => y i) ≤ Real.log (w.bound N) := by
      by_cases hb1 : w.bound N = 1
      · rcases w with v | v
        · unfold archimedean_correction_term
          split_ifs
          · exact hB
          · exact hB
        · exact absurd ⟨v, rfl, hb1⟩ hc
      · exact (le_bound_function_properties hL w _).trans (((hL F).2.1 w N 1).2.2.2 hb1)
    linarith

private theorem wronskian_product_identity_bound_function_properties {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (hu : ∀ i, u i ≠ 0) :
    wronskian_determinant_diophantine_approximation_framework_2_2 D u * ∏ i, u i = to_matrix D u := by
  have hj : to_matrix D u = (Matrix.of fun a i => D a (u i)).det := by
    rw [to_matrix, ← Matrix.det_transpose]
    rfl
  have h : (Matrix.of fun a i => D a (u i)) = Matrix.of fun a i => u i * (D a (u i) / u i) := by
    ext a i
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_row u (Matrix.of fun a i => D a (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [hj, h, h', wronskian_determinant_diophantine_approximation_framework_2_2, mul_comm]

private theorem growth_bound_function_properties (a k : ℕ) : 1000 * threshold_power a k ≤ threshold_power a (k + 1) := by
  rw [tower_succ_step_height_bound_roth_theorem]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem germ_condition_transfer {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (h_a_le_l : a ≤ L') (hle : L' + threshold_power a k' ≤ L + threshold_power a k) :
    𝒢.valuation_compatibility_state_machine_expansion a X L' k' :=
  ⟨h.1, h_a_le_l, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (monotone_in_Y_bound (by have := h.2.2.1; omega) le_rfl (size_monotone_inductive_step_arithmetic hle) hs)⟩

section approximation_condition_weighted_triple_approximation
variable (hR : germ_closure_properties_height_bound_roth_theorem_2) {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {a L : ℕ}
include hR

private theorem mono_L {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {f : 𝒢.K} (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L₁ f) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L₂ f :=
  (hR F 𝒢 0 2 L₁).1 2 L₂ f (by norm_num) le_rfl h hf

private theorem size_bound_derivation (h_val_compat_3 : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 3) {f : 𝒢.K} (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L f)
    (k : Fin 𝒢.s) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (L + threshold_power a 2) (𝒢.D k f) :=
  (hR F 𝒢 a 2 L).2.2.2.2.2.1 f (𝒢.D k) (𝒢.germ_monotone (by norm_num) h_val_compat_3) hf
    fun i => ((hR F 𝒢 a 2 L).2.1 le_rfl).1.2 k i

private theorem product_bound_function_properties (hsa : 𝒢.s ≤ a) (ha : 0 < a) (h_a_le_l : a ≤ L) {f g : 𝒢.K}
    (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L f) (hg : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L g) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (L + threshold_power a 1) (f * g) :=
  size_bound_mul 𝒢 (hR F 𝒢 a 2 L).2.2.2.1 hsa ha h_a_le_l le_rfl hf hg

omit hR in
private theorem determinant_x (h_jacobian_comp : wit_jacobian_composition) (h_val_compat_3 : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 3)
    (M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K) (hM : ∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (L + threshold_power a 2 + threshold_power a 1) (M i j)) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (L + threshold_power a 2 + threshold_power a 1 + threshold_power a 2) M.det := by
  have c2 : 1000 * threshold_power a 2 ≤ threshold_power a 3 := growth_bound_function_properties a 2
  have c1 : 1000 * threshold_power a 1 ≤ threshold_power a 2 := growth_bound_function_properties a 1
  have h_a_le_l := h_val_compat_3.2.1
  have h := h_jacobian_comp F 𝒢 a 2 (L + threshold_power a 2 + threshold_power a 1) (germ_condition_transfer h_val_compat_3 (by omega) (by omega))
  exact (h.2.1 (Fin 𝒢.s) M (by simpa using h_val_compat_3.1) hM).1

private theorem bound_via_construction_with_degree_offsets (h_jacobian_comp : wit_jacobian_composition) (h_val_compat_3 : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 3) (ha : 0 < a)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L (u i)) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (L + threshold_power a 2 + threshold_power a 1 + threshold_power a 2) (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u) := by
  have hc := binomial_coefficient_positivity a 2
  have h_a_le_l := h_val_compat_3.2.1
  have h := determinant_x 𝒢 h_jacobian_comp h_val_compat_3 (Matrix.of fun k i => 𝒢.D k (u i) / u i) fun k i => by
    have hinv := ((hR F 𝒢 a 2 L).2.2.2.2.1 (u i) (𝒢.germ_monotone (by norm_num) h_val_compat_3) (hu i)).2
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact product_bound_function_properties hR 𝒢 h_val_compat_3.1 ha (by omega) (size_bound_derivation hR 𝒢 h_val_compat_3 (hu i) k)
      (mono_L hR 𝒢 (by omega) hinv)
  exact h

private theorem bound_via_bound_function_properties (h_jacobian_comp : wit_jacobian_composition) (h_val_compat_3 : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 3)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L (u i)) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (L + threshold_power a 2 + threshold_power a 1 + threshold_power a 2) (to_matrix 𝒢.D u) := by
  have h := determinant_x 𝒢 h_jacobian_comp h_val_compat_3 (Matrix.of fun i k => 𝒢.D k (u i)) fun i k =>
    mono_L hR 𝒢 (by omega) (size_bound_derivation hR 𝒢 h_val_compat_3 (hu i) k)
  exact h

end approximation_condition_weighted_triple_approximation

end germ_implication_e

open germ_implication_e in
theorem main_result_height_bound_roth_theorem_4 : germ_implication_e := by
  intro hPL hR h_jacobian_comp wronskian_vanishing_membership F _ _ 𝒢 a L s t b w N h_val_compat_3 ht hb h_const_apply
  dsimp only
  unfold Germ.germ_log_inequality
  have hsa : 𝒢.s ≤ a := h_val_compat_3.1
  have h_a_le_l : a ≤ L := h_val_compat_3.2.1
  have c1 : 1000 * threshold_power a 1 ≤ threshold_power a 2 := growth_bound_function_properties a 1
  have c2 : 1000 * threshold_power a 2 ≤ threshold_power a 3 := growth_bound_function_properties a 2
  have matrix_divisibility_implies_subspace_preservation : 1000 * threshold_power a 3 ≤ threshold_power a 4 := growth_bound_function_properties a 3
  have four_element_fin_vector : 1000 * threshold_power a 4 ≤ threshold_power a 5 := growth_bound_function_properties a 4
  have c0 := binomial_coefficient_positivity a 1
  have hc0 : threshold_power a 0 = 1 := by simp [threshold_power]
  have h_val_compat_state : 𝒢.valuation_compatibility_state_machine_expansion a 2 (L + threshold_power a 2 + threshold_power a 1 + threshold_power a 2 + threshold_power a 1) 0 :=
    germ_condition_transfer h_val_compat_3 (by omega) (by omega)
  have h_sq_bound_2 := log_bound_mono_exponent hPL w N (size_monotone_inductive_step_arithmetic
    (show L + threshold_power a 2 + threshold_power a 1 + threshold_power a 2 + threshold_power a 1 + threshold_power a 4 ≤ L + threshold_power a 5 by omega))
  have hN' : Real.log (w.bound (N ^ (𝒢.s + 1) * lift_scale_factor N (size (L + threshold_power a 5)))) =
      (𝒢.s + 1) * Real.log (w.bound N) + Real.log (w.bound (lift_scale_factor N (size (L + threshold_power a 5)))) := by
    rw [log_bound_mul_bound_function_properties hPL w, log_bound_pow hPL w]
    push_cast
    ring
  have hB := log_bound_nonneg_bound_function_properties hPL w N
  have hB' := mul_nonneg (by positivity : (0 : ℝ) ≤ 𝒢.s + 1) hB
  have hΛ := bound_ge_one hPL w
    (lift_scale_factor N (size (L + threshold_power a 2 + threshold_power a 1 + threshold_power a 2 + threshold_power a 1 + threshold_power a 4)))
  have htT : ∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (L + threshold_power a 2 + threshold_power a 1 + threshold_power a 2 + threshold_power a 1) (t j) :=
    fun j => mono_L hR 𝒢 (by omega) (ht j)
  have bound_le_t : b ∈ 𝒢.z.A := hb.1
  have htA : ∀ j, t j ∈ 𝒢.z.A := fun j => (ht j).1
  have l_ne_one := (hPL F).1 w
  have norm_zero_2 : w.norm 0 = 0 := ((l_ne_one 0 0).2.2.2.1).2 rfl
  refine ⟨fun Φ hΦ h_factorization_13 h_bound_129 h_analytic_cond => ?_, fun h_factorization_13 hO => ?_⟩
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at h_factorization_13
      omega
    have : Fintype Φ := hΦ.fintype
    have hcard : card (Fin s) + card (Fin 𝒢.s → Φ) ≤ a := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.toFinset_card,
        ← Set.ncard_eq_toFinset_card']
      exact h_factorization_13
    have hsize : ∀ j : Fin 𝒢.s → Φ, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (L + threshold_power a 2 + threshold_power a 1 + threshold_power a 2 + threshold_power a 1)
        (b * wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D fun i => (j i : 𝒢.K)) := fun j =>
      product_bound_function_properties hR 𝒢 hsa ha (by omega) (mono_L hR 𝒢 (by omega) hb)
        (bound_via_construction_with_degree_offsets hR 𝒢 h_jacobian_comp h_val_compat_3 ha fun i => h_bound_129 _ (j i).2)
    obtain ⟨j, hj0, hj⟩ := wronskian_vanishing_membership F (Fin s) (Fin 𝒢.s → Φ) 𝒢 a _ t
      (fun j => b * wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D fun i => (j i : 𝒢.K)) h_val_compat_state hcard htT hsize
      (fun O hO => by
        obtain ⟨u, hu, h1⟩ := h_analytic_cond O hO
        exact ⟨fun i => ⟨u i, hu i⟩, h1⟩) w N h_const_apply
    set u : Fin 𝒢.s → 𝒢.K := fun i => (j i : 𝒢.K) with hu
    have comap_eq_p : wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ∈ 𝒢.z.A := (bound_via_construction_with_degree_offsets hR 𝒢 h_jacobian_comp h_val_compat_3 ha fun i => h_bound_129 _ (j i).2).1
    have j_squared_eq_neg_one : wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ≠ 0 := right_ne_zero_of_mul hj0
    rw [valuation_val_mul 𝒢.z bound_le_t comap_eq_p, (l_ne_one _ _).1] at hj
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u)) := by
      by_contra h
      push Not at h
      exact absurd (hj.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have corollary_Q : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (l_ne_one _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have h_wronskian_norm_pos : 0 < w.norm (𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u)) := lt_of_le_of_ne (l_ne_one _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have nonvanishing_log_representation := Real.log_le_log one_pos hj
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul corollary_Q.ne' h_wronskian_norm_pos.ne']
      at nonvanishing_log_representation
    refine ⟨u, fun i => (j i).2, j_squared_eq_neg_one, ?_⟩
    have hch := le_bound_function_properties hPL w (𝒢.z.val ∘ u)
    rw [hN']
    linarith
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at h_factorization_13
      omega
    have hcard : card (Fin s) + card (Fin 𝒢.s → Fin s) ≤ a := by
      simpa [Fintype.card_fun, Fintype.card_fin] using h_factorization_13
    obtain ⟨I, hI0, hI⟩ := wronskian_vanishing_membership F (Fin s) (Fin 𝒢.s → Fin s) 𝒢 a _ t
      (fun I => b * to_matrix 𝒢.D (t ∘ I)) h_val_compat_state hcard htT
      (fun I => product_bound_function_properties hR 𝒢 hsa ha (by omega) (mono_L hR 𝒢 (by omega) hb)
        (bound_via_bound_function_properties hR 𝒢 h_jacobian_comp h_val_compat_3 fun i => ht (I i))) hO w N h_const_apply
    set J := to_matrix 𝒢.D (t ∘ I) with left_kernel_of_one_minus_eps
    have comap_eq_p : J ∈ 𝒢.z.A := (bound_via_bound_function_properties hR 𝒢 h_jacobian_comp h_val_compat_3 fun i => ht (I i)).1
    have j_squared_eq_neg_one : J ≠ 0 := right_ne_zero_of_mul hI0
    have height_of_finite_family_nonneg : ∀ i, t (I i) ≠ 0 := fun i h0 => j_squared_eq_neg_one (by
      rw [left_kernel_of_one_minus_eps, to_matrix]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun k => by simp [h0])
    rw [valuation_val_mul 𝒢.z bound_le_t comap_eq_p, (l_ne_one _ _).1] at hI
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val J) := by
      by_contra h
      push Not at h
      exact absurd (hI.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have corollary_Q : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (l_ne_one _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have h_wronskian_norm_pos : 0 < w.norm (𝒢.z.val J) := lt_of_le_of_ne (l_ne_one _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have nonvanishing_log_representation := Real.log_le_log one_pos hI
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul corollary_Q.ne' h_wronskian_norm_pos.ne']
      at nonvanishing_log_representation
    have hzJ : 𝒢.z.val J ≠ 0 := fun h => by rw [h, norm_zero_2] at h_wronskian_norm_pos; exact lt_irrefl _ h_wronskian_norm_pos
    have h_wronskian_in_z : wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D (t ∘ I) ∈ 𝒢.z.A :=
      (bound_via_construction_with_degree_offsets hR 𝒢 h_jacobian_comp h_val_compat_3 ha fun i => ht (I i)).1
    have hy0 : ∀ i, 𝒢.z.val (t (I i)) ≠ 0 := by
      have H_product_rule : 𝒢.z.val J = 𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D (t ∘ I)) * ∏ i, 𝒢.z.val (t (I i)) := by
        rw [left_kernel_of_one_minus_eps, ← wronskian_product_identity_bound_function_properties 𝒢.D (t ∘ I) height_of_finite_family_nonneg,
          valuation_val_mul 𝒢.z h_wronskian_in_z (val_phi_finset_prod 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).1,
          (val_phi_finset_prod 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).2]
        rfl
      rw [H_product_rule] at hzJ
      exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hzJ) i (Finset.mem_univ i)
    obtain ⟨S, hS0, h_intro_19⟩ := unit_existence_for_update hPL w N (fun i => 𝒢.z.val (t (I i)))
      (fun i => h_const_apply (I i)) hy0
    set u : Fin 𝒢.s → 𝒢.K := fun i => if i ∈ S then 1 + t (I i) else t (I i) with hu
    have h_u_leq_abs_a : ∀ i, u i ∈ 𝒢.z.A := fun i => by
      simp only [hu]
      split_ifs
      · exact 𝒢.z.A.add_mem 𝒢.z.A.one_mem (htA _)
      · exact htA _
    have complex_sign_to_zmod2 : 𝒢.z.val ∘ u =
        fun i => if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)) := by
      funext i
      simp only [Function.comp_apply, hu]
      split_ifs
      · rw [valuation_additive_height_bound_algebraic_independence 𝒢.z 𝒢.z.A.one_mem (htA _), val_phi_one]
      · rfl
    have h_z_nonzero : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => by
      have h := congrFun complex_sign_to_zmod2 i
      simp only [Function.comp_apply] at h
      rw [h]
      exact hS0 i
    have hu0 : ∀ i, u i ≠ 0 := fun i h0 => h_z_nonzero i (by rw [h0, val_zero_eq_zero_cost_monotonicity_and_valuation_properties])
    have det_ratio_eq : to_matrix 𝒢.D u = J := by
      rw [left_kernel_of_one_minus_eps, to_matrix, to_matrix]
      congr 1
      ext i k
      simp only [Matrix.of_apply, hu, Function.comp_apply]
      split_ifs <;> simp
    have v_le_bound_expr : wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u * ∏ i, u i = J := (wronskian_product_identity_bound_function_properties 𝒢.D u hu0).trans det_ratio_eq
    have h_c_times_e_ne_zero : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hu0 i
    have height_log_bound_2 : wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ∈ 𝒢.z.A := by
      rw [eq_div_of_mul_eq h_c_times_e_ne_zero v_le_bound_expr, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      exact 𝒢.z.A.mul_mem comap_eq_p (𝒢.z.A.prod_mem fun i _ => 𝒢.isLocal _ (h_u_leq_abs_a i) (h_z_nonzero i))
    have h_log_nonneg_19 : wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ≠ 0 := fun h0 => j_squared_eq_neg_one (by rw [← v_le_bound_expr, h0, zero_mul])
    have h_vec_mul_zero : 𝒢.z.val J = 𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u) * ∏ i, 𝒢.z.val (u i) := by
      rw [← v_le_bound_expr, valuation_val_mul 𝒢.z height_log_bound_2 (val_phi_finset_prod 𝒢.z Finset.univ _ fun i _ => h_u_leq_abs_a i).1,
        (val_phi_finset_prod 𝒢.z Finset.univ _ fun i _ => h_u_leq_abs_a i).2]
    have h_eval_vanishes : 𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u) ≠ 0 := fun h => hzJ (by rw [h_vec_mul_zero, h, zero_mul])
    have disjoint_not_mem : Real.log (w.norm (𝒢.z.val J)) = Real.log (w.norm (𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u))) +
        ∑ i, Real.log (w.norm (𝒢.z.val (u i))) := by
      rw [h_vec_mul_zero, (l_ne_one _ _).1, norm_prod_bound_function_properties hPL w, Real.log_mul (norm_pos_bound_function_properties hPL w h_eval_vanishes).ne'
        (Finset.prod_ne_zero_iff.2 fun i _ => (norm_pos_bound_function_properties hPL w (h_z_nonzero i)).ne'),
        Real.log_prod fun i _ => (norm_pos_bound_function_properties hPL w (h_z_nonzero i)).ne']
    have hsum : ∑ i, Real.log (w.norm (𝒢.z.val (u i))) =
        ∑ i, Real.log (w.norm (if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)))) :=
      Finset.sum_congr rfl fun i _ => by rw [← Function.comp_apply (f := 𝒢.z.val), complex_sign_to_zmod2]
    refine ⟨u, fun i => ?_, h_log_nonneg_19, ?_⟩
    · simp only [hu]
      split_ifs
      · exact Or.inr ⟨I i, rfl⟩
      · exact Or.inl ⟨I i, rfl⟩
    · rw [complex_sign_to_zmod2, hN']
      linarith

end bounded_height_framework_2.V.height_bound_roth_theorem
