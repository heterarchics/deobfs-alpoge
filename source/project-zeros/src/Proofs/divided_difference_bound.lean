module

public import Proofs.gauss_sum_moment_function
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_approximation_bounds_3
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
import Proofs.det_truncation_invariance
import Proofs.finset_sum_cone_lemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

variable {r m k : ℕ}

theorem binomial_coefficient_identity_truncation_cone_approximation {R : Type*} [CommRing R] (main_conjunction_third_group_holds : m + k = r) (Z : Fin (r + 1) → R) (s : R) (i : Fin (m + 1)) :
    (((k + (i : ℕ)).choose k : ℕ) : R) * binomial_power_matrix s Z ⟨k + (i : ℕ), by have := i.isLt; omega⟩ =
      binomial_power_matrix s (comp_2 r k m Z) i := by
  subst main_conjunction_third_group_holds
  classical
  set theta_lattice_set : ℕ → R := fun l => if h : l < m + k + 1 then Z ⟨l, h⟩ else 0 with w_closure_le
  have cross_product_proportionality : ∀ (j : ℕ) (hj : j < m + k + 1), binomial_power_matrix s Z ⟨j, hj⟩ =
      ∑ l ∈ Finset.range (m + k + 1), ((l.choose j : ℕ) : R) * s ^ (l - j) * theta_lattice_set l := by
    intro j hj
    simp only [binomial_power_matrix, Matrix.mulVec, dotProduct, binomial_lower_triangular_matrix]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [w_closure_le, dif_pos l.isLt, Fin.eta]
  have graded_eigenvector_fixed : binomial_power_matrix s (comp_2 (m + k) k m Z) i =
      ∑ x ∈ Finset.range (m + 1), ((x.choose (i : ℕ) : ℕ) : R) * s ^ (x - i) *
        ((((x + k).choose k : ℕ) : R) * theta_lattice_set (x + k)) := by
    simp only [binomial_power_matrix, Matrix.mulVec, dotProduct, binomial_lower_triangular_matrix]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (l : ℕ) + k ≤ m + k := by omega
    have h2 : (l : ℕ) + k < m + k + 1 := by omega
    simp only [comp_2, w_closure_le, dif_pos h1, dif_pos h2]
  have hc : ∀ x : ℕ, (k + (i : ℕ)).choose k * (k + x).choose (k + (i : ℕ)) = x.choose i * (k + x).choose k := by
    intro x
    by_cases hix : (i : ℕ) ≤ x
    · have h := Nat.choose_mul (n := k + x) (k := k + (i : ℕ)) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
      rw [mul_comm, h, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k + x < k + (i : ℕ)), Nat.choose_eq_zero_of_lt (by omega : x < (i : ℕ))]
      simp
  rw [cross_product_proportionality (k + (i : ℕ)) (by omega), graded_eigenvector_fixed, show m + k + 1 = k + (m + 1) by ring, Finset.sum_range_add,
    Finset.sum_eq_zero (fun l hl => by
      rw [Finset.mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega : l < k + (i : ℕ))]
      simp), zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.add_sub_add_left, show x + k = k + x from add_comm x k]
  have hcR : (((k + (i : ℕ)).choose k : ℕ) : R) * (((k + x).choose (k + (i : ℕ)) : ℕ) : R) =
      ((x.choose (i : ℕ) : ℕ) : R) * (((k + x).choose k : ℕ) : R) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hc x]
  linear_combination (s ^ (x - (i : ℕ)) * theta_lattice_set (k + x)) * hcR

theorem divided_difference_reindex (hpr : r < p) (main_conjunction_third_group_holds : m + k = r) {a : mono_data m} (ha : all_satisfy_predicate n a)
    {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : ℤ) :
    cone_with_integer_shift S n (index_shift_operator r k a) Z v = cone_with_integer_shift S n a (fun ω => comp_2 r k m (Z ω)) v := by
  subst main_conjunction_third_group_holds
  classical
  have h_im_pos : uniform_random_variable fun ω => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω) := cone_evaluation_bounds.finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun α ω => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω) α) h_im_pos
  let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
    ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
  have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
  have ideal_restriction_norm_bound : ∀ α : Fin (m + k + 1), (α : ℕ) < k → index_shift_operator (m + k) k a α = 0 := by
    intro α hα
    funext j μ
    simp only [index_shift_operator]
    rw [dif_neg (fun h => absurd h.1 (by omega))]
    rfl
  have h_pow_bound_20 : ∀ α : Fin (m + k + 1), (hα : k ≤ (α : ℕ)) →
      index_shift_operator (m + k) k a α = a ⟨(α : ℕ) - k, by omega⟩ := by
    intro α hα
    funext j μ
    simp only [index_shift_operator]
    rw [dif_pos ⟨hα, by omega⟩]
  have hu : ∀ α, additive_combinatorics_sieve.mollifier_function_construction S n (index_shift_operator (m + k) k a α) (fun ω => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω) α) ∈ ℒ := by
    intro α
    by_cases hα : k ≤ (α : ℕ)
    · rw [h_pow_bound_20 α hα]; exact hmem α _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (ha _))
    · rw [ideal_restriction_norm_bound α (by omega), additive_combinatorics_sieve.Cone.P_zero_eq_zero S (cone_evaluation_bounds.finsupp_weight_graded_submodule.a_measurable h_im_pos α)]; exact convex_set_exists.zero
  simp only [cone_with_integer_shift, additive_combinatorics_sieve.Cone.cone_module_from_family]
  rw [convex_set_exists.finset_sum_embedding i hu ?_]
  · refine finset_sum_congr_modular_pair_constructions fun l _ => ?_
    have intertwining_structured_decomposition_partition_3 : index_shift_operator (m + k) k a (i l) = a l := by
      rw [h_pow_bound_20 (i l) (by rw [hi]; omega)]
      exact congrArg a (Fin.ext (by simp only [hi]; omega))
    have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
      intro hd
      have h1 : p ∣ (k + (l : ℕ)).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
      have := ((Fact.out : p.Prime).dvd_factorial).1 h1
      have := l.isLt
      omega
    have height_one_spectrum_of_maximal : (fun ω => binomial_power_matrix (v : ZMod (p ^ n)) (comp_2 (m + k) k m (Z ω)) l) =
        fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * binomial_power_matrix (v : ZMod (p ^ n)) (Z ω) (i l) := by
      funext ω
      rw [ZMod.coe_unitOfCoprime, ← binomial_coefficient_identity_truncation_cone_approximation rfl (Z ω) _ l]
      rfl
    simp only [Function.comp_apply]
    rw [intertwining_structured_decomposition_partition_3, height_one_spectrum_of_maximal, additive_combinatorics_sieve.Cone.cone_unit_scalar_invariance S (ha l) _ (cone_evaluation_bounds.finsupp_weight_graded_submodule.a_measurable h_im_pos (i l))]
  · intro α hα
    have := α.isLt
    have hlt : (α : ℕ) < k := by
      by_contra independent_on_Z
      exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
    show additive_combinatorics_sieve.mollifier_function_construction S n (index_shift_operator (m + k) k a α) (fun ω => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω) α) = 0
    rw [ideal_restriction_norm_bound α hlt]
    exact additive_combinatorics_sieve.Cone.P_zero_eq_zero S (cone_evaluation_bounds.finsupp_weight_graded_submodule.a_measurable h_im_pos α)

private theorem scaled_function_admissibility {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : bounded_support_function p n ϖ f) (c : ℕ) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (ϖ • (c • of_submodule f)) := by
  refine ⟨fun j => ?_, ⟨ϖ * c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · show Measurable fun μ => ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    exact (measurable_from_nat (f := fun q => ϖ • (c • (if j < q then (1 : ℝ≥0) else 0)))).comp hf.measurable
  · show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ * c
    split_ifs <;> simp
  · show ϖ • (c • (if j + 1 < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega : j < f μ) h2
    · simp
    · exact le_rfl
  · funext μ
    show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) = 0
    rw [if_neg (by have := hf.le μ; omega), _root_.smul_zero, _root_.smul_zero]

theorem divided_difference_height_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} {f : ℝ → ℕ}
    (hf : bounded_support_function p n ϖ f) (main_conjunction_third_group_holds : m + k = r) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    weighted_average_moment_function S n ϖ m k f (fun ω => comp_2 r k m (Z ω)) =
      ϖ⁻¹ • fibonacci_map_zmod_p p (three_point_finset p)
        (three_branch_moment_function S n (index_shift_operator r k (ϖ • scaled_indicator_tuple (m := m) (fun i => 3 * (m - i)) f))
          (index_shift_operator r k (ϖ • scaled_indicator_tuple (m := m) (fun i => 3 * (m - i)) f))
          (ϖ • scaled_indicator_tuple (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) f) Z) (option_int_type.mk_word p (some 0)) := by
  subst main_conjunction_third_group_holds
  classical
  have hrows : all_satisfy_predicate n (ϖ • scaled_indicator_tuple (m := m) (fun i => 3 * (m - i)) f) := fun i => scaled_function_admissibility hf _
  have hinf : cone_reversed_coefficients S n (ϖ • scaled_indicator_tuple (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => comp_2 (m + k) k m (Z ω)) =
      cone_reversed_coefficients S n (ϖ • scaled_indicator_tuple (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun α ω => Z ω α) one_point_weighted_sum_probabilistic_independence_bounds
    let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
      ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
    have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
    have hu : ∀ α, additive_combinatorics_sieve.mollifier_function_construction S n ((ϖ • scaled_indicator_tuple (m := m + k)
        (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) (Fin.rev α)) (fun ω => Z ω α) ∈ ℒ :=
      fun α => hmem α _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (scaled_function_admissibility hf _))
    simp only [cone_reversed_coefficients, additive_combinatorics_sieve.Cone.cone_module_from_family, Function.comp_apply]
    rw [convex_set_exists.finset_sum_embedding i hu ?_]
    · refine finset_sum_congr_modular_pair_constructions fun l _ => ?_
      simp only [Function.comp_apply]
      have hl := l.isLt
      have h_degree_bound_28 : ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) = m - l := by rw [Fin.val_rev, hi]; omega
      have fin_rev_val : ((Fin.rev l : Fin (m + 1)) : ℕ) = m - l := by rw [Fin.val_rev]; omega
      have height_bound_bilinear : (ϖ • scaled_indicator_tuple (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev (i l)) = (ϖ • scaled_indicator_tuple (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l) := by
        show ϖ • ((if ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev (i l) : ℕ)) else 0) •
          of_submodule f) = ϖ • ((4 * (m - (Fin.rev l : ℕ) + k)) • of_submodule f)
        have e : 4 * (m + k - (m - (l : ℕ))) = 4 * (m - (m - (l : ℕ)) + k) := by omega
        rw [h_degree_bound_28, fin_rev_val, if_pos (Nat.sub_le m l), e]
      have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
        intro hd
        have h1 : p ∣ (k + (l : ℕ)).factorial := by
          rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
          exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
        have := ((Fact.out : p.Prime).dvd_factorial).1 h1
        omega
      have height_one_spectrum_of_maximal : (fun ω => comp_2 (m + k) k m (Z ω) l) =
          fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * Z ω (i l) := by
        funext ω
        rw [ZMod.coe_unitOfCoprime]
        simp only [comp_2]
        rw [dif_pos (by omega)]
        exact congrArg₂ (· * ·) (by rw [Nat.add_comm (l : ℕ) k])
          (congrArg (Z ω) (Fin.ext (by rw [hi]; show (l : ℕ) + k = k + l; omega)))
      rw [height_bound_bilinear, height_one_spectrum_of_maximal]
      exact additive_combinatorics_sieve.Cone.cone_unit_scalar_invariance S (scaled_function_admissibility hf _ :
        additive_combinatorics_sieve.decreasing_truncated_sequence_prop n ((ϖ • scaled_indicator_tuple (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l))) _
        (cone_evaluation_bounds.finsupp_weight_graded_submodule.a_measurable one_point_weighted_sum_probabilistic_independence_bounds (i l))
    · intro α hα
      have := α.isLt
      have hlt : (α : ℕ) < k := by
        by_contra independent_on_Z
        exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
      have hz : (ϖ • scaled_indicator_tuple (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev α) = 0 := by
        show ϖ • ((if ((Fin.rev α : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev α : ℕ)) else 0) •
          of_submodule f) = 0
        rw [if_neg (by rw [Fin.val_rev]; omega), zero_smul, _root_.smul_zero]
      show additive_combinatorics_sieve.mollifier_function_construction S n _ (fun ω => Z ω α) = 0
      rw [hz]
      exact additive_combinatorics_sieve.Cone.P_zero_eq_zero S (cone_evaluation_bounds.finsupp_weight_graded_submodule.a_measurable one_point_weighted_sum_probabilistic_independence_bounds α)
  have almost_every : three_branch_moment_function S n (ϖ • scaled_indicator_tuple (m := m) (fun i => 3 * (m - i)) f) (ϖ • scaled_indicator_tuple (m := m) (fun i => 3 * (m - i)) f)
      (ϖ • scaled_indicator_tuple (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => comp_2 (m + k) k m (Z ω)) =
      three_branch_moment_function S n (index_shift_operator (m + k) k (ϖ • scaled_indicator_tuple (m := m) (fun i => 3 * (m - i)) f))
        (index_shift_operator (m + k) k (ϖ • scaled_indicator_tuple (m := m) (fun i => 3 * (m - i)) f))
        (ϖ • scaled_indicator_tuple (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    funext w
    unfold three_branch_moment_function
    split_ifs
    · exact hinf
    · exact (divided_difference_reindex S hpr rfl hrows one_point_weighted_sum_probabilistic_independence_bounds (-2)).symm
    · exact (divided_difference_reindex S hpr rfl hrows one_point_weighted_sum_probabilistic_independence_bounds (-1)).symm
  unfold weighted_average_moment_function
  rw [almost_every]

end spectral_character_approximation.truncation_cone_approximation
