import Proofs.filtration_data_infrastructure
import Proofs.bilinear_form_lattice_compat
import Proofs.submodular_bilinear_transfer
import Proofs.bilinear_form_congruence
import Proofs.degree_submodule_invariance
import Proofs.sylvester_matrix_invertibility
import Proofs.log_absval_padic_sum

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace padic_valuation_coefficient_bounds
open bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

theorem pow_mul_abs_bound {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem natAbs_coeff_bound_le_pow {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (matrix_step_filtration_foundations.sylvester_upper_matrix α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold matrix_step_filtration_foundations.sylvester_upper_matrix
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := pow_mul_abs_bound hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem natAbs_coeff2_bound_le_pow {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (matrix_step_filtration_foundations.sylvester_lower_matrix α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold matrix_step_filtration_foundations.sylvester_lower_matrix
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := pow_mul_abs_bound hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : masking_structure) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem map_matrix_mul_is_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring A.F (s * t) = matrix_map_int_to_ring A.F s * matrix_map_int_to_ring A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem map_scalar_identity [DecidableEq ι] (q : ℤ) : matrix_map_int_to_ring A.F (q • (1 : Matrix ι ι ℤ)) = (q : A.F) • 1 := by
  ext i j
  simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem submodule_map_comap_eq_self [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (matrix_map_int_to_ring A.F l)).map (matrix_map_int_to_ring A.F t) = S := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← map_matrix_mul_is_mul, h, map_scalar_identity,
    matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem map_inf_comap_eq_bot [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (matrix_map_int_to_ring A.F l) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, ← map_matrix_mul_is_mul, h, map_scalar_identity,
    matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_comap_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one, inf_bot_eq, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3]

theorem map_le_comap_sub [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (matrix_map_int_to_ring A.F l) ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t - matrix_map_int_to_ring A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_le_comap_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, ← matrix_map_sub_height_kernel.matrix_map_sub, ← map_matrix_mul_is_mul, Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show matrix_map_int_to_ring A.F (0 : Matrix ι ι ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_zero]
  exact le_top

theorem padic_val_height_bound [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S.map (matrix_map_int_to_ring A.F l))) :
    padicValInt ℓ q * finite_strict_complete_distance.log_cubed_bound S ≤ (A.B.local_relation_at_prime ℓ t (S.map (matrix_map_int_to_ring A.F l))).toReal := by
  have kernel_nonzero : A.B.local_relation_at_prime ℓ t (S.map (matrix_map_int_to_ring A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have group_action_jet_smoothness : (S.map (matrix_map_int_to_ring A.F l)).map (matrix_map_int_to_ring A.F s) = S := by
    simpa using submodule_map_comap_eq_self A one_ne_zero (by rw [hs, one_smul]) S
  have e := bilinear_form_congruence_invariance_result bilinear_form_top_bottom_condition_holds A ℓ t (q • s) (S.map (matrix_map_int_to_ring A.F l)) (map_le_comap_sub A h hs S)
  rw [e, submodular_transfer bilinear_form_top_bottom_condition_holds A ℓ q s _ hq, group_action_jet_smoothness] at kernel_nonzero ⊢
  rw [ENNReal.toReal_add (fun h' => kernel_nonzero (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem log_abs_q_height_bound [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0) (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S.map (matrix_map_int_to_ring A.F l))) :
    finite_strict_complete_distance.log_cubed_bound S * Real.log |(q : ℝ)| ≤ A.B.galois_action_hom t (S.map (matrix_map_int_to_ring A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.local_relation_at_prime ℓ t (S.map (matrix_map_int_to_ring A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((log_absval_as_sum_padic_valuations q).mul_left (finite_strict_complete_distance.log_cubed_bound S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padic_val_height_bound A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem real_mul_ineq (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem degree_bound_with_log_term (h_degree_bound_34 : bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.degree_subtract_image_bound) {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1) (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)} (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) :
    A.dg.deg (S.map (matrix_map_int_to_ring A.F l)) ≤ A.dg.deg S - finite_strict_complete_distance.log_cubed_bound S * Real.log (c.natAbs : ℝ) + 2 * entropy_bound_m (2 * e + 1) := by
  have hX : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S.map (matrix_map_int_to_ring A.F l)) := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := h_degree_bound_34 A t (S.map (matrix_map_int_to_ring A.F l)) (c.natAbs ^ (e - 1)) hX (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [map_inf_comap_eq_bot A hq h, submodule_map_comap_eq_self A hq h, (alias_of_degree_invariance A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := log_abs_q_height_bound A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at T
  have hm := real_mul_ineq e (L := finite_strict_complete_distance.log_cubed_bound S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty S ⊥, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end padic_valuation_coefficient_bounds

open padic_valuation_coefficient_bounds in
theorem degree_drop_under_map_trivial : ∀ (_ : bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.degree_subtract_image_bound), degree_drop_under_map_degree_bound_main_theorems_2 := by
  intro h_degree_bound_34 A p e S hcop hS
  obtain ⟨s, hs⟩ := matrix_step_filtration_foundations.coprime_sylvester_invertible hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degree_bound_with_log_term A h_degree_bound_34 hc hs (matrix_step_filtration_foundations.upper_sylvester_times_sylvester_eq_alpha_pow _ _ e)
      (natAbs_coeff_bound_le_pow le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degree_bound_with_log_term A h_degree_bound_34 hc hs (matrix_step_filtration_foundations.lower_sylvester_times_sylvester_eq_beta_pow _ _ e)
      (natAbs_coeff2_bound_le_pow (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
