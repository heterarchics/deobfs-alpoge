import Proofs.local_height_telescoping
import Proofs.step_map_height_bounds
import Proofs.lattice_height_properties
import Proofs.lattice_matrix_height
import Proofs.log_absval_padic_sum

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace implies_sublattice_map_inequality
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem op_monotone_x (t : Matrix κ ι A.computable_with_exp_bound) {X Y : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem norm_multiplicative_algebraic_norm_height_bounds (s : Matrix μ κ A.computable_with_exp_bound) (t : Matrix κ ι A.computable_with_exp_bound) : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (s * t) =
    matrix_map_algebra_map_algebraic_number_theory_minkowski_3 s * matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t :=
  Matrix.map_mul (f := algebraMap A.computable_with_exp_bound A.F)

omit [Fintype ι] in
theorem map_preserves_identity_quotient_alg_hom_lattice_identities [DecidableEq ι] : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (1 : Matrix ι ι A.computable_with_exp_bound) = 1 := by
  ext i j
  simp only [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem scalar_identity_reduction [DecidableEq ι] (c : A.computable_with_exp_bound) :
    matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (c • (1 : Matrix ι ι A.computable_with_exp_bound)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem ring_hom_map_matrix_id (t : Matrix κ ι ℤ) : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_map_int_to_ring (𝓞 A.F) t) = matrix_map_int_to_ring A.F t := by
  ext i j
  simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring]

theorem op_identity_eq_id [DecidableEq ι] (X : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    A.B.op ℓ (1 : Matrix ι ι A.computable_with_exp_bound) X = X := by
  have e := A.B.op_matrix_map_eq ℓ (1 : Matrix ι ι ℤ) X
  rwa [show matrix_map_int_to_ring (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one] at e

theorem op_commutes_with_map_inverse [DecidableEq ι] {t t' : Matrix ι ι A.computable_with_exp_bound} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.map_stab ℓ (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t)) = A.B.op ℓ t (A.B.map_stab ℓ S) := by
  refine le_antisymm ?_ (A.B.tate_data ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.map_stab ℓ (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t)) = A.B.op ℓ t
        (A.B.op ℓ t' (A.B.map_stab ℓ (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t)))) := by
        rw [← A.B.op_mul, h', op_identity_eq_id]
    _ ≤ A.B.op ℓ t (A.B.map_stab ℓ ((S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t)).map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t'))) :=
        op_monotone_x A ℓ t (A.B.tate_data ℓ t' _)
    _ = A.B.op ℓ t (A.B.map_stab ℓ S) := by
        rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← norm_multiplicative_algebraic_norm_height_bounds, h, map_preserves_identity_quotient_alg_hom_lattice_identities, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem hilbert_matrix_reduction_compat (e : ℕ) : matrix_step_filtration_foundations.bidiagonal_matrix (1 : A.computable_with_exp_bound) 0 e =
    matrix_map_int_to_ring (𝓞 A.F) (matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℤ) 0 e) := by
  ext i j
  simp only [matrix_step_filtration_foundations.bidiagonal_matrix, matrix_map_int_to_ring, Matrix.map_apply]
  split_ifs <;> simp

theorem hilbert_matrix_left_inverse_exists (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ,
    r * matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℤ) 0 e = 1 :=
  matrix_step_filtration_foundations.coprime_sylvester_invertible isCoprime_one_left e

theorem map_hilbert_compat (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.map_stab ℓ (Y.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.bidiagonal_matrix (1 : A.computable_with_exp_bound) 0 e))) =
        (A.B.map_stab ℓ Y).map (matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := hilbert_matrix_left_inverse_exists e
  rw [hilbert_matrix_reduction_compat, ring_hom_map_matrix_id]
  exact bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems.step_map_height_bounds.basis_map_commutes_with_matrix_change A ℓ hr Y

theorem evaluation_of_sl2_at_point (hM : matrix_invertibility_property) {s Q : A.computable_with_exp_bound} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.computable_with_exp_bound) (w w' : Matrix (Fin e) (Fin e) A.computable_with_exp_bound),
      u' * u = 1 ∧ w' * w = 1 ∧ matrix_step_filtration_foundations.bidiagonal_matrix Q (-s) e = u' * (matrix_step_filtration_foundations.bidiagonal_matrix (1 : A.computable_with_exp_bound) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.computable_with_exp_bound s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem map_coprime_matrix_eq_op (hM : matrix_invertibility_property) {s Q : A.computable_with_exp_bound} (hc : IsCoprime s Q) (e : ℕ)
    (S : A.M.Sub (Fin e)) :
    A.B.map_stab ℓ (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.bidiagonal_matrix Q (-s) e))) =
        A.B.op ℓ (matrix_step_filtration_foundations.bidiagonal_matrix Q (-s) e) (A.B.map_stab ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := evaluation_of_sl2_at_point A hM hc e
  rw [hl, norm_multiplicative_algebraic_norm_height_bounds, norm_multiplicative_algebraic_norm_height_bounds, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map,
    op_commutes_with_map_inverse A ℓ (mul_eq_one_comm.1 hu), map_hilbert_compat, op_commutes_with_map_inverse A ℓ hw,
    ← A.B.op_matrix_map_eq, ← hilbert_matrix_reduction_compat, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]

theorem invariant_under_hilbert_map (hM : matrix_invertibility_property) (hL : well_behaved_module A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.scalar_operator_bounded q n) {s Q : A.computable_with_exp_bound} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.prime_eval_at_point q (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.bidiagonal_matrix Q (-s) e))) n = A.B.prime_eval_at_point q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := evaluation_of_sl2_at_point A hM hc e
  obtain ⟨r, hr⟩ := hilbert_matrix_left_inverse_exists e
  rw [hl, norm_multiplicative_algebraic_norm_height_bounds, norm_multiplicative_algebraic_norm_height_bounds, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map,
    hL.det_is_unit q u' u _ n (mul_eq_one_comm.1 hu) hn, witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, map_hilbert_compat,
    ring_like_structure_on_relation.map_invariance_under_split_epi hr (A.B.approx_dual_basis q _).1 n.pt.2, ← witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point,
        hL.det_is_unit q w w' S n hw hn]

omit [Fintype ι] in
theorem comap_smul_one_eq_scalar [DecidableEq ι] (c : ℤ) :
    matrix_map_int_to_ring (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.computable_with_exp_bound) • (1 : Matrix ι ι A.computable_with_exp_bound) := by
  ext i j
  simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_l_map_r_eq_id {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.computable_with_exp_bound}
    {r : Matrix (Fin e) (Fin (e + 1)) A.computable_with_exp_bound} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.computable_with_exp_bound) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 l)).map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 r) = S := by
  have hu : IsUnit ((((Q : A.computable_with_exp_bound) ^ e : A.computable_with_exp_bound) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← norm_multiplicative_algebraic_norm_height_bounds, hr, scalar_identity_reduction, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq hu,
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem map_l_intersect_kernel_r_trivial {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.computable_with_exp_bound}
    {r : Matrix (Fin e) (Fin (e + 1)) A.computable_with_exp_bound}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.computable_with_exp_bound) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 l) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.computable_with_exp_bound) ^ e : A.computable_with_exp_bound) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, ← norm_multiplicative_algebraic_norm_height_bounds, hr, scalar_identity_reduction,
    matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_comap_smul_matrix_eq hu, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one, inf_bot_eq, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3]

theorem lattice_det_measure_identity (hM : matrix_invertibility_property) {s : A.computable_with_exp_bound} {Q : ℕ} (hQ : 0 < Q)
    (hc : IsCoprime s (Q : A.computable_with_exp_bound)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.computable_with_exp_bound} (hr : r * matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) e = (Q : A.computable_with_exp_bound) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.relation_defect ℓ r (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * finite_strict_complete_distance.log_cubed_bound S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := height_scaling.rel_bound_with_matrix_map A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (height_map_properties_holds A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, show matrix_map_int_to_ring A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one] at hk
  rw [witt_vector_structure_algebraic_number_theory_minkowski.relation_defect, map_l_map_r_eq_id A hQ hr, map_coprime_matrix_eq_op A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.computable_with_exp_bound) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.computable_with_exp_bound) by
      push_cast; rfl, ← comap_smul_one_eq_scalar, A.B.op_matrix_map_eq,
    A.B.cross_rel ℓ _ (A.B.approx_dual_basis ℓ S).1.1 _ hq]
  exact hk

def primes_leq (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime

theorem sum_log_padic_val_eq_log_pow {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primes_leq Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (log_absval_as_sum_padic_valuations ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp

theorem height_bound_for_special_elements {s : A.computable_with_exp_bound} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.computable_with_exp_bound}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.computable_with_exp_bound) ^ (e - 1 - a)) : log_house x ≤
        ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ h_q_plus_one_bound) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.computable_with_exp_bound) ^ (e - 1 - a) : A.computable_with_exp_bound) : A.F) =
          ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤
            (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc log_house x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _

theorem measure_le_card (S : A.M.Sub ι) : finite_strict_complete_distance.log_cubed_bound S ≤ Fintype.card ι := by
  have h := finite_strict_complete_distance.val_strictMono_x.monotone (le_top : S ≤ ⊤)
  rwa [finite_strict_complete_distance.val_top_formula, A.top_val, mul_one] at h

end implies_sublattice_map_inequality

open implies_sublattice_map_inequality in
theorem main_theorem_assembly_implies_sublattice_inequality : implies_sublattice_map_inequality := by
  intro hM hD A q n s Q e S frame_condition hn hQ hc hs hS
  obtain ⟨r, hr, h_p_divides⟩ := hD A.computable_with_exp_bound s (Q : A.computable_with_exp_bound) e
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_q_plus_one_bound)
  obtain ⟨-, K⟩ := frame_condition.2 r (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) e))) _ (primes_leq Q)
    (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ hS) hc0 fun k i => height_bound_for_special_elements A hQ hs (h_p_divides k i)
  have hsum : ∑ ℓ ∈ primes_leq Q, Real.log ℓ *
      (A.B.relation_defect ℓ r (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) e)))).toReal =
          e * Real.log Q * finite_strict_complete_distance.log_cubed_bound S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.relation_defect ℓ r (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.computable_with_exp_bound) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * finite_strict_complete_distance.log_cubed_bound S := fun ℓ => by
      rw [lattice_det_measure_identity A ℓ hM hQ hc hr, ENNReal.toReal_ofReal
          (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, sum_log_padic_val_eq_log_pow hQ]
  rw [map_l_intersect_kernel_r_trivial A hQ hr, map_l_map_r_eq_id A hQ hr,
      (bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds.degree_bot_top_vanishing_height_correction_bilinear_congruence_3 A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold local_height_function bound_expression_main_estimates_and_descent
  rw [invariant_under_hilbert_map A hM frame_condition.1 hn hc]
  have hlg := measure_le_card A S
  rw [Fintype.card_fin] at hlg
  have h_rank_nonneg := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S
  have hσ : 0 ≤ log_discr_bound A.F := by unfold log_discr_bound; positivity
  have nonvanishing_log_representation := Real.log_nonneg h_q_plus_one_bound
  have hmid : finite_strict_complete_distance.log_cubed_bound S * Real.log Q ≤ e * Real.log Q * finite_strict_complete_distance.log_cubed_bound S - finite_strict_complete_distance.log_cubed_bound S *
      (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : finite_strict_complete_distance.log_cubed_bound S = 0 := le_antisymm (by simpa using hlg) h_rank_nonneg
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : finite_strict_complete_distance.log_cubed_bound S * log_discr_bound A.F ≤ e * log_discr_bound A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem unit_matrix_scalar_mul_main_estimates_and_descent {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem matrix_of_mul_unit {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ :
        Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem binomial_expansion_of_power {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    matrix_step_filtration_foundations.pair_to_monomial_matrix (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • matrix_step_filtration_foundations.single_entry_row R e i := by
  ext x c
  simp [matrix_step_filtration_foundations.pair_to_monomial_matrix, matrix_step_filtration_foundations.single_entry_row, Matrix.sum_apply, Fin.val_inj]

private theorem lattice_map_le_original {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {e : ℕ}
    (V : Fin e → M.Sub Unit) (i : Fin e) :
    (matrix_step_filtration_foundations.singletons_iInf V).map (matrix_step_filtration_foundations.single_entry_row K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (matrix_step_filtration_foundations.pi_sub_mem_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [mulVec_apply_x, matrix_step_filtration_foundations.single_entry_row, Fin.val_inj]

variable (A : masking_structure) (ℓ : Nat.Primes)

private theorem op_monotone_x {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.computable_with_exp_bound)
    {S S' : (A.prime_subgroup ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem op_image_le_total {ι : Type} [Fintype ι] (t : Matrix Unit ι A.computable_with_exp_bound) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.map_stab ℓ S) ≤ (A.prime_subgroup ℓ).T.o := by
  refine (A.B.tate_data ℓ t S).trans ?_
  rw [← (A.prime_subgroup ℓ).matrix_sub_top_eq_pow, ← A.B.uniform_avg_eq]
  exact (A.B.map_stab ℓ).mono le_top

private theorem scalar_matrix_map_le (c : A.computable_with_exp_bound) (V : A.M.Sub Unit) :
    V.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : base_tag_true A.M.W (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [mulVec_apply_x]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem op_preimage_scalar_le_self (c : A.computable_with_exp_bound) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.map_stab ℓ V) ≤ A.B.map_stab ℓ V :=
  (A.B.tate_data ℓ _ _).trans ((A.B.map_stab ℓ).mono (scalar_matrix_map_le A _ _))

private theorem coprime_scalar_op_trivial {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.computable_with_exp_bound)) (A.B.map_stab ℓ V) = A.B.map_stab ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.computable_with_exp_bound)) =
      matrix_map_int_to_ring A.computable_with_exp_bound ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.of_apply]
    push_cast
    rfl
  have boolean_component_weight : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.op_matrix_map_eq, A.B.cross_rel ℓ _ (A.B.approx_dual_basis ℓ V).1.1 _ hm0, boolean_component_weight, Nat.cast_zero,
    ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (A.B.approx_dual_basis ℓ V).1.1]

private theorem coprime_scalar_op_congruence (c d : A.computable_with_exp_bound) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m)
    (h : (m : A.computable_with_exp_bound) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.map_stab ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.map_stab ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.map_stab ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.computable_with_exp_bound)) (A.B.map_stab ℓ V)) := by
            rw [coprime_scalar_op_trivial A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.computable_with_exp_bound))
        (A.B.map_stab ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.map_stab ℓ V) := by
      rw [← matrix_of_mul_unit, mul_comm, h]

theorem secondary_main_theorem_operator_bound : operator_bound_from_coprime := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.computable_with_exp_bound := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with morphism_evaluation_at_points
  set g : Matrix (Fin 2) (Fin 2) A.computable_with_exp_bound := !![1, (N v : A.computable_with_exp_bound); 0, 1] with hg
  set galois_orbit_finiteness_2 : Fin e → Matrix Unit (Fin e) A.computable_with_exp_bound := fun i => matrix_step_filtration_foundations.single_entry_row A.computable_with_exp_bound e i * matrix_step_filtration_foundations.matrix_to_companion_matrix g e with hCf
  have hG : C.E.atom_collection e ≤ (matrix_step_filtration_foundations.singletons_iInf fun j : Fin e => Z j).map
      (matrix_step_filtration_foundations.matrix_to_companion_matrix (matrix_map_int_to_ring A.F (shear_update_and_product_bounds.pair_index_to_nat (N v))) e) := by
    have h0 : C.E.atom_collection e ≤ (matrix_step_filtration_foundations.singletons_iInf fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map
        (matrix_step_filtration_foundations.matrix_to_companion_matrix (C.E.g v) e) :=
      iInf_le (fun w => (matrix_step_filtration_foundations.singletons_iInf fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map
          (matrix_step_filtration_foundations.matrix_to_companion_matrix (C.E.g w) e)) v
    rwa [C.E.cast v, C.degree_shifted_map v, C.approximation_step_frobenius_approximation_convergence v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (galois_orbit_finiteness_2 i) (A.B.map_stab ℓ (C.E.atom_collection e)) ≤ A.B.map_stab ℓ (Z i) := by
    intro i
    refine (A.B.tate_data ℓ _ _).trans ((A.B.map_stab ℓ).mono ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ hG).trans ?_))
    have hgn : matrix_map_int_to_ring A.F (shear_update_and_product_bounds.pair_index_to_nat (N v)) * g.map (algebraMap A.computable_with_exp_bound A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, matrix_map_int_to_ring, shear_update_and_product_bounds.pair_index_to_nat, Matrix.mul_apply,
          Fin.sum_univ_two]
    have hc : (matrix_step_filtration_foundations.single_entry_row A.computable_with_exp_bound e i).map (algebraMap A.computable_with_exp_bound A.F) = matrix_step_filtration_foundations.single_entry_row A.F e i := by
      ext x c
      simp [matrix_step_filtration_foundations.single_entry_row, apply_ite (algebraMap A.computable_with_exp_bound A.F)]
    have ht : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (galois_orbit_finiteness_2 i) * matrix_step_filtration_foundations.matrix_to_companion_matrix (matrix_map_int_to_ring A.F (shear_update_and_product_bounds.pair_index_to_nat (N v))) e =
        matrix_step_filtration_foundations.single_entry_row A.F e i := by
      rw [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, Matrix.map_mul, hc, matrix_step_filtration_foundations.charpoly_map_commute, Matrix.mul_assoc, ← matrix_step_filtration_foundations.charpoly_mul_reversal, hgn,
          matrix_step_filtration_foundations.charpoly_one_x,
        Matrix.mul_one]
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ht]
    exact lattice_map_le_original _ i
  have homogeneous_form_eval_diophantine_approximation_main_2 : matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.computable_with_exp_bound) ^ (e - 1 - i)) * galois_orbit_finiteness_2 i := by
    have h1 : matrix_step_filtration_foundations.matrix_to_companion_matrix !![1, -(N v : A.computable_with_exp_bound); 0, 1] e * matrix_step_filtration_foundations.matrix_to_companion_matrix g e = 1 := by
      rw [← matrix_step_filtration_foundations.charpoly_mul_reversal]
      have : g * !![1, -(N v : A.computable_with_exp_bound); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, matrix_step_filtration_foundations.charpoly_one_x]
    calc matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) e
        = matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) e * matrix_step_filtration_foundations.matrix_to_companion_matrix !![1, -(N v : A.computable_with_exp_bound); 0, 1] e * matrix_step_filtration_foundations.matrix_to_companion_matrix g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = matrix_step_filtration_foundations.pair_to_monomial_matrix (u, (Q : A.computable_with_exp_bound)) e * matrix_step_filtration_foundations.matrix_to_companion_matrix g e := by
          rw [matrix_step_filtration_foundations.matrix_map_vec_mul]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [binomial_expansion_of_power, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, unit_matrix_scalar_mul_main_estimates_and_descent]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have preservation : ∀ i : ℕ, ((m ^ i : ℕ) : A.computable_with_exp_bound) * (u ^ i * (Q : A.computable_with_exp_bound) ^ (e - 1 - i)) =
      a ^ i * (b ^ i * (Q : A.computable_with_exp_bound) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [homogeneous_form_eval_diophantine_approximation_main_2]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.map_stab ℓ (C.E.atom_collection e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.computable_with_exp_bound))
        (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (op_monotone_x A ℓ _ (op_image_le_total A ℓ _ _))
  rw [A.B.op_mul]
  refine (op_monotone_x A ℓ _ (coef i)).trans ?_
  rw [coprime_scalar_op_congruence A ℓ _ _ (hm' i) (preservation i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [matrix_of_mul_unit, A.B.op_mul]
    refine le_sup_of_le_left ((op_monotone_x A ℓ _ (op_preimage_scalar_le_self A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j)
        (A.B.map_stab ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.computable_with_exp_bound) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, matrix_of_mul_unit, A.B.op_mul]
    exact le_sup_of_le_right (op_monotone_x A ℓ _ (op_image_le_total A ℓ _ _))

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
