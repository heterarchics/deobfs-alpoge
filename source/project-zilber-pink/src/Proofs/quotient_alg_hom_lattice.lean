import Proofs.local_height_descent_bounds
import Proofs.step_map_height
import Proofs.submodular_bilinear_transfer
import Proofs.bilinear_form_lattice_compat
import Proofs.degree_submodule_invariance
import Proofs.padic_val_log_sum

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace implies_sublattice_map_inequality
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem op_monotone_x (t : Matrix κ ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) {X Y : (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem map_mul_is_mul (s : Matrix μ κ A.main_hypotheses_bundle_automorphic_transfer_framework_2) (t : Matrix κ ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) : quotient_alg_hom_cyclotomic_quotient_ring_construction (s * t) = quotient_alg_hom_cyclotomic_quotient_ring_construction s * quotient_alg_hom_cyclotomic_quotient_ring_construction t :=
  Matrix.map_mul (f := algebraMap A.main_hypotheses_bundle_automorphic_transfer_framework_2 A.F)

omit [Fintype ι] in
theorem map_preserves_identity_quotient_alg_hom_lattice_identities [DecidableEq ι] : quotient_alg_hom_cyclotomic_quotient_ring_construction (1 : Matrix ι ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) = 1 := by
  ext i j
  simp only [quotient_alg_hom_cyclotomic_quotient_ring_construction, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem scalar_identity_reduction [DecidableEq ι] (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) :
    quotient_alg_hom_cyclotomic_quotient_ring_construction (c • (1 : Matrix ι ι A.main_hypotheses_bundle_automorphic_transfer_framework_2)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [quotient_alg_hom_cyclotomic_quotient_ring_construction, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem ring_hom_map_matrix_id (t : Matrix κ ι ℤ) : quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring (𝓞 A.F) t) = matrix_map_int_to_ring A.F t := by
  ext i j
  simp [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_map_int_to_ring]

theorem identity_matrix_image_is_self [DecidableEq ι] (X : (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : A.B.op ℓ (1 : Matrix ι ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) X = X := by
  have e := A.B.op_matrix_map_eq ℓ (1 : Matrix ι ι ℤ) X
  rwa [show matrix_map_int_to_ring (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at e

theorem op_inverse_commutes_with_map [DecidableEq ι] {t t' : Matrix ι ι A.main_hypotheses_bundle_automorphic_transfer_framework_2} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)) = A.B.op ℓ t (A.B.conjugate_tau ℓ S) := by
  refine le_antisymm ?_ (A.B.tate_data ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)) = A.B.op ℓ t (A.B.op ℓ t' (A.B.conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)))) := by
        rw [← A.B.op_mul, h', identity_matrix_image_is_self]
    _ ≤ A.B.op ℓ t (A.B.conjugate_tau ℓ ((S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)).map (quotient_alg_hom_cyclotomic_quotient_ring_construction t'))) := op_monotone_x A ℓ t (A.B.tate_data ℓ t' _)
    _ = A.B.op ℓ t (A.B.conjugate_tau ℓ S) := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← map_mul_is_mul, h, map_preserves_identity_quotient_alg_hom_lattice_identities, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

theorem comap_one_eq_int_comap (e : ℕ) : matrix_step_filtration_foundations.bidiagonal_matrix (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) 0 e = matrix_map_int_to_ring (𝓞 A.F) (matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℤ) 0 e) := by
  ext i j
  simp only [matrix_step_filtration_foundations.bidiagonal_matrix, matrix_map_int_to_ring, Matrix.map_apply]
  split_ifs <;> simp

theorem left_inverse_of_companion_one (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ, r * matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℤ) 0 e = 1 :=
  matrix_step_filtration_foundations.coprime_companion_right_inverse isCoprime_one_left e

theorem comap_map_companion_commutes (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.conjugate_tau ℓ (Y.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) 0 e))) = (A.B.conjugate_tau ℓ Y).map (matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := left_inverse_of_companion_one e
  rw [comap_one_eq_int_comap, ring_hom_map_matrix_id]
  exact bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems.step_map_height_bounds.step_map_matrix_commute A ℓ hr Y

theorem sl2_evaluation_decomposition (hM : matrix_factorization_existence_main_estimates_and_descent) {s Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.main_hypotheses_bundle_automorphic_transfer_framework_2) (w w' : Matrix (Fin e) (Fin e) A.main_hypotheses_bundle_automorphic_transfer_framework_2),
      u' * u = 1 ∧ w' * w = 1 ∧ matrix_step_filtration_foundations.bidiagonal_matrix Q (-s) e = u' * (matrix_step_filtration_foundations.bidiagonal_matrix (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.main_hypotheses_bundle_automorphic_transfer_framework_2 s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem comap_map_companion_eq_op (hM : matrix_factorization_existence_main_estimates_and_descent) {s Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix Q (-s) e))) = A.B.op ℓ (matrix_step_filtration_foundations.bidiagonal_matrix Q (-s) e) (A.B.conjugate_tau ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := sl2_evaluation_decomposition A hM hc e
  rw [hl, map_mul_is_mul, map_mul_is_mul, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp,
    op_inverse_commutes_with_map A ℓ (mul_eq_one_comm.1 hu), comap_map_companion_commutes, op_inverse_commutes_with_map A ℓ hw,
    ← A.B.op_matrix_map_eq, ← comap_one_eq_int_comap, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]

theorem comap_map_companion_preserves_measure (hM : matrix_factorization_existence_main_estimates_and_descent) (hL : well_behaved_module A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.scalar_operator_bounded q n) {s Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.prime_eval_at_point q (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix Q (-s) e))) n = A.B.prime_eval_at_point q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := sl2_evaluation_decomposition A hM hc e
  obtain ⟨r, hr⟩ := left_inverse_of_companion_one e
  rw [hl, map_mul_is_mul, map_mul_is_mul, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp,
    hL.det_is_unit_5 q u' u _ n (mul_eq_one_comm.1 hu) hn, structure_tate_data.prime_eval_at_point, comap_map_companion_commutes,
    ring_like_structure_on_relation.height_invariant_under_invertible_map hr (A.B.approx_dual_basis q _).1 n.pt.2, ← structure_tate_data.prime_eval_at_point, hL.det_is_unit_5 q w w' S n hw hn]


omit [Fintype ι] in
theorem map_scalar_identity [DecidableEq ι] (c : ℤ) :
    matrix_map_int_to_ring (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) • (1 : Matrix ι ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) := by
  ext i j
  simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem submodule_map_comap_eq_self {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.main_hypotheses_bundle_automorphic_transfer_framework_2} {r : Matrix (Fin e) (Fin (e + 1)) A.main_hypotheses_bundle_automorphic_transfer_framework_2} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction l)).map (quotient_alg_hom_cyclotomic_quotient_ring_construction r) = S := by
  have hu : IsUnit ((((Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ e : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← map_mul_is_mul, hr, scalar_identity_reduction, matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map hu, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

theorem map_inf_comap_eq_bot {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.main_hypotheses_bundle_automorphic_transfer_framework_2} {r : Matrix (Fin e) (Fin (e + 1)) A.main_hypotheses_bundle_automorphic_transfer_framework_2}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction l) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (quotient_alg_hom_cyclotomic_quotient_ring_construction r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ e : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, ← map_mul_is_mul, hr, scalar_identity_reduction,
    matroid_structure_entropy_decomposition_determinant_4.Sub.comap_smul_eq_comap hu, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection, inf_bot_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3]

theorem comap_map_companion_measure_formula (hM : matrix_factorization_existence_main_estimates_and_descent) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} {Q : ℕ} (hQ : 0 < Q) (hc : IsCoprime s (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hr : r * matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (-s) e = (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.relation_defect ℓ r (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * finite_strict_complete_distance.theta_log_map S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := relation_bound_matrix_map.rel_bound_with_matrix_map A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (bilinear_form_top_bottom_condition_holds A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, show matrix_map_int_to_ring A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at hk
  rw [structure_tate_data.relation_defect, submodule_map_comap_eq_self A hQ hr, comap_map_companion_eq_op A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) by push_cast; rfl, ← map_scalar_identity, A.B.op_matrix_map_eq,
    A.B.cross_rel ℓ _ (A.B.approx_dual_basis ℓ S).1.1 _ hq]
  exact hk

def primes_leq (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime

theorem sum_log_padic_val_eq_log_pow {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primes_leq Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (has_sum_log_padic_val_int ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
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

theorem log_house_bound_by_infinite_places {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.main_hypotheses_bundle_automorphic_transfer_framework_2}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ (e - 1 - a)) : log_house x ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ h_q_plus_one_bound) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ (e - 1 - a) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F) = ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤ (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc log_house x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _

theorem measure_le_card (S : A.M.Sub ι) : finite_strict_complete_distance.theta_log_map S ≤ Fintype.card ι := by
  have h := finite_strict_complete_distance.val_strictMono_x.monotone (le_top : S ≤ ⊤)
  rwa [finite_strict_complete_distance.rank_top_formula, A.lift_sum_formula, mul_one] at h

end implies_sublattice_map_inequality

open implies_sublattice_map_inequality in
theorem main_theorem_holds : implies_sublattice_map_inequality := by
  intro hM hD A q n s Q e S frame_condition hn hQ hc hs hS
  obtain ⟨r, hr, h_p_divides⟩ := hD A.main_hypotheses_bundle_automorphic_transfer_framework_2 s (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) e
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_q_plus_one_bound)
  obtain ⟨-, K⟩ := frame_condition.2 r (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (-s) e))) _ (primes_leq Q)
    (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hS) hc0 fun k i => log_house_bound_by_infinite_places A hQ hs (h_p_divides k i)
  have hsum : ∑ ℓ ∈ primes_leq Q, Real.log ℓ *
      (A.B.relation_defect ℓ r (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (-s) e)))).toReal = e * Real.log Q * finite_strict_complete_distance.theta_log_map S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.relation_defect ℓ r (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.bidiagonal_matrix (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * finite_strict_complete_distance.theta_log_map S := fun ℓ => by
      rw [comap_map_companion_measure_formula A ℓ hM hQ hc hr, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, sum_log_padic_val_eq_log_pow hQ]
  rw [map_inf_comap_eq_bot A hQ hr, submodule_map_comap_eq_self A hQ hr, (bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds.alias_of_degree_invariance A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold local_height_with_log_weight bound_expression_main_estimates_and_descent
  rw [comap_map_companion_preserves_measure A hM frame_condition.1 hn hc]
  have hlg := measure_le_card A S
  rw [Fintype.card_fin] at hlg
  have h_rank_nonneg := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S
  have hσ : 0 ≤ log_discr_bound A.F := by unfold log_discr_bound; positivity
  have nonvanishing_log_representation := Real.log_nonneg h_q_plus_one_bound
  have hmid : finite_strict_complete_distance.theta_log_map S * Real.log Q ≤ e * Real.log Q * finite_strict_complete_distance.theta_log_map S - finite_strict_complete_distance.theta_log_map S * (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : finite_strict_complete_distance.theta_log_map S = 0 := le_antisymm (by simpa using hlg) h_rank_nonneg
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : finite_strict_complete_distance.theta_log_map S * log_discr_bound A.F ≤ e * log_discr_bound A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
