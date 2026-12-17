module
public import Proofs.mollifier_step_functions
public import Proofs.frobenius_twist_construction
public import Proofs.step_function_matrix_poly
public import Proofs.diophantine_approx_matrices

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}

def matrix_linear_form_apply {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) (x : K × K) : K :=
  (g 0 0 : K) * x.1 + (g 0 1 : K) * x.2

open Classical in
def scaled_approximation {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (nd : Fin k → OnePoint K)
    (z : OnePoint K → M.F) (R : ℕ) (s : OnePoint K) : M.F :=
  evaluate_at_onepoint (Finset.univ.image nd) z R s

theorem diag_action_eq_linear_form {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k)
    {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hg : ∀ v, D.g v = matrix_map_int_to_ring K (parameterized_level_map v)) (v : Fin k) (x : K × K) :
    D.integral_step_def v x = matrix_linear_form_apply (parameterized_level_map v) x := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, matrix_linear_form_apply, hg, matrix_map_entrywise]

def build_sl2_family {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) (hfin : ∀ v, A.finite_step_range_condition (y v)) (Hn : ℕ) (hH : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn) :
    matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k :=
  { build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R hy with parameterized_level_map := parameterized_level_map, cast := fun _ => rfl, one := det_bound_divisibility, fin := hfin, H := Hn, bound := hH }

theorem degree_eq_kR {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) : ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R hy).total_rank_sum : ℝ) = k * R := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, build_diophantine_approx_data]

theorem evaluation_at_coprime_point {k : ℕ} {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z (nd v)) R) {s : OnePoint ℚ} (hs : (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 * p.2 = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * p.1) :
    scaled_approximation nd z R s = (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => z (nd v)) R hz).support_pair (int_pair_to_rat_pair p) := by
  classical
  unfold scaled_approximation
  exact fibonacci_eval_on_kernel_vector det_bound_divisibility hap hp hoff hnd (fun u => by simp) z hz hs

theorem main_approximation_and_sieve_bound (hA : d.good_curve_structure 2000) {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.finite_step_range_condition (z (nd v))) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 * p.2 = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * p.1) :
    A.finite_step_range_condition (scaled_approximation nd z R s) ∧ step_function_threshold_probabilistic_independence_bounds (scaled_approximation nd z R s) (k * R) ∧
      (scaled_approximation nd z R s).step_mean = ∑ v, (z (nd v)).step_mean ∧
      ∃ energy_minus_max_def : Nat.Primes → ℝ, (∀ P, 0 ≤ energy_minus_max_def P) ∧
        (∀ T : Finset Nat.Primes, ∑ P ∈ T, energy_minus_max_def P * Real.log P ≤
          2 * k * R * (∑ v, d.D (z (nd v)) + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ P : Nat.Primes,
          (Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0) →
          (∀ v, ¬ ((P : ℕ) : ℤ) ∣ parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2) →
          ∀ bilinear_form_nondegenerate_on_S : Fin k → OnePoint (algebraic_closure_zmod P), (∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (bilinear_form_nondegenerate_on_S v)) = 0) →
          ∀ z' : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F, (∀ v, z' (bilinear_form_nondegenerate_on_S v) = A.field_map P (z (nd v))) →
          ∀ s' : OnePoint (algebraic_closure_zmod P), (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s').1 * (p.2 : algebraic_closure_zmod P) = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s').2 * (p.1 : algebraic_closure_zmod P) →
            dist (A.field_map P (scaled_approximation nd z R s)) (scaled_approximation bilinear_form_nondegenerate_on_S z' R s') ^ 2 ≤ 4 * k * R * energy_minus_max_def P := by
  classical
  set D := build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => z (nd v)) R hz with hD
  set E := build_sl2_family parameterized_level_map det_bound_divisibility hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := evaluation_at_coprime_point det_bound_divisibility hap hp hoff hnd z hz hs
  have e1 : (E.total_rank_sum : ℝ) = k * R := degree_eq_kR parameterized_level_map det_bound_divisibility hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have eval_rename_sum_inr_eq_aeval_map : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  have h_scaled_eq : scaled_approximation nd z R s = D.mk_step_function_data.support_pair (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s) := by
    unfold scaled_approximation
    exact weighted_sum_via_enumeration D _ z R nd (fun u => by simp) (fun v => by rw [diag_action_eq_linear_form D (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact matroid_structure_entropy_decomposition_determinant_3.field_element_property D hfin (int_pair_to_rat_pair p)
  · rw [h_scaled_eq, ← e1]
    exact integrality_transfer (matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity D (one_point_nonzero_additive_combinatorics_sieve s))
  · rw [h_scaled_eq]
    exact matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum D (one_point_nonzero_additive_combinatorics_sieve s)
  · obtain ⟨energy_minus_max_def, h0, hS, h_main_bound_3⟩ := hA.goodReduction E
    refine ⟨energy_minus_max_def, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
      ring_nf
    · intro P hP h_field_membership bilinear_form_nondegenerate_on_S h_not_diff z' hz' s' hs'
      obtain ⟨E', h_k_exists_2⟩ := matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family.exists_reduction_mod_prime_submodule_elimination_and_entropy_3 E P hP
      have hg' : ∀ v, E'.g v = matrix_map_int_to_ring (algebraic_closure_zmod P) (parameterized_level_map v) := h_k_exists_2.1
      have hp' : ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) ≠ 0 := coprime_int_pair_nonzero_mod_p (P : ℕ) P.2.ne_one hp
      have h_y_bound_2 : E'.twisted_all_steps_in_complement ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
        refine ⟨hp', fun v => ?_⟩
        rw [diag_action_eq_linear_form E' hg']
        show (parameterized_level_map v 0 0 : algebraic_closure_zmod P) * (p.1 : algebraic_closure_zmod P) + (parameterized_level_map v 0 1 : algebraic_closure_zmod P) * (p.2 : algebraic_closure_zmod P) ≠ 0
        have h1 : ((parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 : ℤ) : algebraic_closure_zmod P) ≠ 0 := by
          rw [Ne, CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) (P : ℕ)]
          exact h_field_membership v
        push_cast at h1
        exact h1
      have hb := (h_main_bound_3 P E' h_k_exists_2).2 p h_y_bound_2
      have hF' : scaled_approximation bilinear_form_nondegenerate_on_S z' R s' = E'.support_pair ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
        unfold scaled_approximation
        rw [weighted_sum_via_enumeration E' _ z' R bilinear_form_nondegenerate_on_S (fun u => by simp) (fun v => by rw [diag_action_eq_linear_form E' hg']; exact h_not_diff v)
          (fun v => by rw [h_k_exists_2.2.1 v, hz' v]; rfl) (fun v => by rw [h_k_exists_2.2.2]; exact le_rfl) s']
        exact proportional_vectors_same_value E' (one_point_nonzero_additive_combinatorics_sieve s') h_y_bound_2 hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.total_rank_sum : ℝ) * energy_minus_max_def P := hb
        _ = 4 * k * R * energy_minus_max_def P := by rw [e1]; ring

theorem height_upper_bound_integer (hA : d.good_curve_structure 2000) {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.finite_step_range_condition (z (nd v))) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 * p.2 = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * p.1) :
    d.D (scaled_approximation nd z R s) ≤ ∑ v, d.D (z (nd v)) + ((k : ℝ) * R) ^ 2 * ht p +
      2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) := by
  set E := build_sl2_family parameterized_level_map det_bound_divisibility hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := evaluation_at_coprime_point det_bound_divisibility hap hp hoff hnd z hz hs
  have e1 : (E.total_rank_sum : ℝ) = k * R := degree_eq_kR parameterized_level_map det_bound_divisibility hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have eval_rename_sum_inr_eq_aeval_map : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  rw [hF]
  refine (hA.elliptic_height E p hp (coprime_pair_in_kernel det_bound_divisibility hap hp hoff _ R hz)).trans (le_of_eq ?_)
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
  ring_nf

end additive_combinatorics_sieve
