module
public import Proofs.galois_field_data_construction
public import Proofs.frobenius_twist_construction
public import Proofs.step_function_matrix_poly
public import Proofs.sl2_modular_approximation
public import Proofs.sl2_matrix_family_eval
import Proofs.reduction_map_congruence
import Proofs.zeta_frobenius_convergence
import Proofs.step_projection_volume

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def linear_form_apply_field_galois_approximation {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (x : K × K) : K :=
  f (g 0 0) * x.1 + f (g 0 1) * x.2

theorem diag_action_eq_linear_form {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (f : 𝓞 L →+* K)
    {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hg : ∀ v, D.g v = (parameterized_level_map v).map f) (v : Fin k) (x : K × K) :
    D.linear_combination_of_evaluations v x = linear_form_apply_field_galois_approximation f (parameterized_level_map v) x := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, linear_form_apply_field_galois_approximation, hg]

def build_sl2_family (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) (hfin : ∀ v, w.finite_step_range_condition (y v)) (Hn : ℕ) (term_cwfroh : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ Hn) : w.matrix_family_structure k :=
  { build_diophantine_approx_data w parameterized_level_map differentiability_of_matrix_determinant hap y R hy with
    parameterized_level_map := parameterized_level_map
    cast := fun _ => rfl
    one := differentiability_of_matrix_determinant
    fin := hfin
    H := Hn
    one_le := term_cwfroh
    bound := hH }

theorem degree_eq_kR (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) : ((build_diophantine_approx_data w parameterized_level_map differentiability_of_matrix_determinant hap y R hy).is_real_vector : ℝ) = k * R := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, build_diophantine_approx_data]

theorem evaluation_at_coprime_point (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, linear_form_apply_field_galois_approximation (algebraMap (𝓞 L) L) (parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z (nd v)) R) {s : OnePoint L} (hs : (matrix_step_filtration_foundations.scaled_y0 s).1 * (p.2 : L) = (matrix_step_filtration_foundations.scaled_y0 s).2 * (p.1 : L)) :
    of_mem_x nd z R s = (build_diophantine_approx_data w parameterized_level_map differentiability_of_matrix_determinant hap (fun v => z (nd v)) R hz).box_sum_over_finite_set ((p.1 : L), (p.2 : L)) := by
  classical
  unfold of_mem_x
  exact fibonacci_eval_on_kernel_vector w differentiability_of_matrix_determinant hap hp hoff hnd (fun u => by simp) z hz hs

theorem main_approximation_and_sieve_bound (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {Hn : ℕ} (term_cwfroh : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ Hn) {p : 𝓞 L × 𝓞 L} (hp : IsCoprime p.1 p.2)
    (hp₁ : NumberField.house (p.1 : L) ≤ Hn) (hp₂ : NumberField.house (p.2 : L) ≤ Hn)
    (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, linear_form_apply_field_galois_approximation (algebraMap (𝓞 L) L) (parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.finite_step_range_condition (z (nd v))) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z (nd v)) R)
    (s : OnePoint L) (hs : (matrix_step_filtration_foundations.scaled_y0 s).1 * (p.2 : L) = (matrix_step_filtration_foundations.scaled_y0 s).2 * (p.1 : L)) :
    w.finite_step_range_condition (of_mem_x nd z R s) ∧ step_function_threshold_probabilistic_independence_bounds (of_mem_x nd z R s) (k * R) ∧
      (of_mem_x nd z R s).step_mean = ∑ v, (z (nd v)).step_mean ∧
      ∃ energy_minus_max_def : transcendental_witness L → ℝ, (∀ q, 0 ≤ energy_minus_max_def q) ∧
        (∀ T : Finset (transcendental_witness L), ∑ q ∈ T, energy_minus_max_def q * w.normalized_log_norm_field_ext_galois_submodule q ≤
          2 * k * R * (∑ v, w.conductor_sum (z (nd v)) + w.supported_by_K_only * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ q : transcendental_witness L,
          (Pairwise fun v v' => q.1.ι (parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0) ≠ 0) →
          (∀ v, q.1.ι (parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2) ≠ 0) →
          ∀ bilinear_form_nondegenerate_on_S : Fin k → OnePoint (algebraic_closure_zmod q.1.P), (∀ v, linear_form_apply_field_galois_approximation q.1.ι (parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (bilinear_form_nondegenerate_on_S v)) = 0) →
          ∀ z' : OnePoint (algebraic_closure_zmod q.1.P) → (w.A.res q.1.P).M.F, (∀ v, z' (bilinear_form_nondegenerate_on_S v) = w.field_map q (z (nd v))) →
          ∀ s' : OnePoint (algebraic_closure_zmod q.1.P), (matrix_step_filtration_foundations.scaled_y0 s').1 * q.1.ι p.2 = (matrix_step_filtration_foundations.scaled_y0 s').2 * q.1.ι p.1 →
            dist (w.field_map q (of_mem_x nd z R s)) (of_mem_x bilinear_form_nondegenerate_on_S z' R s') ^ 2 ≤ 4 * k * R * energy_minus_max_def q := by
  classical
  set D := build_diophantine_approx_data w parameterized_level_map differentiability_of_matrix_determinant hap (fun v => z (nd v)) R hz with hD
  set E := build_sl2_family w parameterized_level_map differentiability_of_matrix_determinant hap (fun v => z (nd v)) R hz hfin Hn term_cwfroh hH with hE
  have hF := evaluation_at_coprime_point w differentiability_of_matrix_determinant hap hp hoff hnd z hz hs
  have e1 : (E.is_real_vector : ℝ) = k * R := degree_eq_kR w parameterized_level_map differentiability_of_matrix_determinant hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have g_inverse_lipschitz : (∑ v, w.conductor_sum (E.z v)) = ∑ v, w.conductor_sum (z (nd v)) := rfl
  have h_involution_preserves : D.bounded_prime_predicate ((p.1 : L), (p.2 : L)) := coprime_pair_in_kernel w differentiability_of_matrix_determinant hap hp hoff _ R hz
  have h_scaled_eq : of_mem_x nd z R s = D.prime_power_vanishing.box_sum_over_finite_set (matrix_step_filtration_foundations.scaled_y0 s) := by
    unfold of_mem_x
    exact weighted_sum_via_enumeration D _ z R nd (fun u => by simp)
      (fun v => by rw [diag_action_eq_linear_form D (algebraMap (𝓞 L) L) (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  have hp0 : p ≠ 0 := fun h0 => by
    have h1 : p.1 = 0 := congrArg Prod.fst h0
    have h2 : p.2 = 0 := congrArg Prod.snd h0
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    have hN : w.finite_step_range_condition (D.prime_power_vanishing.box_sum_over_finite_set ((p.1 : L), (p.2 : L))) := (w.entropy_admissible.node E p Hn hp0 term_cwfroh hp₁ hp₂).1
    rwa [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid D h_involution_preserves] at hN
  · rw [h_scaled_eq, ← e1]
    exact integrality_transfer (matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity D (one_point_nonzero_additive_combinatorics_sieve s))
  · rw [h_scaled_eq]
    exact matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum D (one_point_nonzero_additive_combinatorics_sieve s)
  · obtain ⟨energy_minus_max_def, h0, hS, h_main_bound_2⟩ := w.entropy_admissible.goodReduction E
    refine ⟨energy_minus_max_def, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, g_inverse_lipschitz]
      ring_nf
    · intro q hq_2 twisted_steps bilinear_form_nondegenerate_on_S h_not_diff z' hz' s' hs'
      let E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res q.1.P).M k :=
        { g := fun v => (parameterized_level_map v).map q.1.ι
          det := fun v => by
            rw [det_one_preserved_under_ring_map _ _ (differentiability_of_matrix_determinant v)]
            exact one_ne_zero
          reduced_matrix_construction := fun v v' hvv' => cross_product_nonzero_preserved _ (hq_2 hvv')
          z := fun v => w.field_map q (z (nd v))
          R := fun _ => R
          int := fun v => (w.res q).preserves_congruence (hz v) }
      have h_k_exists_3 : E.matrix_family_local_compat q E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
      have hp' : (q.1.ι p.1, q.1.ι p.2) ≠ 0 := by
        intro h0
        have hc := hp.map q.1.ι
        rw [show q.1.ι p.1 = 0 from congrArg Prod.fst h0, show q.1.ι p.2 = 0 from congrArg Prod.snd h0] at hc
        exact not_isCoprime_zero_zero hc
      have h_y_bound_3 : E'.bounded_prime_predicate (q.1.ι p.1, q.1.ι p.2) := by
        refine ⟨hp', fun v => ?_⟩
        rw [diag_action_eq_linear_form E' q.1.ι (fun _ => rfl)]
        have h1 := twisted_steps v
        rw [map_add, map_mul, map_mul] at h1
        exact h1
      have hb := (h_main_bound_2 q E' h_k_exists_3).2 p h_y_bound_3
      have hF' : of_mem_x bilinear_form_nondegenerate_on_S z' R s' = E'.box_sum_over_finite_set (q.1.ι p.1, q.1.ι p.2) := by
        unfold of_mem_x
        rw [weighted_sum_via_enumeration E' _ z' R bilinear_form_nondegenerate_on_S (fun u => by simp)
          (fun v => by rw [diag_action_eq_linear_form E' q.1.ι (fun _ => rfl)]; exact h_not_diff v)
          (fun v => (hz' v).symm) (fun v => le_rfl) s']
        exact proportional_vectors_same_value E' (one_point_nonzero_additive_combinatorics_sieve s') h_y_bound_3 hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.is_real_vector : ℝ) * energy_minus_max_def q := hb
        _ = 4 * k * R * energy_minus_max_def q := by rw [e1]; ring

theorem height_upper_bound_integer (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {Hn : ℕ} (term_cwfroh : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * (p.1 : 𝓞 L) + parameterized_level_map v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, linear_form_apply_field_galois_approximation (algebraMap (𝓞 L) L) (parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.finite_step_range_condition (z (nd v))) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z (nd v)) R)
    (s : OnePoint L) (hs : (matrix_step_filtration_foundations.scaled_y0 s).1 * (p.2 : L) = (matrix_step_filtration_foundations.scaled_y0 s).2 * (p.1 : L)) :
    w.conductor_sum (of_mem_x nd z R s) ≤ ∑ v, w.conductor_sum (z (nd v)) +
      w.supported_by_K_only * ((k : ℝ) * R) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * R + 1)) + ht p) := by
  have hc1 : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := map_intCast (algebraMap (𝓞 L) L) p.1
  have norm_inv_two_complex_le_one : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := map_intCast (algebraMap (𝓞 L) L) p.2
  set E := build_sl2_family w parameterized_level_map differentiability_of_matrix_determinant hap (fun v => z (nd v)) R hz hfin Hn term_cwfroh hH with hE
  have hF : of_mem_x nd z R s = E.box_sum_over_finite_set ((p.1 : L), (p.2 : L)) := by
    rw [evaluation_at_coprime_point (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w differentiability_of_matrix_determinant hap hp.intCast hoff hnd z hz
      (by simpa [hc1, norm_inv_two_complex_le_one] using hs)]
    simp only [hc1, norm_inv_two_complex_le_one]
    rfl
  have h_involution_preserves : E.bounded_prime_predicate ((p.1 : L), (p.2 : L)) := by
    have h := coprime_pair_in_kernel (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w differentiability_of_matrix_determinant hap hp.intCast hoff (fun v => z (nd v)) R hz
    simp only [hc1, norm_inv_two_complex_le_one] at h
    exact h
  have e1 : (E.is_real_vector : ℝ) = k * R := degree_eq_kR w parameterized_level_map differentiability_of_matrix_determinant hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have g_inverse_lipschitz : (∑ v, w.conductor_sum (E.z v)) = ∑ v, w.conductor_sum (z (nd v)) := rfl
  rw [hF]
  refine (((w.entropy_admissible.holds_scheme_height_bounds E).2 p hp h_involution_preserves).2).trans (le_of_eq ?_)
  rw [e1, e2, g_inverse_lipschitz]

theorem height_upper_bound_algebraic (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {Hn : ℕ} (term_cwfroh : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ Hn) (u : 𝓞 L)
    (hoff : ∀ v, parameterized_level_map v 0 0 * u + parameterized_level_map v 0 1 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, linear_form_apply_field_galois_approximation (algebraMap (𝓞 L) L) (parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.finite_step_range_condition (z (nd v))) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z (nd v)) R)
    (s : OnePoint L) (hs : (matrix_step_filtration_foundations.scaled_y0 s).1 = (matrix_step_filtration_foundations.scaled_y0 s).2 * (u : L)) :
    w.conductor_sum (of_mem_x nd z R s) ≤ ∑ v, w.conductor_sum (z (nd v)) +
      w.supported_by_K_only * ((k : ℝ) * R) ^ 2 * Real.log (2 * (Hn + NumberField.house (u : L)) * ((k : ℝ) * R + 1)) := by
  have h1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
  have h_nonzero_linear_comb : ∀ v, parameterized_level_map v 0 0 * u + parameterized_level_map v 0 1 * 1 ≠ 0 := fun v => by simpa using hoff v
  set E := build_sl2_family w parameterized_level_map differentiability_of_matrix_determinant hap (fun v => z (nd v)) R hz hfin Hn term_cwfroh hH with hE
  have hF : of_mem_x nd z R s = E.box_sum_over_finite_set ((u : L), 1) := by
    rw [evaluation_at_coprime_point (p := (u, 1)) w differentiability_of_matrix_determinant hap isCoprime_one_right h_nonzero_linear_comb hnd z hz (by simpa [h1] using hs)]
    simp only [h1]
    rfl
  have h_involution_preserves : E.bounded_prime_predicate ((u : L), 1) := by
    have h := coprime_pair_in_kernel (p := (u, 1)) w differentiability_of_matrix_determinant hap isCoprime_one_right h_nonzero_linear_comb (fun v => z (nd v)) R hz
    simp only [h1] at h
    exact h
  have e1 : (E.is_real_vector : ℝ) = k * R := degree_eq_kR w parameterized_level_map differentiability_of_matrix_determinant hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have g_inverse_lipschitz : (∑ v, w.conductor_sum (E.z v)) = ∑ v, w.conductor_sum (z (nd v)) := rfl
  rw [hF]
  refine (((w.entropy_admissible.holds_scheme_height_bounds E).1 u h_involution_preserves).2).trans (le_of_eq ?_)
  rw [e1, e2, g_inverse_lipschitz]

end additive_combinatorics_sieve.Field.field_galois_approximation
