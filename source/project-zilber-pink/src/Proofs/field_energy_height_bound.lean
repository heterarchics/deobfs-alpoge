module
public import Proofs.projection_module_properties
public import Proofs.field_galois_approximation_4
public import Proofs.weighted_prime_exception
public import Proofs.zeta_frobenius_convergence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def field_energy_function (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (E : w.matrix_family_structure k) : ℝ :=
  2 * E.is_real_vector * (∑ v, w.conductor_sum (E.z v) + w.supported_by_K_only * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector))

private theorem one_point_coord_nonzero {K : Type} [Field K] (s : OnePoint K) : matrix_step_filtration_foundations.scaled_y0 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [matrix_step_filtration_foundations.scaled_y0]
  | coe a => simp [matrix_step_filtration_foundations.scaled_y0]

private theorem one_point_cross_product_nonzero {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (matrix_step_filtration_foundations.scaled_y0 s).1 * (matrix_step_filtration_foundations.scaled_y0 t).2 - (matrix_step_filtration_foundations.scaled_y0 s).2 * (matrix_step_filtration_foundations.scaled_y0 t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [matrix_step_filtration_foundations.scaled_y0]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [matrix_step_filtration_foundations.scaled_y0]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [matrix_step_filtration_foundations.scaled_y0, sub_eq_zero] using hab

private theorem pairwise_coprime_mod_p (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (E : w.matrix_family_structure k) (P : Nat.Primes) (hP : P ∈ w.multiplicative_submultiplicative)
    (nd : Fin k → OnePoint (algebraic_closure_zmod P)) (hnd : Function.Injective nd)
    (height_bound_bilinear : ∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) :
    Pairwise fun v v' => w.ι P hP (E.parameterized_level_map v 0 0 * E.parameterized_level_map v' 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map v' 0 0) ≠ 0 := by
  intro v v' hvw hc
  rw [map_sub, map_mul, map_mul] at hc
  have differentiability_of_matrix_determinant : w.ι P hP (E.parameterized_level_map v).det = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at differentiability_of_matrix_determinant
  have hx := height_bound_bilinear v
  have hy := height_bound_bilinear v'
  simp only [linear_form_apply_field_galois_approximation] at hx hy
  set a0 : algebraic_closure_zmod P := w.ι P hP (E.parameterized_level_map v 0 0)
  set a1 : algebraic_closure_zmod P := w.ι P hP (E.parameterized_level_map v 0 1)
  set index_three : algebraic_closure_zmod P := w.ι P hP (E.parameterized_level_map v' 0 0)
  set bound_iterated : algebraic_closure_zmod P := w.ι P hP (E.parameterized_level_map v' 0 1)
  set x := matrix_step_filtration_foundations.scaled_y0 (nd v)
  set y := matrix_step_filtration_foundations.scaled_y0 (nd v')
  have hb : index_three ≠ 0 ∨ bound_iterated ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have diagonal_neg_3 : w.ι P hP (E.parameterized_level_map v').det = 1 := by rw [E.one v']; simp
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at diagonal_neg_3
    have e0 : w.ι P hP (E.parameterized_level_map v' 0 0) = 0 := hcon.1
    have e1 : w.ι P hP (E.parameterized_level_map v' 0 1) = 0 := hcon.2
    rw [e0, e1] at diagonal_neg_3
    simp at diagonal_neg_3
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : index_three * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : bound_iterated * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := one_point_cross_product_nonzero (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have imaginary_part_inequality : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, imaginary_part_inequality] at differentiability_of_matrix_determinant
  simp at differentiability_of_matrix_determinant

open Classical in
theorem large_sieve_inequality_additive_combinatorics_sieve_2 (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {k : ℕ} (E : w.matrix_family_structure k) :
    (∀ (P : Nat.Primes) (hP : P ∈ w.multiplicative_submultiplicative) (nd : Fin k → OnePoint (algebraic_closure_zmod P)), Function.Injective nd →
      (∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.truncated_composition_in_kernel P (E.z v)) → ∀ (s : OnePoint (algebraic_closure_zmod P)) (p : L × L), p ≠ 0 →
        p_adic_norm_formula ((E.h w.W.mass).box_sum_over_finite_set p) ^ 2 ≤ p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.weight_exception_sum_bound (2 * (Fintype.card w.D : ℝ) * field_energy_function w E / ω.Λ) fun P => ∀ hP : P ∈ w.multiplicative_submultiplicative,
      ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
      (∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.truncated_composition_in_kernel P (E.z v)) → ∀ (s : OnePoint (algebraic_closure_zmod P)) (p : L × L), p ≠ 0 →
        p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ p_adic_norm_formula ((E.h w.W.mass).box_sum_over_finite_set p) ^ 2 + 1 := by
  obtain ⟨energy_minus_max_def, h_approx_sieve, hsum, h_main_bound_2⟩ := w.entropy_admissible.goodReduction E
  have key : ∀ (P : Nat.Primes) (hP : P ∈ w.multiplicative_submultiplicative) (nd : Fin k → OnePoint (algebraic_closure_zmod P)), Function.Injective nd →
      (∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.truncated_composition_in_kernel P (E.z v)) → ∀ (s : OnePoint (algebraic_closure_zmod P)) (p : L × L), p ≠ 0 →
        p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ^ 2 =
          p_adic_norm_formula ((E.h w.W.mass).box_sum_over_finite_set p) ^ 2 + 2 * energy_minus_max_def (w.prime_index_pair P hP) := by
    intro P hP nd hnd height_bound_bilinear z hz s p hp
    let pr := w.prime_index_pair P hP
    let E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k :=
      { g := fun v => (E.parameterized_level_map v).map (w.ι P hP)
        det := fun v => by rw [det_one_preserved_under_ring_map _ _ (E.one v)]; exact one_ne_zero
        reduced_matrix_construction := fun v v' hvv' => cross_product_nonzero_preserved _ (pairwise_coprime_mod_p w E P hP nd hnd height_bound_bilinear hvv')
        z := fun v => w.field_map pr (E.z v)
        R := E.R
        int := fun v => by rw [← w.rel_implies hP]; exact w.projection_preserves_integrality hP (E.int v) }
    have h_k_exists_3 : E.matrix_family_local_compat pr E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
    have h1 : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s = E'.prime_power_vanishing.box_sum_over_finite_set (matrix_step_filtration_foundations.scaled_y0 s) := by
      refine zeta_equals_divisor_eval_general (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := height_bound_bilinear v
        simp only [linear_form_apply_field_galois_approximation] at this
        simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, E', Matrix.map_apply]
        exact this
      · intro v
        show w.field_map pr (E.z v) = z (nd v)
        rw [hz v, w.rel_implies hP]
    rw [h1]
    exact (h_main_bound_2 pr E' h_k_exists_3).1 p (matrix_step_filtration_foundations.scaled_y0 s) hp (one_point_coord_nonzero s)
  refine ⟨fun P hP nd hnd height_bound_bilinear z hz s p hp => ?_, ?_⟩
  · rw [key P hP nd hnd height_bound_bilinear z hz s p hp]
    linarith [h_approx_sieve (w.prime_index_pair P hP)]
  · let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.multiplicative_submultiplicative then energy_minus_max_def (w.prime_index_pair P hP) else 0
    have hg0 : ∀ P, 0 ≤ g P := fun P => by
      simp only [g]
      split_ifs
      · exact h_approx_sieve _
      · exact le_rfl
    set indicator_vec : ℝ := (Fintype.card w.D : ℝ) with iterated_deriv_eq
    have linear_dep_witness : ∑ P ∈ ω.S, g P * Real.log P ≤ indicator_vec * field_energy_function w E := by
      let pa : ω.S → transcendental_witness L := fun P => w.prime_index_pair P.1 (hω (Finset.mem_coe.2 P.2))
      have hpa : Function.Injective pa := by
        intro a b hab
        have : (pa a).1.P = (pa b).1.P := by rw [hab]
        exact Subtype.ext this
      have v_le_bound_expr : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = indicator_vec * (energy_minus_max_def (pa P) * w.normalized_log_norm_field_ext_galois_submodule (pa P)) := by
        intro P _
        have hP : P.1 ∈ w.multiplicative_submultiplicative := hω (Finset.mem_coe.2 P.2)
        have h_const_coeff_one : indicator_vec ≠ 0 := by
          haveI := w.ω.index_nonempty
          rw [iterated_deriv_eq]; exact_mod_cast Fintype.card_ne_zero
        have e : ∀ a l : ℝ, a * l = indicator_vec * (a * (l / indicator_vec)) := fun a l => by field_simp
        simp only [g, dif_pos hP]
        exact e _ _
      calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
            (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
        _ = ∑ P ∈ ω.S.attach, indicator_vec * (energy_minus_max_def (pa P) * w.normalized_log_norm_field_ext_galois_submodule (pa P)) := Finset.sum_congr rfl v_le_bound_expr
        _ = indicator_vec * ∑ r ∈ ω.S.attach.image pa, energy_minus_max_def r * w.normalized_log_norm_field_ext_galois_submodule r := by
            rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
        _ ≤ indicator_vec * field_energy_function w E := by
            have h_const_coeff_one : 0 ≤ indicator_vec := by rw [iterated_deriv_eq]; positivity
            gcongr
            exact hsum _
    refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.from_weighted_log_bound ω g hg0 (K := 1 / 2) (by norm_num) linear_dep_witness)
      (le_of_eq (by ring)) ?_
    intro P _ integer_primitive hP nd hnd height_bound_bilinear z hz s p hp
    have hlt : energy_minus_max_def (w.prime_index_pair P hP) < 1 / 2 := by
      have := integer_primitive
      simp only [g, dif_pos hP] at this
      exact this
    rw [key P hP nd hnd height_bound_bilinear z hz s p hp]
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
