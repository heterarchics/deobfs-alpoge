import Proofs.lie_ideal_theta_series
import Proofs.integer_matrix_mod_equivalence

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.symplectic_congruence_valuation
open Matrix Complex matrix_quadratic_form_bounds.poly_q
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open matrix_quadratic_form_bounds.matrix_bound_from_data (scaled_convexity_bound field_torsion_bound derivation_commutator_bounds lie_subalgebra_closed_under_commutators minkowski_lattice_approximation)

theorem int_to_rat_matrix_additive (A B : real_matrix g ℤ) : int_to_rat_matrix (A + B) = int_to_rat_matrix A + int_to_rat_matrix B := by ext i j; simp [int_to_rat_matrix]
theorem map_sub_is_linear (A B : real_matrix g ℤ) : int_to_rat_matrix (A - B) = int_to_rat_matrix A - int_to_rat_matrix B := by ext i j; simp [int_to_rat_matrix]
theorem map_smul_is_linear (n : ℤ) (A : real_matrix g ℤ) : int_to_rat_matrix (n • A) = (n : ℚ) • int_to_rat_matrix A := by
  ext i j; simp only [int_to_rat_matrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem toR_preserves_matrix_mul (A B : real_matrix g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_preserves_matrix_sub (A B : real_matrix g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem toR_maps_lie_into_integral_form {𝔩 : Lie g} {A : real_matrix g ℚ} (h : A ∈ 𝔩) : toR A ∈ real_span_lie 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem toR_trace (A : real_matrix g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, Matrix.trace]
theorem trace_eq_int_trace_symplectic_congruence_valuation_2 (A : real_matrix g ℤ) : (int_to_rat_matrix A).trace = (A.trace : ℤ) := by simp [int_to_rat_matrix, Matrix.trace]
theorem trace_eq_int_trace_symplectic_congruence_valuation_3 (N : ℕ) (A : real_matrix g ℤ) : (decode_index N A).trace = (A.trace : ℤ) := by simp [decode_index, Matrix.trace]
theorem mem_iff_anticommutator {τ : valuation_ring_structure g} {Y : real_matrix g ℝ} : Y ∈ P_monotone_decreasing τ ↔ cast_to_complex τ * Y + Y * cast_to_complex τ = 0 := Iff.rfl

theorem centralizer_commutes_with (l1 : inverse_sq_list) (counting_function_upper_bound_choice_cardinality_bounds : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (cp_log_q_times_H1_pi_le_q_times : analytic_coordinate_subalgebra) (lie_algebra_decomp : axiom_dimension_formula) {𝔥 𝔩 : Lie g} {τ : valuation_ring_structure g}
    (a : lie_subalgebra_closed_under_commutators 𝔥 τ) (hl : minkowski_lattice_approximation 𝔩 τ) {C : real_matrix g ℚ} (hC : C ∈ 𝔥) (o : ∀ Y ∈ 𝔩, (C * Y).trace = 0) :
    cast_to_complex τ * toR C = toR C * cast_to_complex τ := by
  have s_unit_equation_bound := ((l1 g).1 τ a.1.1).1
  have am := ((cp_log_q_times_H1_pi_le_q_times g).2.2.2.2 τ a.1.1).1
  have box_power : ∀ Z ∈ real_span_lie 𝔥, Z * toR C - toR C * Z ∈ real_span_lie (minimal_sub_object τ) := fun Z morphism_evaluation_at_points => by
    induction morphism_evaluation_at_points using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have := toR_maps_lie_into_integral_form (a.2 A hA C hC)
      rwa [toR_preserves_matrix_sub, toR_preserves_matrix_mul, toR_preserves_matrix_mul] at this
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul c x _ hx => convert Submodule.smul_mem _ c hx using 1; rw [smul_sub, smul_mul_assoc, mul_smul_comm]
  have box_scalar_multiple : cast_to_complex τ * toR C - toR C * cast_to_complex τ ∈ real_span_lie 𝔩 := by
    refine (((galois_gl_finite_fiber_3 g _ τ ((lie_algebra_decomp g τ).2.1 _ am).1).2.2.2.1 𝔩 hl.1.1).1.1 hl.2.2.ge) ⟨box_power _ a.1.2.2, mem_iff_anticommutator.2 ?_⟩
    rw [mul_sub, sub_mul, ← mul_assoc, mul_assoc (toR C), s_unit_equation_bound]; noncomm_ring
  have o' : ∀ Z ∈ real_span_lie 𝔩, (toR C * Z).trace = 0 := fun Z morphism_evaluation_at_points => by
    induction morphism_evaluation_at_points using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact (congrArg Matrix.trace (toR_preserves_matrix_mul C A)).symm.trans (by rw [toR_trace, o A hA, Rat.cast_zero])
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  refine sub_eq_zero.1 ((counting_function_upper_bound_choice_cardinality_bounds g 𝔩 τ hl.1.1).2.1 _ box_scalar_multiple fun Z morphism_evaluation_at_points => ?_)
  induction morphism_evaluation_at_points using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := o' _ (hl.1.1.2.2 A hA)
    rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm (toR C * toR A), ← mul_assoc] at this
    rw [sub_mul, trace_sub, ← neg_sub, neg_eq_zero]
    exact this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

theorem cancel_common_factor {D N : ℕ} (h : 0 < D) {A B : real_matrix g ℤ} (c : approx_mod_integer (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    approx_mod_integer N A B := fun i j => by
  have := c i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (by positivity) this

theorem sequence_yields_lie_bracket (l1 : inverse_sq_list) (cp_log_q_times_H1_pi_le_q_times : analytic_coordinate_subalgebra) (counting_function_upper_bound_choice_cardinality_bounds : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (lie_algebra_decomp : axiom_dimension_formula) (c0 : valuation_etale_compatibility) (g2 : scaled_convexity_bound) (eta2_over_eta3_cubed : field_torsion_bound)
    (main_hypotheses_implication_lie_lattice_entry_bounds : derivation_commutator_bounds) {σ : ℂ ≃+* ℂ} {τ : valuation_ring_structure g} {u : ℕ → real_matrix g ℤ} (mk : is_Galois_equivariant_pair σ τ τ u)
    (h4 : approx_mod_integer 4 (u 4) 1 ∨ approx_mod_integer 4 (u 4) (-1)) {𝔥 : Lie g} (a : lie_subalgebra_closed_under_commutators 𝔥 τ) : permutation_agreement_data u 𝔥 𝔥 := by
  intro N theta_nonvanishing_bound A hA
  obtain ⟨𝔩, hl⟩ := (main_hypotheses_implication_lie_lattice_entry_bounds g τ mk.src).2.2.1
  have le : 𝔩 ≤ 𝔥 := hl.2.1.trans (((cp_log_q_times_H1_pi_le_q_times g).2.2.2.2 τ mk.src).2 𝔥 a.1.2.2)
  obtain ⟨D, norm_quotient_bound, hD⟩ := (counting_function_upper_bound_choice_cardinality_bounds g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨B, hB, o⟩ := hD A
  have p : 0 < D * N := by positivity
  have inverse_twelve_k_sq : int_to_rat_matrix ((D : ℤ) • A - B) = (D : ℚ) • int_to_rat_matrix A - int_to_rat_matrix B := by rw [map_sub_is_linear, map_smul_is_linear, Int.cast_natCast]
  have floor_scaled_decay : int_to_rat_matrix ((D : ℤ) • A - B) ∈ 𝔥 := inverse_twelve_k_sq ▸ sub_mem (𝔥.smul_mem _ hA) (le hB)
  have constant_map_preserves_degree_bound : approx_mod_integer (D * N) _ _ := g2 g σ τ u mk h4 _ p ((D : ℤ) • A - B) (by
    have := centralizer_commutes_with l1 counting_function_upper_bound_choice_cardinality_bounds galois_gl_finite_fiber_3 cp_log_q_times_H1_pi_le_q_times lie_algebra_decomp a hl floor_scaled_decay (inverse_twelve_k_sq ▸ o)
    rw [neg_mul, mul_neg]; exact congrArg Neg.neg this)
  obtain ⟨B', hB', tower_height_base⟩ := (eta2_over_eta3_cubed g σ τ u _ mk p).2 𝔩 hl B hB
  replace tower_height_base : approx_mod_integer (D * N) _ _ := tower_height_base
  have c1 : approx_mod_integer (D * N) ((D : ℤ) • (u (D * N) * A)) ((B' + ((D : ℤ) • A - B)) * u (D * N)) := by
    rw [equiv_mod_iff_map_eq] at tower_height_base constant_map_preserves_degree_bound ⊢
    rw [add_mul, map_add, ← tower_height_base, ← constant_map_preserves_degree_bound, ← map_add, ← mul_add, add_sub_cancel, mul_smul_comm]
  obtain ⟨u', -, hu⟩ := (c0 g σ τ τ u mk).1
  have c2 : ∀ i j, (D : ℤ) ∣ (B' + ((D : ℤ) • A - B)) i j := fun i j => by
    have e := equiv_conj_mul (mod_equiv_refl _ (B' + ((D : ℤ) • A - B))) (hu _ p).2.1
    rw [← mul_assoc] at e
    have := rel_dvd_of_dvd (Dvd.intro N rfl) (mod_equiv_trans (equiv_conj_mul c1 (mod_equiv_refl _ (u' (D * N)))) e) i j
    rw [mul_one, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact (dvd_sub_right (Dvd.intro _ rfl)).1 this
  choose E hE using c2
  have exponential_bound_k_bounded_field_degree_framework : B' + ((D : ℤ) • A - B) = (D : ℤ) • Matrix.of E := by ext i j; exact hE i j
  refine ⟨Matrix.of E, ?_, ?_⟩
  · have m : int_to_rat_matrix (B' + ((D : ℤ) • A - B)) ∈ 𝔥 := int_to_rat_matrix_additive B' _ ▸ add_mem (le hB') floor_scaled_decay
    rw [exponential_bound_k_bounded_field_degree_framework, map_smul_is_linear] at m
    have := 𝔥.smul_mem ((D : ℤ) : ℚ)⁻¹ m
    rwa [inv_smul_smul₀ (by positivity)] at this
  · rw [exponential_bound_k_bounded_field_degree_framework, smul_mul_assoc] at c1
    have co := mk.zmod_cast_compatibility N (D * N) p (Dvd.intro_left D rfl)
    exact mod_equiv_trans (equiv_conj_mul co (mod_equiv_refl _ A))
      (mod_equiv_trans (cancel_common_factor norm_quotient_bound c1) (equiv_conj_mul (mod_equiv_refl _ _) (mod_equiv_symm co)))

theorem trace_scaling {𝔥 : Lie g} {D : ℕ} {v : indexed_function g ℤ} (p : projection_structure_step_filtration_projection 𝔥 D v) (A : real_matrix g ℤ) {Y : real_matrix g ℤ} (h : int_to_rat_matrix Y ∈ 𝔥) :
    (primrec_fst_of_tuple v A * Y).trace = D * (A * Y).trace := by
  have := (p.2 A).2 _ h
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, ← int_to_rat_mul, ← int_to_rat_mul, trace_eq_int_trace_symplectic_congruence_valuation_2, trace_eq_int_trace_symplectic_congruence_valuation_2, sub_eq_zero,
    smul_eq_mul] at this
  exact_mod_cast this.symm
theorem congruence_preserved_under {N : ℕ} (v : indexed_function g ℤ) {A B : real_matrix g ℤ} (h : approx_mod_integer N A B) : approx_mod_integer N (primrec_fst_of_tuple v A) (primrec_fst_of_tuple v B) := fun i j => by
  simp only [primrec_fst_of_tuple, Matrix.sub_apply, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun q _ => mul_sub (v _ q) _ _ ▸ (h q.1 q.2).mul_left _

theorem congruence_transfer_via_inverse_sequences {u u' : ℕ → real_matrix g ℤ} (zmod_cast_compatibility : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u N) (u N'))
    (inv : ∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1 ∧ approx_mod_integer N (u N * u' N) 1) {𝔥 witness_lie : Lie g} (k : permutation_agreement_data u 𝔥 witness_lie)
    (k' : permutation_agreement_data u' witness_lie 𝔥) {D : ℕ} {v v' : indexed_function g ℤ} (p : projection_structure_step_filtration_projection 𝔥 D v) (p' : projection_structure_step_filtration_projection witness_lie D v') {N : ℕ} (theta_nonvanishing_bound : 0 < N)
    {A B : real_matrix g ℤ} (h : approx_mod_integer N (u N * A) (B * u N)) : approx_mod_integer N (u N * primrec_fst_of_tuple v A) (primrec_fst_of_tuple v' B * u N) := by
  have q : 0 < D * N := Nat.mul_pos p.1 theta_nonvanishing_bound
  have d : N ∣ D * N := Dvd.intro_left D rfl
  have co := zmod_cast_compatibility N _ q d
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := inv _ q
  obtain ⟨E, hE, pi_form_sum⟩ := k _ q (primrec_fst_of_tuple v A) (p.2 A).1
  have pair_two_eq_add := k' _ q
  generalize u (D * N) = U at *
  generalize u' (D * N) = U' at *
  have tower_height_base : approx_mod_integer N (U * A * U') B := by
    have a := equiv_mod_iff_map_eq.1 h
    have b := equiv_mod_iff_map_eq.1 (rel_dvd_of_dvd d choice_alpha_exponential_bound)
    rw [equiv_mod_iff_map_eq] at co ⊢
    simp only [map_mul, map_one] at *
    rw [co] at a
    rw [a, mul_assoc, b, mul_one]
  have mZ : int_to_rat_matrix (E - primrec_fst_of_tuple v' (U * A * U')) ∈ witness_lie := map_sub_is_linear E _ ▸ sub_mem hE (p'.2 _).1
  have int_to_complex_embedding_multivariate_system_framework : approx_mod_integer N E (primrec_fst_of_tuple v' (U * A * U')) := fun i j => by
    obtain ⟨Y', hY', discriminant_coeff⟩ := pair_two_eq_add _ (p'.2 (single j i 1)).1
    have t1 := trace_scaling p' (single j i 1) mZ
    have t2 := trace_scaling p' (U * A * U') (p'.2 (single j i 1)).1
    have bound_on_bind_one_pow_height_bound_parameters := trace_scaling p A hY'
    generalize primrec_fst_of_tuple v' (single j i 1) = Y at *
    have symplectic_action_implies_matrix_en : ((D * N : ℕ) : ℤ) ∣ (Y * (E - primrec_fst_of_tuple v' (U * A * U'))).trace := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, trace_mul_comm, sub_mul, trace_sub, t2]
      have s : ∀ X : real_matrix g ℤ, (((U * X * U' * Y).trace : ℤ) : ZMod (D * N)) = ((X * Y').trace : ℤ) := fun X => by
        rw [← trace_eq_int_trace_symplectic_congruence_valuation_3, ← trace_eq_int_trace_symplectic_congruence_valuation_3, mul_assoc, mul_assoc, map_mul, trace_mul_comm, map_mul, equiv_mod_iff_map_eq.1 discriminant_coeff, mul_assoc,
          map_mul, mul_assoc, ← map_mul _ U', equiv_mod_iff_map_eq.1 choice_I2_lower_bound, map_one, mul_one, map_mul]
      have s2 : (((E * Y).trace : ℤ) : ZMod (D * N)) = ((U * primrec_fst_of_tuple v A * U' * Y).trace : ℤ) := by
        rw [← trace_eq_int_trace_symplectic_congruence_valuation_3, ← trace_eq_int_trace_symplectic_congruence_valuation_3, map_mul _ _ Y, map_mul _ _ Y, map_mul _ _ U', equiv_mod_iff_map_eq.1 pi_form_sum, map_mul, mul_assoc _ (decode_index _ U),
          ← map_mul _ U, equiv_mod_iff_map_eq.1 choice_alpha_exponential_bound, map_one, mul_one]
      rw [Int.cast_sub, Int.cast_mul, s2, s, s, bound_on_bind_one_pow_height_bound_parameters, Int.cast_mul, sub_self]
    rw [t1, trace_single_mul, one_smul, Nat.cast_mul] at symplectic_action_implies_matrix_en
    exact Int.dvd_of_mul_dvd_mul_left (by have := p.1; positivity) symplectic_action_implies_matrix_en
  exact mod_equiv_trans (equiv_conj_mul co (mod_equiv_refl _ _)) (mod_equiv_trans (rel_dvd_of_dvd d pi_form_sum)
    (equiv_conj_mul (mod_equiv_trans int_to_complex_embedding_multivariate_system_framework (congruence_preserved_under v' tower_height_base)) (mod_equiv_symm co)))

theorem congruence_transfer_main (l1 : inverse_sq_list) (cp_log_q_times_H1_pi_le_q_times : analytic_coordinate_subalgebra) (counting_function_upper_bound_choice_cardinality_bounds : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (lie_algebra_decomp : axiom_dimension_formula) (c0 : valuation_etale_compatibility) (g2 : scaled_convexity_bound) (eta2_over_eta3_cubed : field_torsion_bound)
    (main_hypotheses_implication_lie_lattice_entry_bounds : derivation_commutator_bounds) {σ : ℂ ≃+* ℂ} {τ : valuation_ring_structure g} {u : ℕ → real_matrix g ℤ} (mk : is_Galois_equivariant_pair σ τ τ u)
    (h4 : approx_mod_integer 4 (u 4) 1 ∨ approx_mod_integer 4 (u 4) (-1)) {𝔥 : Lie g} (a : lie_subalgebra_closed_under_commutators 𝔥 τ) {D : ℕ} {v : indexed_function g ℤ} (p : projection_structure_step_filtration_projection 𝔥 D v)
    {N : ℕ} (theta_nonvanishing_bound : 0 < N) {A B : real_matrix g ℤ} (h : approx_mod_integer N (u N * A) (B * u N)) :
    approx_mod_integer N (u N * primrec_fst_of_tuple v A) (primrec_fst_of_tuple v B * u N) := by
  obtain ⟨u', mk', hu⟩ := (c0 g σ τ τ u mk).1
  refine congruence_transfer_via_inverse_sequences mk.zmod_cast_compatibility (fun N h => ⟨(hu N h).1, (hu N h).2.1⟩)
    (sequence_yields_lie_bracket l1 cp_log_q_times_H1_pi_le_q_times counting_function_upper_bound_choice_cardinality_bounds galois_gl_finite_fiber_3 lie_algebra_decomp c0 g2 eta2_over_eta3_cubed main_hypotheses_implication_lie_lattice_entry_bounds mk h4 a)
    (sequence_yields_lie_bracket l1 cp_log_q_times_H1_pi_le_q_times counting_function_upper_bound_choice_cardinality_bounds galois_gl_finite_fiber_3 lie_algebra_decomp c0 g2 eta2_over_eta3_cubed main_hypotheses_implication_lie_lattice_entry_bounds mk' (h4.imp (fun h => ?_) fun h => ?_) a) p p theta_nonvanishing_bound h
  all_goals
    have e := equiv_mod_iff_map_eq.1 (hu 4 (by norm_num)).1
    rw [equiv_mod_iff_map_eq] at h ⊢
    rw [map_mul, h] at e
    simpa [neg_eq_iff_eq_neg] using e

end matrix_quadratic_form_bounds.symplectic_congruence_valuation
