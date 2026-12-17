import Proofs.field_degree_discriminant_bound
import Proofs.computable_function_closure
import Proofs.abelian_variety_number_field
import Proofs.lattice_subgroup_factorization
import Proofs.bounded_height_existence

namespace matrix_quadratic_forms

open discriminant_bound_number_field NumberField Module Real galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion sigma_decomposition_and_lattice

def iterated_bound_fn (n : ℕ) : ℕ := degree_bound_explicit n + discriminant_log_bound_coefficient (degree_bound_explicit n)

theorem iterated_bound_fn_is_computable : Computable iterated_bound_fn := by
  have hc : Computable degree_bound_explicit := by
    unfold degree_bound_explicit
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (discriminant_log_bound_coefficient_is_computable.comp hc)

theorem height_bound_property_matrix_quadratic_forms_2.le {g M n B : ℕ} {C : ℕ → ℕ} (h : height_bound_property_matrix_quadratic_forms_2 g M C) (hB : ∀ k ≤ iterated_bound_fn n, C k ≤ B) {L : intermediate_field_Q_galois_stabilizer_arithmetic}
    [NumberField L] (y : theta_data_structure g M L) (deg : finrank ℚ L ≤ degree_bound_explicit n) {s : ℝ} {a : ℤ} (hs : 0 ≤ s)
    (abbrev_polynomial_in_X : log |(discr L : ℝ)| ≤ discriminant_log_bound_coefficient (degree_bound_explicit n) * (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (iterated_bound_fn n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ degree_bound_explicit n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, iterated_bound_fn, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (degree_bound_explicit n).cast_nonneg (add_nonneg hs (hD a))]) (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem morphism_preserves_height_properties_via_composition : log_integral_estimates := by
  refine ⟨_, iterated_bound_fn_is_computable, ?_⟩
  rintro _ M d B C hM z_sub_x_ne_zero h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨_, _, X, ρ, k⟩ := number_field_bracketing_existence (g := galois_stabilizer_spec.dim A) (pair_to_fin2 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_sl2_point, h_evaluation, sl2_eval_result⟩ := evaluation_of_sl2_at_point (n := Fin (8 * galois_stabilizer_spec.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := matrix_factorization_kernel_characterization k z.sg z₂ z₃ h_evaluation h_sl2_point sl2_eval_result (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, abbrev_polynomial_in_X⟩ := number_field_extension_with_discriminant_bound (n := galois_stabilizer_spec.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) z_sub_x_ne_zero good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) abbrev_polynomial_in_X⟩

theorem computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_3 : computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_2 := by
  refine ⟨_, iterated_bound_fn_is_computable, ?_⟩
  rintro _ M d m B C hM z_sub_x_ne_zero hm h hB K _ A S σ U t u Ω N hK rfl good x sym_implies hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := existence_of_abelian_variety_with_torsion (A := pair_to_fin2 A) (g := galois_stabilizer_spec.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN hm ker exp
  obtain ⟨L, _, y, e, deg, abbrev_polynomial_in_X⟩ := number_field_extension_with_discriminant_bound (n := galois_stabilizer_spec.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) z_sub_x_ne_zero good (b.constant_color_count hm q) (by omega) hm (by omega) fun _ => b.restrict_to_left_component hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) abbrev_polynomial_in_X⟩

end matrix_quadratic_forms
