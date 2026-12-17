import Proofs.vanishing_bound_witnesses
import Proofs.integer_point_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B
open almost_complex_lattice_automorphic gl_scaling_invariance bounded_approximation_properties_2 Matrix MvPolynomial
variable {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ}
theorem exists_uniform_bound_on_matrix_entries (B : growth_param_conditions R) (h : gl_scaling_invariance.spectral_gap_data D R) : ∃ s ≤ A 3 R, ∀ p : Fin D.n × Fin D.n, (transpose_relation D.L ℤ p.1 p.2).natAbs ≤ s := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact ⟨_, filter_mul_step B (base_three_property_automorphism_valuation_transfer h.1) (filter_mul_step B (base_three_property_automorphism_valuation_transfer h.1) (filter_mul_step B (base_three_property_automorphism_valuation_transfer le_rfl) (base_three_property_automorphism_valuation_transfer le_rfl))), fun p => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le
    (s _ _ fun a => s _ (R * R) fun b => (abs_mul _ _).trans_le
      ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))⟩
theorem sum_of_entry_abs_bounded (B : growth_param_conditions R) (h : gl_scaling_invariance.spectral_gap_data D R) : ∑ i, ∑ j, (transpose_relation D.L ℤ i j).natAbs ≤ A 5 R := by
  obtain ⟨s, a, b⟩ := exists_uniform_bound_on_matrix_entries B h
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ s fun j _ => b (i, j)).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact filter_mul_step B (base_three_property_automorphism_valuation_transfer h.1) (filter_mul_step B (base_three_property_automorphism_valuation_transfer h.1) a)
def good_element_condition_matrix_entry_uniform_bounds (D : data_bundle_almost_complex_lattice_automorphic) (P : gl_int D.n) (c : ℝ) := extract_witness_from_existential_bounded_field_degree_framework fun h : almost_complex_lattice_automorphic.def_integral_approximation_bound ∧ 0 < c => transfer_structure_congruence.bounded_approximation_properties.existence_of_bounded_coefficients_bounded_approximation_properties_3 (D := D) h.1 P h.2
def pair_goodness_condition (D : data_bundle_almost_complex_lattice_automorphic) (P P' : gl_int D.n) (c : ℝ) := extract_witness_from_existential_bounded_field_degree_framework fun h : transfer_structure_congruence.existence_of_special_jets ∧ 0 < c => h.1 D P P' c h.2
theorem truncated_composition_in_kernel (h : polynomial_set_property D R) : ∃ (c : ℝ) (PP : Finset (gl_int D.n)), (∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∃ P ∈ PP, D.approximable_by_witness P c (multiplicative_action_instance γ y)) ∧
    PP.card ≤ R ∧ (∀ P ∈ PP, good_element_condition_matrix_entry_uniform_bounds D P c R) ∧ ∃ C : ℝ, ⌈C⌉₊ ≤ R ∧ ∀ P ∈ PP, ∀ P' ∈ PP, pair_goodness_condition D P P' c C := by
  obtain ⟨c, PP, ⟨-, a⟩, b, h⟩ := h
  refine ⟨c, PP, a, b, fun P m U y N r o d => ?_, R, (Nat.ceil_natCast R).le, fun P m => (h P m).2⟩
  obtain ⟨v, b, h⟩ := (h P m).1 U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (R * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by norm_cast)
  refine ⟨transfer_structure_congruence.bounded_approximation_properties.computable_pred_nat_le_computable_function_closure_5 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem int_poly_eval_abs_bound {f : ℕ → ℕ} (a : lie_adjugation_intertwining.matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth f) : ∃ c ≤ f 2, ∀ T, f T ≤ (T + 2) ^ c :=
  (growth_bound_from_sequence_condition a).imp fun _ h => ⟨h.1, fun T => by exact_mod_cast h.2 T T T.cast_nonneg (by linarith)⟩
theorem height_sup_le_bounded_arithmetic_instances_3 {c : ℕ → ℕ} {n b : ℕ} (h : ∀ e ≤ n, c e ≤ b) : ∃ C ≤ b, ∀ e ≤ n, ∀ x, (x + 2) ^ c e ≤ (x + 2) ^ C :=
  ⟨b, le_rfl, fun e l x => Nat.pow_le_pow_right (by omega) (h e l)⟩
theorem le_dim (D : data_bundle_almost_complex_lattice_automorphic) : W.derivation_as_end D ≤ D.n := show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem entropy_bound_function (D : data_bundle_almost_complex_lattice_automorphic) : lie_adjugation_intertwining.total_degree_sum D ≤ (D.n + 1) * D.n := by
  refine (Finset.sum_le_card_nsmul _ _ D.n fun j m => ?_).trans_eq (by simp)
  have l := Finset.mem_range.1 m
  have h := (charpoly.univ_coeff_isHomogeneous ℚ (Fin D.n) j (D.n - j) (by rw [Fintype.card_fin]; omega)).eval₂ (n := 1) C
    (fun p => almost_complex_lattice_automorphic.ad D.L (MvPolynomial (Fin D.n) ℚ) (fun i => X i) p.1 p.2) (isHomogeneous_C _) fun p => by
      rw [almost_complex_lattice_automorphic.ad, Matrix.sum_apply]
      exact .sum _ _ _ fun i _ => (isHomogeneous_X ℚ i).mul (n := 0) (by
        rw [Matrix.map_apply, ← map_intCast (C : ℚ →+* MvPolynomial (Fin D.n) ℚ)]; exact isHomogeneous_C _ _)
  rw [← coe_eval₂Hom, charpoly.univ_coeff_eval₂Hom] at h
  exact h.totalDegree_le.trans (by omega)
end fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B
