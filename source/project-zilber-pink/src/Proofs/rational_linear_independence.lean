import Proofs.rational_root_height_bound
import Proofs.integer_matrix_reduction

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.K.bounded_integral_element_bounds
open Polynomial Module IntermediateField Matrix

theorem M_of (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) {R : ℕ} (tower_one_lower_bound : 4 ≤ R) : ∃ (M : ℕ) (c : ℂ → ℕ → ℤ), OpSubgroupStructure R 143 M ∧ (∀ z, vanishing_ideal_cone_geometry R z → ∀ m, |c z m| ≤ M) ∧
    ∀ (σ : Type) [Fintype σ] (l : σ → ℂ) (x : σ → ℚ), (∀ i, vanishing_ideal_cone_geometry R (l i)) →
      (l ⬝ᵥ (fun i => (x i : ℂ)) = 0 ↔ ∀ m, ∑ i, c (l i) m * x i = 0) := by
  obtain ⟨-, -, _, ζ, M, Δ, m, gamma_in_level3_implies, top, -, -, zero_pos_def, -, -, co⟩ := index_type_constructor bounded_complex_number_property_holds_root_norm_and_integrality tower_one_lower_bound (root_set_finite_in_char_zero R).toFinset fun z => (root_set_finite_in_char_zero R).mem_toFinset.1
  choose! q q_bracket_bound pm_identity c c1 c2 using fun z (h : vanishing_ideal_cone_geometry R z) => co z ((root_set_finite_in_char_zero R).mem_toFinset.2 h)
  refine ⟨M, c, m, c1, fun σ _ l x h => ?_⟩
  have e : aeval (ζ : ℂ) (∑ i, x i • q (l i)) = R.factorial * l ⬝ᵥ fun i => (x i : ℂ) := by
    rw [map_sum, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, pm_identity _ (h i), Rat.smul_def]; ring
  have f : ∀ m, ∑ i, c (l i) m * x i = Δ * (∑ i, x i • q (l i)).coeff m := fun m => by
    rw [finset_sum_coeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← c2 _ (h i), coeff_smul, smul_eq_mul]; ring
  have g := mem_degreeLT.1 (Submodule.sum_mem _ (t := Finset.univ) fun i _ => Submodule.smul_mem _ (x i) (mem_degreeLT.2 (q_bracket_bound _ (h i))))
  simp only [f]
  generalize ∑ i, x i • q (l i) = Q at e g
  refine ⟨fun z m => ?_, fun z => ?_⟩
  · rw [show Q = 0 from by_contra fun Q_nonneg_diagonal => g.not_ge ?_, coeff_zero, mul_zero]
    rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ ζ).1 top, ← degree_eq_natDegree (minpoly.ne_zero gamma_in_level3_implies.tower_top)]
    exact minpoly.degree_le_of_ne_zero ℚ ζ Q_nonneg_diagonal (Subtype.ext ((aeval_algHom_apply (IntermediateField.val _) ζ Q).symm.trans
      (e.trans (by rw [z, mul_zero]; rfl))))
  · rw [show Q = 0 from Polynomial.ext fun m => (mul_eq_zero.1 (z m)).resolve_left (Int.cast_ne_zero.2 zero_pos_def), map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 R.factorial_ne_zero)

theorem bounded_rational_solution_existence_bounded_integral_element_bounds (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) : bounded_rational_solution_existence_bounded_complex_field_properties := by
  intro σ _ R 𝓛 tower_one_lower_bound n h
  have tower_one_lower_bound : 65536 ≤ R := tower_one_lower_bound
  obtain ⟨M, c, m, c1, e⟩ := M_of bounded_complex_number_property_holds_root_norm_and_integrality (R := R) (by omega)
  have r : OpSubgroupStructure R 0 R := ⟨by omega, le_rfl⟩
  have t : OpSubgroupStructure R 0 2 := r.of_exists_and_bound (by omega)
  refine energy_vector {v | ∃ l ∈ 𝓛, ∃ k, v = fun i => c (l i) k} (M := M) ?_ (by omega) n
    ((r.mul (r.mul (((t.mul (r.mul m)).add (t.of_exists_and_bound one_le_two)).pow (t.pow r)))).fin (by omega)) _ fun x =>
    ⟨?_, fun k l a => (e σ l x fun i => h l a (i, ())).2 fun j => k _ ⟨l, a, j, rfl⟩⟩
  · rintro _ ⟨l, a, k, rfl⟩ i
    exact c1 _ (h l a (i, ())) k
  · rintro k _ ⟨l, a, j, rfl⟩
    exact (e σ l x fun i => h l a (i, ())).1 (k l a) j

end fast_growing_bounds_algebraic.K.bounded_integral_element_bounds
