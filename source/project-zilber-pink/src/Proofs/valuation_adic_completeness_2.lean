import Proofs.valuation_lifting_axioms
import Proofs.galois_fixed_field_lift
import Proofs.hensel_lifting_deformation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.A
open IntermediateField Matrix
variable {p : ℕ} [Fact p.Prime]

theorem algebraic_fixed_point (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ F : Subfield ℂ, ζ ∈ F → ∀ a ∈ K, a ∈ F := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun F h a ha => ?_⟩
  have le : ℚ⟮z⟯ ≤ (F.comap K.val.toRingHom).toIntermediateField fun q => by
      show ((algebraMap ℚ K q : K) : ℂ) ∈ F
      simp := adjoin_simple_le_iff.2 h
  exact le (hz ▸ mem_top : (⟨a, ha⟩ : K) ∈ ℚ⟮z⟯)
theorem valuation_preserving_ring_hom_agrees_on_j (u u' : p_adic_field_data p) (s : ℂ →+* ℂ) (h : ∀ a, u'.v.ν (s a) = u.v.ν a) (b : ℚ_[p]) : s (u.j b) = u'.j b := by
  rw [← sub_eq_zero, ← u'.v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (u'.v.ν.nonneg _)
  obtain ⟨q, hq⟩ := Padic.rat_dense p b (half_pos e)
  have : s (u.j b) - u'.j b = s (u.j (b - q)) - u'.j (b - q) := by simp
  have t := u'.v.ν.sub_le_add (s (u.j (b - q))) (u'.j (b - q))
  rw [h, (u.hj _).2, (u'.hj _).2] at t
  rw [this]; linarith
theorem lower_tail_sup {u : p_adic_field_data p} {w : matrix_degree_bounded.transcendental_witness p} (e : product_dimension_structure u w) {x : ℂ} : w.V.valuation x < 1 ↔ u.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (u.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e]
theorem exists_compl_x (final_classification : base_axioms) {u : p_adic_field_data p} {w : matrix_degree_bounded.transcendental_witness p} (e : product_dimension_structure u w) : IsAdicComplete (Ideal.span {(p : w.V)}) w.V := by
  obtain ⟨w', e', c⟩ := (final_classification.2.1 p u).2
  have : w'.V = w.V := ValuationSubring.ext _ _ fun x => (e' x).trans (e x).symm
  exact this ▸ c
theorem trace_as_unit_matrix {D : data_bundle_almost_complex_lattice_automorphic} (y : vec_2 D.n ℝ) : matrix_degree_bounded.transpose_2 (D := D) (D' := D) 1 y = y := by
  rw [matrix_degree_bounded.transpose_2, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem from_membership (D : data_bundle_almost_complex_lattice_automorphic) : matrix_degree_bounded.multiplier_structure D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y hy => by show matrix_degree_bounded.transpose_2 1 y ∈ _; rwa [trace_as_unit_matrix]⟩
  refine ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp

end almost_complex_lattice_automorphic.p_adic_galois_framework.A
