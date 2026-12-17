import Mathlib
import Proofs.cm_elliptic_torsion
import Proofs.sl2_matrix_divisibility
import Proofs.weierstrass_j_invariant_lattice
import Proofs.complex_embedding_extension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.iterated_derivation_exponential

noncomputable section

theorem j_invariant_c4_delta_formula (l : ℂ) :
    (elliptic_torsion_conjecture.augmented_label l).c₄ = 16 * (l ^ 2 - l + 1) ∧ (elliptic_torsion_conjecture.augmented_label l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  constructor
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, elliptic_torsion_conjecture.augmented_label, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
    ring
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, elliptic_torsion_conjecture.augmented_label, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
    ring

open Polynomial in
theorem j_invariant_field_extension_local : abc_analytic_foundation.G.j_invariant_field_extension := by
  intro F hF x hx
  set j_invariant_formula_sigma_embedding_derivations : F := ⟨x, hx⟩ with hxF
  set P : F[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C j_invariant_formula_sigma_embedding_derivations * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hP
  set Q : ℂ[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C x * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hQ
  have hPQ : P.map (algebraMap F ℂ) = Q := by
    simp [hP, hQ, hxF]
    left
    rfl
  have total_coeff_degree : Q.natDegree = 6 := by rw [hQ]; compute_degree!
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h; rw [h] at total_coeff_degree; simp at total_coeff_degree
  have hq_exists : Q.degree ≠ 0 := by
    rw [degree_eq_natDegree h_log_height_nonneg_2, total_coeff_degree]; decide
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root Q hq_exists
  have hl' : 256 * (l ^ 2 - l + 1) ^ 3 - x * (l ^ 4 - 2 * l ^ 3 + l ^ 2) = 0 := by
    simpa [hQ, IsRoot] using hl
  have h_last_bound_2 : l ≠ 0 := by
    rintro rfl; norm_num at hl'
  have l_ne_one : l ≠ 1 := by
    rintro rfl; norm_num at hl'
  have hP0 : P ≠ 0 := by
    intro h; apply h_log_height_nonneg_2; rw [← hPQ, h, Polynomial.map_zero]
  have h_aeval_zero_4 : aeval l P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hPQ]; exact hl
  have hint : IsIntegral F l := (IsAlgebraic.isIntegral ⟨P, hP0, h_aeval_zero_4⟩)
  have hPdeg : P.natDegree ≤ 6 := by rw [hP]; compute_degree
  have hfr : Module.finrank F (IntermediateField.adjoin F {l}) ≤ 6 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F l hP0 h_aeval_zero_4)).trans hPdeg
  have h_finrank_nonneg : 0 < Module.finrank F (IntermediateField.adjoin F {l}) := by
    have : FiniteDimensional F (IntermediateField.adjoin F {l}) :=
      IntermediateField.adjoin.finiteDimensional hint
    exact Module.finrank_pos
  have hF0 : 0 < Module.finrank ℚ F := Module.finrank_pos
  have h_fiber_product : Module.finrank ℚ ((IntermediateField.adjoin F {l}).restrictScalars ℚ) =
      Module.finrank ℚ F * Module.finrank F (IntermediateField.adjoin F {l}) := by
    rw [Module.finrank_mul_finrank ℚ F (IntermediateField.adjoin F {l})]
    rfl
  refine ⟨l, h_last_bound_2, l_ne_one, ?_, (IntermediateField.adjoin F {l}).restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, hD⟩ := j_invariant_c4_delta_formula l
    rw [h4, hD]
    have kernel_nonzero : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
      have : l - 1 ≠ 0 := sub_ne_zero.2 l_ne_one
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h_last_bound_2)) (pow_ne_zero _ this)
    rw [div_eq_iff kernel_nonzero]
    linear_combination 16 * hl'
  · intro y hy
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {l}) (⟨y, hy⟩ : F)
  · rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self F l
  · exact Module.finite_of_finrank_pos (by rw [h_fiber_product]; positivity)
  · rw [h_fiber_product, mul_comm]
    exact Nat.mul_le_mul_right _ hfr


theorem map_lattice_compat {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (elliptic_torsion_conjecture.augmented_label l).map φ = elliptic_torsion_conjecture.augmented_label (φ l) := by
  simp only [elliptic_torsion_conjecture.augmented_label, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem j_invariant_ratio_ring_hom_commutes {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (elliptic_torsion_conjecture.augmented_label (φ l)).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label (φ l)).Δ = φ ((elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ) := by
  rw [← map_lattice_compat, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem j_invariant_ratio_algebraic_closure {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (l' : AlgebraicClosure K) (h_witness_10 : elliptic_torsion_conjecture.weierstrass_period_bounds.isomorphic_over_algebraic_closure W l') :
    (elliptic_torsion_conjecture.augmented_label l').c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l').Δ =
      algebraMap K (AlgebraicClosure K) (W.c₄ ^ 3 / W.Δ) := by
  obtain ⟨iteration_data, h_proportionality⟩ := h_witness_10
  have hu : (↑iteration_data.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  rw [← h_proportionality, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀,
    map_pow]
  rcases eq_or_ne (algebraMap K (AlgebraicClosure K) W.Δ) 0 with h | h
  · rw [h]; simp
  · field_simp

theorem bounded_separating_implies_non_cm_lattice (h_refinement_split : abc_analytic_foundation.G.refinement_with_imaginary_split) : abc_analytic_foundation.G.non_cm_implies_lattice_integer := by
  intro F hF l h_not_j_invariant_2 l' h_witness_10 ι L shifted_poly_eq β hβ
  by_contra kernel_nonzero
  have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
    rintro ⟨n, rfl⟩; exact kernel_nonzero ⟨n, rfl⟩
  have homogeneous_component_mul_of_homogeneous : abc_analytic_foundation.is_algebraic_conjugate (abc_analytic_foundation.P.j_invariant_from_period_pair L) := (abc_analytic_foundation.J.period_pair_scaling_characterization _).2 ⟨L, rfl, β, hβ', hβ⟩
  have hj : abc_analytic_foundation.P.j_invariant_from_period_pair L = (ι.comp (algebraMap F (AlgebraicClosure F)))
      ((elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ) := by
    rw [abc_analytic_foundation.J.j_invariant_lattice_correspondence_alt.2.1 L (ι l') shifted_poly_eq, j_invariant_ratio_ring_hom_commutes, j_invariant_ratio_algebraic_closure _ l' h_witness_10]
    rfl
  have hx : ((elliptic_torsion_conjecture.augmented_label (l : ℂ)).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label (l : ℂ)).Δ) =
      algebraMap F ℂ ((elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ) := j_invariant_ratio_ring_hom_commutes (algebraMap F ℂ) l
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  obtain ⟨σ, hσ⟩ := abc_analytic_foundation.C.embedding_extension_property_unconditional ℚ F ((ι.comp (algebraMap F (AlgebraicClosure F))).toRatAlgHom)
    (IsScalarTower.toAlgHom ℚ F ℂ)
  have h_val_ge_one : σ (abc_analytic_foundation.P.j_invariant_from_period_pair L) = (elliptic_torsion_conjecture.augmented_label (l : ℂ)).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label (l : ℂ)).Δ := by
    rw [hj, hx]
    exact congrArg (fun φ : F →ₐ[ℚ] ℂ => φ ((elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ)) hσ
  obtain ⟨N, hN2, hN⟩ := (abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates _).1 homogeneous_component_mul_of_homogeneous
  have h2 := h_refinement_split σ.toRingHom N _ _ hN
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2
  rw [h_val_ge_one] at h2
  exact h_not_j_invariant_2 ((abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates _).2 ⟨N, hN2, h2⟩)

end

end abc_analytic_foundation.G.iterated_derivation_exponential

namespace abc_analytic_foundation.G

theorem j_invariant_field_extension_global : j_invariant_field_extension := iterated_derivation_exponential.j_invariant_field_extension_local

theorem implies_global (h : refinement_with_imaginary_split) : non_cm_implies_lattice_integer := iterated_derivation_exponential.bounded_separating_implies_non_cm_lattice h

end abc_analytic_foundation.G
