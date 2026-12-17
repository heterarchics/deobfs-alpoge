import Proofs.congruence_subgroup_det
import Proofs.lie_algebra_quadratic
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open frobenius_lift_framework (is_clearable_by_scaling)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero structure_ambient_group_axioms bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar Le paired_relation_structure embedding_data_automorphic_transfer_framework definable_by_bounded_degree_polynomials refined_local_solution_data derivation_as_end)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition)
open W.algebraic_closure_elimination (algebraic_closure_main_theorem)
open lie_adjugation_intertwining (compatible_embedding_structure valuation_log_growth)
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

theorem product_of_vanishing_sequences {A : Type} {X : Set A} {w w₀ k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {c : A → κ' → ℂ} {d ρ : ℂ} (h : structure_ambient_group_axioms X B w a b)
    (h' : ∀ i, structure_ambient_group_axioms X B' w₀ (fun x => d * (ρ • b x) i ^ k) c) (kappa_injective : 0 < k) (w_is_grade_zero : 0 < w₀) :
    structure_ambient_group_axioms X (k * B + w * B') (w * w₀) (fun x => d ^ w * (ρ ^ w * a x) ^ k) c :=
  (algebraic_closure_main_theorem _ _ _ _ _ B' _ _ _ _ c w_is_grade_zero ((algebraic_closure_main_theorem _ _ κ _ _ 0 _ _ _ _ 0 kappa_injective (algebraic_closure_main_theorem _ _ κ _ _ 0 _ _ _ _ 0 kappa_injective
    ((algebraic_closure_main_theorem _ _ κ _ _ 0 _ _ _ _ 0 kappa_injective h).2.2.2.2 fun _ => ρ)).2.1).2.2.2.2 fun _ => d)).1 h'
theorem monotone_in_bound_schwarz_lemma_monotonicity_3 {z : κ → ℂ} (h : nonvanishing_up_to_scalar B z) (l : B ≤ B') : nonvanishing_up_to_scalar B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.matrix_determinant_and_nullspace.mono (a.2 i) l⟩)
theorem implies_nonvanishing_schwarz_lemma_monotonicity {r M w Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (h : embedding_data_automorphic_transfer_framework D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.uniform_bound_product_norm x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem transfer_monotone {r M w Δ Δ' : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (h : embedding_data_automorphic_transfer_framework D M w z Δ) (l : Δ ≤ Δ') : embedding_data_automorphic_transfer_framework D M w z Δ' :=
  ⟨⟨h.pos.1, h.pos.2.1, h.pos.2.2.1, h.pos.2.2.2.1, h.pos.2.2.2.2.trans l⟩, h.theta_specialization, h.sep, h.derivative_injectivity, h.int, fun M' k n f a b c =>
    (h.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), h.coannihilator_map_to_series, h.uniform_bound_product_norm, h.hypothesis_assembly_result⟩
theorem monotone_in_bound_schwarz_lemma_monotonicity_4 {z : vec_2 D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : refined_local_solution_data D z Ξ B s 𝔇) (l : B ≤ B') : refined_local_solution_data D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.matrix_determinant_and_nullspace.mono a.2.1 l,
    fun i => monotonicity_in_bound (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.matrix_determinant_and_nullspace.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem monotone_pair_relation_in_Y {α : compatible_embedding_structure D₀ D} {N N' X X' : ℕ} (h : theta_functoriality D₀ D α N X) (l : N ≤ N') (l' : X ≤ X') : theta_functoriality D₀ D α N' X' :=
  ⟨h.1.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 l'), h.2.2.2.2.2⟩
theorem denominator_divisibility_gives {α : sq_matrix D.n ℚ} {N : ℕ} (h : D.matroid_isomorphism D α) (p : 0 < N) (d : ∀ i j, (α i j).den ∣ N) :
    theta_functoriality D D α N ((transpose_relation D.L ℤ).det.natAbs + 3) := ⟨⟨N, p, le_rfl, d⟩, h.1, h.2.2.1, h.2.2.2, by push_cast; omega, fun v _ =>
  Submodule.subset_span ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by
    rw [one_mulVec, mulVec_mulVec, mul_nonsing_inv _ (det_unit_of h), one_mulVec]⟩⟩
theorem unit_matrix : theta_functoriality D D 1 ((transpose_relation D.L ℤ).det.natAbs + 3) ((transpose_relation D.L ℤ).det.natAbs + 3) :=
  denominator_divisibility_gives identity_satisfies_predicate (by omega) (rat_matrix_smul_denominator_divides (by omega) (nsmul_mem (one_mem _) _))
theorem nat_plus_one_le_pow_of_two_le {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem pow_le_pow_bound {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : (b + 1) * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  rw [pow_add, pow_mul]
  refine mul_le_mul (nat_plus_one_le_pow_of_two_le h b) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right (nat_plus_one_le_pow_of_two_le h a) (show 0 ≤ t by linarith), le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t by linarith)]

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
