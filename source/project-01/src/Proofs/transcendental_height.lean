import Proofs.homogeneous_linear_forms
import Proofs.valuation_approximation_2
import Proofs.wronskian_valuation_bound_2
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
open scoped Classical
open E291425 (degree_2 surjective_valuation_structure)
abbrev Φ : Type := RatFunc dual_algebraic_closure_Q
instance : E291425.transcendental_extension_class_derivation_conductor_valuation dual_algebraic_closure_Q Φ := E291425.transcendental_generates_whole_ring RatFunc.transcendental_X RatFunc.adjoin_X
def tower_monotonicity_hilbert_irreducibility_nullstellensatz : Fin 2 → Φ := ![RatFunc.X, 1]
theorem pair_X_one_nonzero : tower_monotonicity_hilbert_irreducibility_nullstellensatz ≠ 0 := fun h => one_ne_zero (congrFun h 1)
theorem homogeneous_vanishes_implies_zero_germ_evaluation_and_homogeneous_polynomials {G : hermitian_complex_structure dual_algebraic_closure_Q 1} {d : ℕ} (h : G.IsHomogeneous d) (z : aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz G = 0) : G = 0 := by
  rw [← Polynomial.homogenize_eq_of_isHomogeneous h rfl, transcendental_iff.1 RatFunc.transcendental_X _
    ((comp_aeval_apply _ (Polynomial.aeval RatFunc.X) G).trans ((congrArg (aeval · G) (funext fun i => by
      fin_cases i <;> simp [tower_monotonicity_hilbert_irreducibility_nullstellensatz])).trans z)), Polynomial.homogenize_zero]
theorem height_of_evaluated_homogeneous {ι : Type} [Fintype ι] {G : ι → hermitian_complex_structure dual_algebraic_closure_Q 1} {m : ℕ} (h : ∀ i, (G i).IsHomogeneous m)
    (z : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : E291425.ht dual_algebraic_closure_Q (fun i => aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (G i)) = m * E291425.ht dual_algebraic_closure_Q tower_monotonicity_hilbert_irreducibility_nullstellensatz := by
  have : ∀ v : surjective_valuation_structure dual_algebraic_closure_Q Φ, v.neg_log_sup_val (fun i => aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (G i)) = m * v.neg_log_sup_val tower_monotonicity_hilbert_irreducibility_nullstellensatz := fun v => by
    obtain ⟨x, hx⟩ := v.kernel_nonempty pair_X_one_nonzero
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (z x h)
    exact surjective_valuation_structure.val_exact_at_index (i := i) (fun j => ((surjective_valuation_structure.valuation_pull_scaled (h j)).1 (v.valuation_ge_zero_of_zero_poly tower_monotonicity_hilbert_irreducibility_nullstellensatz _)).mono (add_zero _).ge)
      fun k => hi ((hx.valuation_pull_scaled (h i)).1 ((surjective_valuation_structure.valuation_pull_scaled (h i)).2 k))
  simp only [E291425.ht, this, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (m : ℤ)).map_finsum (E291425.support_neg_degree_finite tower_monotonicity_hilbert_irreducibility_nullstellensatz)).symm
theorem height_of_algebra_map_is_zero (c : dual_algebraic_closure_Q) : degree_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q Φ c) = 0 := by
  simpa [-RatFunc.algebraMap_eq_C] using (E291425.finsupp_sum_valuation_equals_degree (k := dual_algebraic_closure_Q) (algebraMap dual_algebraic_closure_Q Φ c)).symm
theorem height_of_one_is_zero_germ_evaluation_and_homogeneous_polynomials : degree_2 dual_algebraic_closure_Q (1 : Φ) = 0 := map_one (algebraMap dual_algebraic_closure_Q Φ) ▸ height_of_algebra_map_is_zero 1
theorem height_of_inverse_eq_height (u : Φ) : degree_2 dual_algebraic_closure_Q u⁻¹ = degree_2 dual_algebraic_closure_Q u := by
  have := E291425.finsupp_sum_valuation_equals_degree (k := dual_algebraic_closure_Q) u⁻¹
  simp only [surjective_valuation_structure.valuation_inv_eq_neg, E291425.finsum_neg_val_eq] at this
  exact_mod_cast this.symm
theorem height_of_pair_u_one (u : Φ) : E291425.ht dual_algebraic_closure_Q ![u, 1] = degree_2 dual_algebraic_closure_Q u :=
  le_antisymm (by simpa [height_of_one_is_zero_germ_evaluation_and_homogeneous_polynomials] using E291425.height_le_sum_valuations_derivation_conductor_valuation (k := dual_algebraic_closure_Q) ![u, 1] (j := 1) one_ne_zero)
    (by simpa using E291425.valuation_ratio_le_height (k := dual_algebraic_closure_Q) ![u, 1] 0 1)
theorem height_of_X_one_positive : 0 < E291425.ht dual_algebraic_closure_Q tower_monotonicity_hilbert_irreducibility_nullstellensatz := (Nat.cast_pos.2 (E291425.transcendence_degree_positive_derivation_conductor_valuation RatFunc.transcendental_X)).trans_eq (height_of_pair_u_one _).symm
theorem height_of_triple_le_sum (u w : Φ) : E291425.ht dual_algebraic_closure_Q ![1, u, w] ≤ degree_2 dual_algebraic_closure_Q u + degree_2 dual_algebraic_closure_Q w := by
  simpa [height_of_one_is_zero_germ_evaluation_and_homogeneous_polynomials, Fin.sum_univ_succ] using E291425.height_le_sum_valuations_derivation_conductor_valuation (k := dual_algebraic_closure_Q) ![1, u, w] (j := 0) one_ne_zero
theorem total_degree_add (u w : Φ) : degree_2 dual_algebraic_closure_Q (u + w) ≤ degree_2 dual_algebraic_closure_Q u + degree_2 dual_algebraic_closure_Q w := by
  exact_mod_cast (E291425.le_ht_derivation_conductor_valuation (k := dual_algebraic_closure_Q) (y := ![1, u, w]) (u := u + w) (j := 0) fun h => ⟨one_ne_zero, fun v _ => by
    simpa using (v.le_valuation_iff_int h).1 ((v.val_of_apply_le_val_of ![1, u, w] 1).add (v.val_of_apply_le_val_of ![1, u, w] 2))⟩).trans (height_of_triple_le_sum u w)
theorem invariant_under_nonsingular_right_mult (u w : Φ) : degree_2 dual_algebraic_closure_Q (u * w) ≤ degree_2 dual_algebraic_closure_Q u + degree_2 dual_algebraic_closure_Q w := by
  have := (E291425.valuation_ratio_le_height (k := dual_algebraic_closure_Q) ![1, u, w⁻¹] 1 2).trans (height_of_triple_le_sum u w⁻¹)
  rw [height_of_inverse_eq_height, show ![1, u, w⁻¹] 1 / ![1, u, w⁻¹] 2 = u * w from div_inv_eq_mul u w] at this
  exact_mod_cast this

end height_chain_conjectures.approximation_germ_main.U
