import Proofs.valuation_reduction_props_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

open MvPolynomial in
theorem derivation_chain_rule_polynomial_main_conjecture_and_valuation_frame {k : Type} [Field k] {s : ℕ} (d : Derivation ℤ k k) (b : Fin s → k) (p : MvPolynomial (Fin s) ℤ) :
    d (aeval b p) = ∑ i, aeval b (pderiv i p) * d (b i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [pderiv_C, map_zero, zero_mul, Finset.sum_const_zero, aeval_C, d.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc, add_left_inj]
    rw [Finset.sum_eq_single n (fun i _ h => by simp [pderiv_X_of_ne h.symm]) (by simp)]
    simp

open MvPolynomial in
theorem main_structure_implies_jacobian_condition : prop_a2_main_conjecture_and_valuation_frame := by
  intro first_coord_increases k _ s r n' p b u
  refine ⟨fun ⟨h1, h2, h3, h4⟩ d => ?_, fun I k' _ U φ h => ?_⟩
  · let J : Matrix (Fin n') (Fin s) k := .of fun j i => aeval b (pderiv i (p j))
    have e : Submodule.span k (Set.range u) = LinearMap.ker J.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨a, rfl⟩
        exact funext fun j => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans ((h4 j).2 a)
      · have h5 := J.mulVecLin.finrank_range_add_finrank_ker
        have reduction_coordinate_height_dichotomy : finrank k (LinearMap.range J.mulVecLin) = Fintype.card (Fin n') :=
          LinearIndependent.rank_matrix (M := J) h3
        rw [finrank_span_eq_card h2]
        simp only [Fintype.card_fin, finrank_fintype_fun_eq_card] at h5 reduction_coordinate_height_dichotomy ⊢
        omega
    have h7 : (fun i => d (b i)) ∈ LinearMap.ker J.mulVecLin :=
      funext fun j => (derivation_chain_rule_polynomial_main_conjecture_and_valuation_frame d b (p j)).symm.trans (by rw [(h4 j).1, map_zero]; rfl)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (e ▸ h7)
    exact ⟨c, fun i => by simpa using (congrFun hc i).symm⟩
  · have li {n : ℕ} (M : Matrix (Fin n) (Fin s) k) :
        ∀ᶠ i in U, LinearIndependent k' (M.map (φ i)) ↔ LinearIndependent k M := by
      filter_upwards [eventually_all.mpr fun σ : Fin n → Fin s => h.det (M.submatrix id σ),
        eventually_all.mpr fun σ : Fin n → Fin s => h.map_eq_zero_iff_2 (M.submatrix id σ).det] with i h1 h2
      rw [(first_coord_increases k' _ n _).1, (first_coord_increases k _ n _).1]
      exact exists_congr fun σ => not_congr (by rw [← h2, h1]; rfl)
    filter_upwards [li u, li fun j i => aeval b (pderiv i (p j)), eventually_all.mpr fun j => h.aeval b (p j),
      eventually_all.mpr fun j => eventually_all.mpr fun i => h.aeval b (pderiv i (p j)),
      eventually_all.mpr fun j => h.map_eq_zero_iff_2 (aeval b (p j)),
      eventually_all.mpr fun j => eventually_all.mpr fun a =>
        h.map_finset_sum_mul Finset.univ (u a) fun i => aeval b (pderiv i (p j)),
      eventually_all.mpr fun j => eventually_all.mpr fun a =>
        h.map_eq_zero_iff_2 (∑ i, u a i * aeval b (pderiv i (p j)))] with i h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7
    simp only [singular_system_condition, ← h3, ← h4, ← reduction_coordinate_height_dichotomy, h5, h7]
    exact and_congr Iff.rfl (and_congr h1 (and_congr h2 Iff.rfl))

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
