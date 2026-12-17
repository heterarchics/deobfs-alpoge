import Proofs.diophantine_complexity_bounds_2
import Proofs.witt_vector_valuation_rename
import Proofs.witt_filtration_frobenius

namespace bounded_height_framework_2.adelic_transcendence_setup
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem poly_total_degree_bound (r : ℕ) (v : Fin 3) : (constraint_vector r v).totalDegree ≤ r ^ 2 + 1 := by
  have group_convolution_form : (eval_2 r v).totalDegree ≤ 1 := by
    fin_cases v <;> simp only [eval_2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have H_product_rule : (∏ e : Fin r, (X (.inr (.inr (v, e))) : MvPolynomial (variable_type_a r) ℤ) ^ ((e : ℕ) + 1)).totalDegree
      ≤ r ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e : Fin r, ((X (.inr (.inr (v, e))) : MvPolynomial (variable_type_a r) ℤ) ^ ((e : ℕ) + 1)).totalDegree
        ≤ ∑ _e : Fin r, r := Finset.sum_le_sum fun e _ => by
          rw [totalDegree_X_pow]
          exact e.2
      _ = r ^ 2 := by simp [sq]
  refine (totalDegree_sub _ _).trans (max_le (group_convolution_form.trans (by omega)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  omega

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

private theorem ghost_component_verschiebung_property {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (teichm_ller_lift p (fun _ : ι => m + 1) K i) :=
  (graded_ideal_coefficient_property (p := p) (K := K) (dep := fun _ : ι => m + 1) (n := m + 1) Finset.univ i m).computable_rep_preserved_under_eq (by simp)

private theorem holds_for_v_e_l (v : Fin 3) (e : ℕ) (l : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (const_fin_fun 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (sig_pair_from_fin3 p K m v e l) := by
  set z := teichm_ller_lift p (const_fin_fun 3 (m + 1)) K
  have hm := witt_filtration_valuation_bound.filtration_F_is_monotone (p := p) (dep := const_fin_fun 3 (m + 1)) (K := K) (n := m + 1) (T := Finset.univ)
  have hA : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (const_fin_fun 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (z 1 ^ e * z 2) :=
    (((ghost_component_verschiebung_property p K m 1).pow e).mul (ghost_component_verschiebung_property p K m 2)).computable_rep_preserved_under_eq (by push_cast; ring)
  have hB : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (const_fin_fun 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (z 0) :=
    (ghost_component_verschiebung_property p K m 0).mono hm (by omega)
  have hC : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (const_fin_fun 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]
    exact hA.add hB.int_neg_primrec
  have hxo : sig_pair_from_fin3 p K m v e l = ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v] l := rfl
  rw [hxo]
  fin_cases l <;> fin_cases v
  · exact hA
  · exact hB
  · exact hC
  · exact hB
  · exact hA
  · exact hB

private theorem holds_for_r_v (r : ℕ) (v : Fin 3) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : variable_type_a r => m + 1) K (m + 1) Finset.univ) ((r ^ 2 + 1 : ℕ) : ℤ) m
      (evaluation_homomorphism_diophantine_complexity_bounds p K r m v) :=
  (paulson_type_abbreviation.filtration_aeval_bound (witt_filtration_valuation_bound.filtration_F_is_monotone) zero_le_one (ghost_component_verschiebung_property p K m) (poly_total_degree_bound r v)).computable_rep_preserved_under_eq
    (by push_cast; ring)

end Prime

theorem evaluation_valuation_bounds_holds : evaluation_valuation_bounds := by
  intro p _ K _ r m
  refine ⟨fun v e γ P _ hP => ?_, fun γ Q _ hQ => ?_⟩
  · have h := witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) (fun l => holds_for_v_e_l p K m v e l) hP
    simpa using h
  · have h := witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) (fun l => holds_for_r_v p K m r l) hQ
    simpa using h

end bounded_height_framework_2.adelic_transcendence_setup
