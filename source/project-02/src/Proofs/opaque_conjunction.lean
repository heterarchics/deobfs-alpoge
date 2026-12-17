import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2
import Proofs.graded_ring_finite_module

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem conjunction_c_holds : implication_to_result := by
  intro grothendieck_group K reindex_multiset_element cn smul_2 rr
  have cl := grothendieck_group.def_X
  have instance_schmidt_bass_valuation_theory_3 : differential_operator_structure := by
    intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM
    have g := K.eval_term L Ω F t ht X b S M hM.pre
    refine ⟨K.derivative_reduction L Ω F t ht X b S M hM.pre, fun β => (g β).1, fun β => (g β).2,
      fun n hn q hq => (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2,
      fun n E hE => ⟨smul_2 L Ω F t ht X b S M hM.pre n E hE, fun h y hy => ?_⟩⟩
    obtain ⟨q, hq, h⟩ := (reindex_multiset_element L Ω F t ht X b S M hM.pre (fun i => (X.D (M.z i) ^ n)⁻¹) (X.R n E) _
      (fun h => inv_ne_zero (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre S.pos.some).2.2) (congrFun h _))
      (cl.h_finite_dim_7 _ _ _) (h_fin_component.fin cl S n _) fun q hq frame_derivative_formula => by
        simp only [← div_eq_mul_inv] at frame_derivative_formula ⊢
        exact smul_2 L Ω F t ht X b S M hM.pre n E hE q hq frame_derivative_formula).2 h y hy
    simp only [← div_eq_mul_inv] at h
    exact ⟨q, hq, fun i => (h i).1, funext fun i => (h i).2⟩
  refine ⟨instance_schmidt_bass_valuation_theory_3, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn y hy
  have p0 : M.push 0 = 0 := funext M.push_zero
  have d0 : ∀ i, ((0 : ∀ i, divisor_data L (S.K i)) i).degree_2 = 0 := fun i => by simp [divisor_data.degree_2]
  have e1 := (rr L S n 0 {i | S.d i = 0} (by simp) (fun i hi => ⟨hi, (hB.1 i).2 hi, (d0 i).ge⟩)
    (fun β hβ h => ((hB.2 β hβ).1 h).ne') fun i hi => by
      rw [d0, add_zero]
      exact mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)).2
  simp only [d0, mul_zero, add_zero, ← Finset.mul_sum, K.degree L Ω F t ht X b S M hM.pre] at e1
  have g2 : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
  have e2 : (n • X.K + 0).degree_2 = n * (2 * genus_2 Ω F - 2) := by rw [add_zero, divisor_data.divisor_smul_coeff, cl.rank_formula_3]
  have eval_one_neg_three_sum_twelve := cl.finrank_degree Ω F (n • X.K + 0) (by nlinarith)
  obtain ⟨q, hq, h1, h2⟩ := ((instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).2 (by
    rw [p0, Frame.R]
    zify
    linarith) y (p0 ▸ hy)
  exact ⟨q, hq, (frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg (by omega) hq 1).2 h1, h2⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
