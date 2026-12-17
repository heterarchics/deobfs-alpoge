import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem hypothesis_chain_b_holds : implication_prop_f_g_to_h := by
  intro cl hA hm hF L Ω F _ _ _ _ _ _ t ht hg X b S M hM
  refine ⟨(hA.mean L Ω t ht).residue b, fun n v => ?_⟩
  have hz : ∀ v, X.D (M.z v) ^ n ≠ 0 := fun v => zpow_ne_zero _ (hm.vertex L Ω F t ht X b S M hM.pre v).2.2
  have fin : Module.Finite Ω (X.R n 0) := cl.h_finite_dim_7 Ω F _
  have hV := hM.tocompatible_valuation_axioms
  have smul_2 : ∀ (c : Ω) q, M.minimal_bound_implies_main X n v (c • q) = b.1 c * M.minimal_bound_implies_main X n v q := fun c q => by
    rw [reduction_problem_data.minimal_bound_implies_main, smul_div_assoc, hV.val_smul_valuation_order_reduction]
    rfl
  have lin : ∀ (r : ℕ) (e : Fin r → F) (c : Fin r → Ω) (c' : Fin r → L), (∀ l, M.minimal_bound_implies_main X n v (e l) ≤ 1) →
      (∀ l, b.1 (c l - algebraMap L Ω (c' l)) < 1) →
        M.scaled_reduction X n (∑ l, c l • e l) v = ∑ l, c' l • M.scaled_reduction X n (e l) v := by
    intro r e c c' he hc
    have hc1 : ∀ l, M.v v (algebraMap Ω F (c l)) ≤ 1 := fun l => by
      rw [hM.ext, ← sub_add_cancel (c l) (algebraMap L Ω (c' l))]
      exact (Valuation.map_add _ _ _).trans (max_le (hc l).le (b.b_algebraMap_le_one _))
    simp only [reduction_problem_data.scaled_reduction, Finset.sum_div, Algebra.smul_def, mul_div_assoc]
    rw [(hV.red_sum_integral _ _ fun l _ => ?_).1]
    · exact Finset.sum_congr rfl fun l _ => by
        rw [hM.cast_zmod_mul _ _ _ (hc1 l) (he l), hV.red_algebraMap_omega (b.b_algebraMap_le_one _) (hc l)]
    · rw [map_mul]
      exact mul_le_one' (hc1 l) (he l)
  refine ⟨?_, smul_2, fun q hq => (hV.red_ne_zero_iff_val_eq_one hq).symm, fun hn => ?_, fun r e => ⟨fun on => ?_, lin r e⟩⟩
  · have := hM.dim (Pi.single v (X.D (M.z v) ^ n)⁻¹) _ (by simpa using hz v) fin
    convert this using 1
    funext q
    refine le_antisymm ?_ (Finset.sup_le fun i _ => ?_)
    · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ v))
      simp only [Pi.single_eq_same, reduction_problem_data.minimal_bound_implies_main, div_eq_mul_inv, le_refl]
    · by_cases h : i = v
      · subst h
        simp only [Pi.single_eq_same, reduction_problem_data.minimal_bound_implies_main, div_eq_mul_inv, le_refl]
      · simp [h]
  · have can := (hF L Ω F t ht hg X b S M hM).2.2.2.1 n hn
    refine ⟨?_, fun q hq => can q hq ▸ Finset.le_sup (f := fun i => M.minimal_bound_implies_main X n i q) (Finset.mem_univ v)⟩
    obtain ⟨r, e, he, on⟩ := hM.dim (fun i => (X.D (M.z i) ^ n)⁻¹) _
      (fun h => inv_ne_zero (hz v) (congrFun h v)) fin
    refine ⟨r, e, he, fun x => ?_⟩
    rw [can _ (sum_mem fun l _ => Submodule.smul_mem _ _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)), ← on x]
    simp only [reduction_problem_data.minimal_bound_implies_main, div_eq_mul_inv]
  · rw [Fintype.linearIndependent_iff]
    intro g hg l
    by_contra hl
    rw [← lin r e (fun l => algebraMap L Ω (g l)) g (fun l => (valuation_basis_eq_one on l).le) (fun l => by simp)] at hg
    have h1 : M.minimal_bound_implies_main X n v (∑ l, algebraMap L Ω (g l) • e l) ≤ 1 := by
      rw [on]
      exact Finset.sup_le fun l _ => b.b_algebraMap_le_one _
    have h2 := orthonormal_basis_norm_bound on (fun l => algebraMap L Ω (g l)) l
    rw [b.b_algebraMap_ne_zero hl] at h2
    exact (hV.red_ne_zero_iff_val_eq_one h1).1 (le_antisymm h1 h2) hg

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
