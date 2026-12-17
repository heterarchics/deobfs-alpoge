import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem prop_imp_chain_l_holds : prop_imp_chain_l := by
  intro hm hF hL L Ω F _ _ _ _ _ _ t ht hg X b S M hM a a' i v
  have hz : X.D (M.z v) ≠ 0 := (hm.vertex L Ω F t ht X b S M hM.pre v).2.2
  set w := (X.D (M.z v))⁻¹ with hw
  have hw0 : w ≠ 0 := inv_ne_zero hz
  have e : ∀ (n : ℤ) q, q / X.D (M.z v) ^ n = w ^ n * q := fun n q => by rw [hw, inv_zpow, div_eq_inv_mul]
  have shift_deriv : ∀ f, M.v v ((w • X.D) f) ≤ M.v v f :=
    hM.shift_deriv v ((w • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hw, hz])
  have existence_of_local_system : ∀ (j : ℕ) f, M.v v ((w • X.D)^[j] f) ≤ M.v v f := fun j f => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact Function.iterate_succ_apply' _ j f ▸ (shift_deriv _).trans ih
  refine ⟨fun s hs frame_derivative_formula => ?_, fun I _ q q' hq hq' frame_derivative_formula => mem_ker_iterated_derivations_iff.2 fun j hj => ?_⟩
  · have hs' : (w ^ a) ⊗ₜ[Ω] (w ^ a') * s ∈ tensor_add_subgroup_closure Ω {f | M.v v f ≤ 1} {f | M.v v f ≤ 1} :=
      mul_tmul_mem_box_set (fun f hf => e a f ▸ hf) (fun f hf => e a' f ▸ hf) hs
    rw [reduction_problem_data.minimal_bound_implies_main, e, zpow_add₀ hw0, zpow_add₀ hw0, zpow_natCast, ← (hL Ω F X.D w _ _ i s frame_derivative_formula).2]
    refine span_box_induction (p := fun s => M.v v (iterated_derivation_tensor_map (w • X.D) i s) ≤ 1) (fun f hf q hq => ?_) (by simp)
      (fun s t hs ht => ?_) (fun s hs => ?_) hs'
    · rw [iterated_derivation_tmul, map_mul]
      exact mul_le_one' hf ((existence_of_local_system i q).trans hq)
    · rw [map_add]
      exact (Valuation.map_add _ _ _).trans (max_le hs ht)
    · rwa [map_neg, Valuation.map_neg]
  · have h_red_iterate_comm : ∀ (j : ℕ) f, M.v v f ≤ 1 → M.red v ((w • X.D)^[j] f) = (S.X v).D^[j] (M.red v f) := fun j f hf => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
          ← (hF L Ω F t ht hg X b S M hM).1 v _ ((existence_of_local_system j f).trans hf), reduction_problem_data.scaled_reduction, e, zpow_one]
        rfl
    have h0 := mem_ker_iterated_derivations_iff.1 (hL Ω F X.D w (w ^ a) (w ^ a') i _ frame_derivative_formula).1 j hj
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum, iterated_derivation_tmul, ← e] at h0
    have h1 := congrArg (M.red v) h0
    rw [hM.tocompatible_valuation_axioms.red_zero_eq_zero, (hM.tocompatible_valuation_axioms.red_sum_integral _ _ fun l _ => ?_).1] at h1
    · rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [iterated_derivation_tmul, hM.cast_zmod_mul _ _ _ (hq l) ((existence_of_local_system j _).trans (hq' l)), h_red_iterate_comm j _ (hq' l)]
      rfl
    · rw [map_mul]
      exact mul_le_one' (hq l) ((existence_of_local_system j _).trans (hq' l))

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
