import Proofs.good_valuation_transfer
import Proofs.dvr_ratio_construction

set_option autoImplicit false
namespace ideal_saturation_main_theorems.B
open MvPolynomial
theorem ambient_hypotheses_imply_dual_frame_valuation_extension : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → gauss_norm_2 := by
  intro o N n d K R _ _ _ _ O π I x adjugate_times_eval ir m sum_is_type_fn d_dx2
  obtain ⟨-, -, p0, ord⟩ := o.order N n d 0 0 K O I adjugate_times_eval m sum_is_type_fn π ir
  obtain ⟨ev, aeval_homogeneous_scaling_independence_valuation⟩ : ∃ ev : exponential_map_posdef N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f := ⟨(aeval x : exponential_map_posdef N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have teichmuller_lift_zero_teichmuller_lift_aggregation : ∀ i, ev (X i) = x i := fun i => by rw [← aeval_homogeneous_scaling_independence_valuation, map_X, aeval_X]
  have inverse_twelve_k_sq : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← aeval_homogeneous_scaling_independence_valuation, map_C, aeval_C]
    rfl
  have left_kernel_of_one_minus_eps : ∀ f k, f.IsHomogeneous k → (f ∈ I.comap (map O.subtype) ↔ ev f = 0) := fun f k h => aeval_homogeneous_scaling_independence_valuation f ▸ d_dx2.1 _ k (h.map _)
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.f_is_additive N n O _).2 sum_is_type_fn).2.2 inferInstance)⟩
  obtain ⟨V, v1, v2, v3, bound_g_by_beta_J⟩ := iterated_tower_bounds.gauss_norm ev p0 (fun f k h z => (o.sat N O _).1 (Ideal.mem_sup_left ((left_kernel_of_one_minus_eps f k h).2 z))) (inverse_twelve_k_sq π)
    ((map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z)) ((o.sat N O _).1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) (ord l).1 (fun f k h z => by
      obtain ⟨a, e, f₀, b, c, q⟩ := (ord l).2 f k (mt (left_kernel_of_one_minus_eps f k h).1 z) h
      have := (left_kernel_of_one_minus_eps _ (e + k) (((isHomogeneous_X_pow l e).mul h).sub (map_pow (C : O →+* exponential_map_posdef N O) π a ▸ b.C_mul _))).1 q
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, inverse_twelve_k_sq, sub_eq_zero] at this
      exact ⟨a, e, f₀, b, c, this⟩) (iterated_tower_bounds.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [inverse_twelve_k_sq, inverse_twelve_k_sq]; exact map_div₀ _ _ _⟩) (by simp only [teichmuller_lift_zero_teichmuller_lift_aggregation]; exact d_dx2.2))
  refine ⟨V, v1, v2, fun f k i h => ?_, by simp only [aeval_homogeneous_scaling_independence_valuation]; exact bound_g_by_beta_J⟩
  rw [aeval_homogeneous_scaling_independence_valuation, ← teichmuller_lift_zero_teichmuller_lift_aggregation, ← map_pow]
  exact v3 f _ k h (isHomogeneous_X_pow i k) fun c => (ord i).1 (p0.mem_of_pow_mem k c)
end ideal_saturation_main_theorems.B
