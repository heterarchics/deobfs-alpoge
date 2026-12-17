import Proofs.diophantine_implication_chains
import Proofs.dvr_ratio_construction
import Proofs.valuation_subring_extension_3

set_option autoImplicit false
namespace ideal_saturation_main_theorems.D
open MvPolynomial
theorem implies_chain : extended_hypotheses_bundle → prime_ideal_approximation_property_main_implication_chain_4 → valuation_extension_existence_condition := by
  intro o bound_card_product_function_space N n d a b K _ _ O I m sum_is_type_fn R _ _ x d_dx2
  obtain ⟨-, p0, w_field_2, e, cn⟩ := bound_card_product_function_space N n d a b K O I m sum_is_type_fn
  obtain ⟨ev, aeval_homogeneous_scaling_independence_valuation⟩ : ∃ ev : exponential_map_posdef N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f :=
    ⟨(aeval x : exponential_map_posdef N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have teichmuller_lift_zero_teichmuller_lift_aggregation : ∀ i, ev (X i) = x i := fun i => by rw [← aeval_homogeneous_scaling_independence_valuation, map_X, aeval_X]
  have inverse_twelve_k_sq : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← aeval_homogeneous_scaling_independence_valuation, map_C, aeval_C]
    rfl
  have h0 : ∀ (f : exponential_map_posdef N O) k, f.IsHomogeneous k → ev f = 0 → f ∈ witt_vector_algebra_map (I.comap (map O.subtype)) := fun f k h z =>
    (o.sat N _ _).1 (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ((d_dx2.1 _ k (h.map _)).2 ((aeval_homogeneous_scaling_independence_valuation f).trans z))))
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.f_is_additive N n O _).2 sum_is_type_fn).2.2 inferInstance)⟩
  have x0 : ev (X l) ^ e ≠ 0 := pow_ne_zero e (mt (h0 _ 1 (isHomogeneous_X _ l)) (w_field_2 l))
  obtain ⟨V, v1, v2, v3⟩ := analytic_diophantine_approximation.gauss_norm ev inverse_twelve_k_sq p0 h0 (fun c h => Ideal.mem_comap.2 (by
      rw [map_C, (IsLocalRing.residue_eq_zero_iff c).2 h, C_0]
      exact zero_mem _)) (B.iterated_tower_bounds.subring_of_ratios_exists ev p0 h0) x0 (e := e) (fun f k h z => by
      have q := ((isHomogeneous_X_pow l e).mul h).map O.subtype
      obtain ⟨c, f₀, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := cn _ _ (Nat.le_add_right e k) q fun t => mul_ne_zero x0 z (by
        rw [← map_pow, ← map_mul, ← aeval_homogeneous_scaling_independence_valuation]
        exact (d_dx2.1 _ _ q).1 t)
      have := (d_dx2.1 _ _ (q.sub ((box_power.map _).C_mul c))).1 card_le_two_pow_threshold
      rw [map_sub, aeval_homogeneous_scaling_independence_valuation, map_mul ev, map_pow, map_mul, aeval_C, aeval_homogeneous_scaling_independence_valuation, sub_eq_zero] at this
      exact ⟨c, f₀, box_power, box_scalar_multiple, this⟩) (B.iterated_tower_bounds.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [inverse_twelve_k_sq, inverse_twelve_k_sq]; exact map_div₀ _ _ _⟩) (by simp only [teichmuller_lift_zero_teichmuller_lift_aggregation]; exact d_dx2.2))
  refine ⟨V, v1, fun f k i h => ?_, by simp only [aeval_homogeneous_scaling_independence_valuation]; exact v3⟩
  rw [aeval_homogeneous_scaling_independence_valuation, ← teichmuller_lift_zero_teichmuller_lift_aggregation, ← map_pow]
  exact v2 f _ k h (isHomogeneous_X_pow i k) fun c => w_field_2 i (p0.mem_of_pow_mem k c)
end ideal_saturation_main_theorems.D
