import Proofs.ideal_saturation_main_2
import Proofs.analytic_polynomial_approximation

set_option autoImplicit false

open MvPolynomial Topology derivation_frame_existence

namespace ideal_saturation_main_theorems

theorem implies_prop_chain : combinatorial_structure_probabilistic_independence_bounds_2 → refined_local_solution_data → is_integral_multiple := by
  intro construct_jacket_instance fin2_decompose N c G κ x f g y h0 h1 hy h2
  obtain ⟨σ, hσ, h3⟩ := fin2_decompose N c G κ x h0 h1
  obtain ⟨aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := construct_jacket_instance N c ℂ G κ x h0 h1
  obtain ⟨h, n, m⟩ := j_cusp_form_discriminant_decay (gen G ⊔ Ideal.span {g}) f fun r => by
    obtain ⟨p, hp⟩ := scaled_convexity_bound.eval_difference_jacobian hy (r + 1)
    obtain ⟨q, hq, hm⟩ := aeval_ring_hom_transcendence_composite_result (f - g * p) (r + 1)
    obtain rfl := scaled_convexity_bound.analytic_division_uniqueness hσ (h3.self_of_nhds.2.2 h0) (h3.mono fun _ u => ⟨u.1, u.2.1⟩) h2 hp hq hm
    rw [map_zero, sub_zero] at hm
    rw [← sub_add_cancel f (g * p)]
    exact add_mem (SetLike.le_def.1 (sup_le_sup le_sup_left (Ideal.pow_le_pow_right r.le_succ)) hm)
      (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g))))
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton'.1 hb
  exact ⟨h, f', n, by rwa [← e, add_sub_cancel_right]⟩

end ideal_saturation_main_theorems
