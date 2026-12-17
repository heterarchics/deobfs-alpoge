import Proofs.hypotheses_bundle_structure
import Proofs.conjugate_norm_height
import Proofs.divisibility_height_bounds
set_option autoImplicit false

open bounded_height_framework_2 ideal_saturation_main_theorems.B MvPolynomial
namespace ideal_saturation_main_theorems.D
open divisibility_height_bounds
theorem main_implication_main_implication_chain_4 : auxiliary_data_spectral_sl2_analytic → schneider_transcendence_height.valuation_extension_from_minpoly → schneider_transcendence_height.finite_solution_set_schneider_transcendence_height_2 → transcendence_basis_height_finiteness := by
  intro _ weight_sum_equals_fderiv_ratio fin_n_vector K _ _ fg
  obtain ⟨q, t, θ, P, W, Q, h, j, tb, top, action_end, fintype_instance, shifted_embedding_plus, mQ, weighted_sum_with_log_term, h0, polynomial_hom_add_variable, ja, ex⟩ := P_implies K fg
  choose co hc using ex
  refine ⟨P.natDegree.factorial, q, t, tb, fun κ _ C => ?_⟩
  obtain ⟨e, he⟩ := word_map_in_power derivation_frame_existence.height_bound_properties_theorem P.natDegree mQ C
  refine ((fin_n_vector q (κ × Fin P.natDegree) h e h0).image fun c i => ∑ k, j (c (i, k)) * θ ^ k.1).subset fun σ hσ => ⟨fun z => co (σ z.1) z.2, fun a b t₀ a_anticommutes_with_b n z => ?_, funext fun i => (hc (σ i)).symm⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have s := adjoin_separable polynomial_hom_add_variable _ n.1
  refine he t₀ _ s (action_end.natDegree_map _) ((Polynomial.map_dvd _ weighted_sum_with_log_term).trans (dvd_of_eq ?_)) (fun k => eval _ (a (z.1, k)) / eval _ b) (fun M _ _ η l r => ?_) z.2
  · rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (ringHom_ext (fun _ => by simp) fun _ => by simp)
  obtain ⟨π, pl, m, rfl, ht⟩ := weight_sum_equals_fderiv_ratio K M q t θ P _ η tb.1 top action_end fintype_instance shifted_embedding_plus r (s.aeval_derivative_ne_zero r)
  have ev : ∀ u : π.A, π.val u = π.φ u := fun u => dif_pos u.2
  have w := fun i => val (a := fun k => a (i, k)) (c := fun k => j (co (σ i) k)) ev pl ht m n.2 (fun k => by rw [← ja, ← ja, ← map_mul]; exact congrArg j (a_anticommutes_with_b (i, k))) (hc (σ i))
  have := hσ M { π.A with algebraMap_mem' := ratio_in_field ev pl } π.val l ⟨π.φ, ev⟩ (fun _ g _ => pl g) (fun i => (ht i).1) (fun i => (w i).1) z.1
  simpa only [fun i => (w i).2, fun i => (ht i).2, Rat.cast_intCast] using this
end ideal_saturation_main_theorems.D
