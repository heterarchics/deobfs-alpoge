import Proofs.diophantine_height_bounds_4
import Proofs.ackermann_growth_bound_2
import Proofs.ackermann_iterate_monotone
import Proofs.number_field_height_bounds_2

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.J
open almost_complex_lattice_automorphic automorphic_transfer_framework
open fast_growing_bounds_algebraic (fast_growing_structure fast_growing_extends_ackermann iterate_99)
open fast_growing_bounds_algebraic.J (subadditive_monotone_function_weight_system_pairing_3 B)
abbrev period_domain_seminorm_axiom_bundle := fast_growing_bounds_algebraic.J.period_domain_seminorm_axiom_bundle
variable {m i : ℕ} {S : zeta_measure_structure} {X Y : (ℕ → ℕ) → Prop}
theorem up (h : period_domain_seminorm_axiom_bundle m i X) (m' i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : period_domain_seminorm_axiom_bundle m' i' X := fun _ g l => fast_growing_bounds_algebraic.J.period_domain_seminorm_axiom_bundle.at h g l i' a b
theorem analytic (h : period_domain_seminorm_axiom_bundle m i X) (h' : period_domain_seminorm_axiom_bundle m i Y) : period_domain_seminorm_axiom_bundle m i fun F => X F ∧ Y F := fun F g l => ⟨h F g l, h' F g l⟩
theorem approx_star (j : ∀ F, fast_growing_structure F → X F → Y (iterate_99 F)) (h : period_domain_seminorm_axiom_bundle m i X) : period_domain_seminorm_axiom_bundle m (1 + i) Y := fast_growing_bounds_algebraic.J.period_domain_seminorm_axiom_bundle.Q_a_le_J fun F g l => j _ (fast_growing_bounds_algebraic.J.iterate_positive_growth g i) (h F g l)
theorem vec_concat {X Y : (ℕ → ℕ) → zeta_measure_structure → Prop} (j : large_k_property_instances X Y) (p : period_domain_seminorm_axiom_bundle m i (sc_extended_class · S)) (h : period_domain_seminorm_axiom_bundle m i (X · S)) : period_domain_seminorm_axiom_bundle m (1 + i) (Y · S) :=
  fast_growing_bounds_algebraic.J.period_domain_seminorm_axiom_bundle.Q_a_le_J fun F g l => j _ S (p F g l) (h F g l)
theorem lo (M : subadditive_monotone_function_weight_system_pairing_3 Y) (k n : ℕ) (j : ∀ F, fast_growing_structure F → X F → Y (iterate_99^[k] (fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99^[n] F)))) (h : period_domain_seminorm_axiom_bundle m i X) (a : 6 ≤ m := by decide)
    (b : n + i ≤ 999 := by decide) : period_domain_seminorm_axiom_bundle (m + 1) k Y :=
  fast_growing_bounds_algebraic.J.period_domain_seminorm_axiom_bundle.one_le_pow_2 M k (i := n + i) (fun g => by rw [Function.iterate_add_apply]; exact j _ (fast_growing_bounds_algebraic.J.iterate_positive_growth g i) (h _ g le_rfl)) a b
theorem integrality_level_monotone : subadditive_monotone_function_weight_system_pairing_3 (height_growth_for_collection · S) := fun F G l h D R s y k _ ξ t p w => by
  have := h D R s y k ξ t p w
  have z : 0 ≤ theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht ξ := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by simpa using w ∅ (by simp)) (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := k)))
  have height_zero_real : 0 ≤ theta_series_lie_algebra.height_bounds_and_theta_series_approximation.normalized_log_discriminant_height_bounds_and_theta_series_approximation k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l R)) (by positivity))
theorem two_point_dichotomy_implies_rational_span_approximation : subadditive_monotone_function_weight_system_pairing_3 (two_point_dichotomy_statement · S) := fun F G l h D R s A a y y' k₀ k _ _ b c d => (h D R s A a y y' k₀ k b c d).imp
  (fun ⟨U, N, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ => ⟨U, N, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4.trans (pow_le_pow_right₀ (by linarith) (l R)), h_snd_bound⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]) (l R)) _) (Nat.cast_nonneg _))
theorem separation_proximity_dichotomy_implies_rational_span_approximation : subadditive_monotone_function_weight_system_pairing_3 (main_bessel_function_bound · S) := fun F G l h D R s A a y y' k _ ξ b c => (h D R s A a y y' k ξ b c).imp
  (fun ⟨U, N, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ => ⟨U, N, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound.trans (pow_le_pow_right₀ (by linarith) (l R))⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀ (by linarith) (l R)) _) (Nat.cast_nonneg _))
theorem approx_le_mono_zeta (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) : subadditive_monotone_function_weight_system_pairing_3 (instantiated_finiteness_property · S) := fun F G l h g M lv a f R amf_construction μ b 𝒢 c x d H e =>
  let ⟨ω, u, v⟩ := h g M lv a f R amf_construction μ b 𝒢 c x d H e
  ⟨ω, u.trans (pow_le_pow_right₀ (by linarith [(good_triples_height.P.bounded_pred_decompose h0 e).2.2, Nat.cast_nonneg (α := ℝ) d]) (l R)), v⟩
theorem shifted_bound_property_implies_rational_span_approximation : subadditive_monotone_function_weight_system_pairing_3 (shifted_bound_property · S) := fun F G l h g r M R b lv amf_construction s δ V c =>
  let ⟨u, v, w⟩ := h g r M R b lv amf_construction s δ V c
  ⟨u, v.trans (l _), fun W o i => let ⟨P, p1, ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, p2⟩, two_pow_le_ack_three⟩ := w W o i; ⟨P, p1, ⟨⟨k, matrix_right_inverse.trans (l _), matrix_left_inverse⟩, p2⟩, two_pow_le_ack_three⟩⟩
end diophantine_approximation_bounds_7.J
