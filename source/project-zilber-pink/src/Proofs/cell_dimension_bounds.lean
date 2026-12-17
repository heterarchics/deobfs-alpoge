import Proofs.approximation_data_main
import Proofs.monotone_predicate_radius
import Proofs.monotone_in_bound
import Proofs.diophantine_approx_bounds_2
import Proofs.projection_intertwining
import Proofs.lie_algebra_ad_stability
import Proofs.lie_algebra_complexification

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main.divisibility_modular_approximation
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter fast_growing_bounds_algebraic.K
variable {D : data_bundle_almost_complex_lattice_automorphic} {R b : ℕ}

theorem cell_dimension_bound (c : group_action_analytic_solution.chart_data_structure D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem eval_snd_map {σ τ : Type} [Finite σ] [Finite τ] (f g : σ → τ → ℝ) : ∀ᶠ u in atTop, ∀ i j, f i j ≤ u ∧ g i j ≤ u :=
  eventually_all.2 fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
variable (h : bounded_integral_element_bounded_integrality D R) (l : A 81 R ≤ b)
include h l
theorem y0_in_domain_X : ‖D.y₀‖ ≤ b := by
  have : diophantine_approx_class (sc_from_ack_two h.1) D 0 := ⟨h⟩
  exact (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 (diophantine_approximation_and_covering.asymptotic_relation_real_one_dim (gl_scaling_invariance.tower_one_lower_bound (j := 80) h.1) (S := fun u => ∀ i, |D.y₀ i| ≤ u) (predicate_approximation_truncation (sc_from_ack_two h.1) 80)
    (eventually_all.2 fun _ => eventually_ge_atTop _) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le l) (u := b))
theorem complement_mul_mu (c : group_action_analytic_solution.chart_data_structure D) (hB : coordinate_integrality ℂ R c.B) :
    ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ, (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ b ∧ ‖c.B i p‖ ≤ b := by
  have := bounded_equivalence_extension.sc_from_ack_two holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two h.1
  have : diophantine_approx_class (sc_from_ack_two h.1) D 0 := ⟨h⟩
  have : sc_reaches_class (sc_from_ack_two h.1) c.N 0 := ⟨(cell_dimension_bound c).trans h.2.1.1⟩
  have : algebraic_element ℝ (sc_from_ack_two h.1) c.B 1 := ⟨fun y => (algebraic_element.of_exists_and_bound (K := ℝ) (s := sc_from_ack_two h.1) (i := 0) (z := c.B y.1 y.2.1) (hB (y.1, y.2.1, ()))).al y.2.2⟩
  have : algebraic_element ℝ (sc_from_ack_two h.1) (D.pm D.y₀) 10 := ⟨cons_bit _ 10⟩
  obtain ⟨G, k⟩ := transfer_structure_congruence.Ab.apply_group_element_at_index c L.lie_algebra_property_instance L.lie_instance matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  rw [c.op.2.2.2.2] at k
  exact diophantine_approximation_and_covering.asymptotic_relation_real_one_dim (gl_scaling_invariance.tower_one_lower_bound (j := 80) h.1) (S := fun u => ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ,
    (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ u ∧ ‖c.B i p‖ ≤ u) (predicate_approximation_truncation (sc_from_ack_two h.1) 80)
    ((eval_snd_map _ _).mono fun u v => ⟨G, k, v⟩) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le l) (u := b)
theorem bounded_idempotent_existence (Y τ H : sq_matrix D.n ℂ) [algebraic_element ℝ (sc_from_ack_two h.1) Y 30] [algebraic_element ℝ (sc_from_ack_two h.1) τ 30] [algebraic_element ℝ (sc_from_ack_two h.1) H 30] {e Ψ : sq_matrix D.n ℂ}
    (m : e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((transpose_relation D.L ℂ)⁻¹ * τ + e - H) = 1) :
    ∃ e Ψ : sq_matrix D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((transpose_relation D.L ℂ)⁻¹ * τ + e - H) = 1 ∧
      ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b := by
  have := bounded_equivalence_extension.sc_from_ack_two holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two h.1
  have : diophantine_approx_class (sc_from_ack_two h.1) D 0 := ⟨h⟩
  have u := (L.M_nonsingular (R := ℂ) D.mem).isUnit
  obtain ⟨e, Ψ, Z, ⟨k, m⟩, n⟩ := diophantine_approximation_and_covering.asymptotic_relation_real_one_dim (gl_scaling_invariance.tower_one_lower_bound (j := 80) h.1) (S := fun u => ∃ e Ψ Z : sq_matrix D.n ℂ, (transpose_relation D.L ℂ * Z = τ ∧ e * e = e ∧
    (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * (Z + e - H) = 1) ∧ ∀ i j, ‖e i j‖ ≤ u ∧ ‖Ψ i j‖ ≤ u) (predicate_approximation_truncation (sc_from_ack_two h.1) 80)
    ((eval_snd_map _ _).mono fun _ v => ⟨e, Ψ, _, ⟨mul_nonsing_inv_cancel_left _ _ u, m⟩, v⟩) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le l) (u := b)
  exact ⟨e, Ψ, m.1, m.2.1, m.2.2.1, by rw [← k, nonsing_inv_mul_cancel_left _ _ u]; exact m.2.2.2, n⟩
omit h l

theorem final_finiteness_result (F : ℕ → ℕ) : main_convergence_implication F := fun tr product_height g us ch D R b h l => by
  obtain ⟨c, hc⟩ := (ch D R _ h le_rfl).1
  have h1 := diophantine_approximation_and_covering.iterate_preserves_domain g h 1
  have l1 : A 81 (F^[1] R) ≤ b := (diophantine_approximation_and_covering.A_9i_le_iterated_F g R (k := 99)).trans l
  have c2 := (ch D _ b h1 (diophantine_approximation_and_covering.iterate_bound_by_threshold g l (j := 2))).2 c hc.1
  obtain ⟨P, p, q⟩ := complement_mul_mu h1 l1 c hc.1
  have block_extract_lower_right := diophantine_approximation_and_covering.monotone_in_rank_bound h (diophantine_approximation_and_covering.iterate_bound_by_threshold g l (j := 0))
  obtain ⟨e, Ψ, m⟩ := product_height D
  have : diophantine_approx_class (sc_from_ack_two h1.1) D 0 := ⟨h1⟩
  have : algebraic_element ℝ (sc_from_ack_two h1.1) (D.pm D.y₀) 10 := ⟨cons_bit _ 10⟩
  have : algebraic_element ℝ (sc_from_ack_two h1.1) ((2 : ℂ)⁻¹ • (D.pm D.y₀ + D.filter_add_step D.y₀)) 30 := ⟨cons_bit _ 30⟩
  have : algebraic_element ℝ (sc_from_ack_two h1.1) (Matrix.of fun i j =>
    (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) 30 := ⟨cons_bit _ 30⟩
  have : algebraic_element ℝ (sc_from_ack_two h1.1) (D.embed_right_real D.y₀) 30 := ⟨cons_bit _ 30⟩
  exact ⟨⟨⟨block_extract_lower_right.1, block_extract_lower_right.2.1⟩, us D R b h (diophantine_approximation_and_covering.iterate_bound_by_threshold g l (j := 1)), fun y u y₁ v e => (tr D y u y₁ v e).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 65536 ≤ b from block_extract_lower_right.1)) (analytic_diophantine_approximation.divisibility_modular_approximation.sesquilinear_form_nonneg u _))⟩, ⟨c, P, p⟩, c2.1, ⟨y0_in_domain_X h1 l1, q⟩,
    fun y u => ⟨(c2.2.2 y u).1, fun v w => ((c2.2.2 y u).2.1 v w).imp_right fun k => k.trans ((mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.1 w) diophantine_approximation_and_covering.tower_positive_diophantine_approximation_and_covering.le).trans_eq (mul_inv_cancel₀ (a := diophantine_approximation_and_covering.filter_add_step b y) diophantine_approximation_and_covering.tower_positive_diophantine_approximation_and_covering.ne'))⟩, bounded_idempotent_existence h1 l1 _ _ _ m⟩

end fast_growing_bounds_algebraic.approximation_data_main.divisibility_modular_approximation
