import Proofs.lie_algebra_analytic_extension
import Proofs.polynomial_degree_bounds_4
import Proofs.lie_algebra_polynomial_separation

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_polynomial_separation
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric MvPolynomial theta_series_lie_algebra.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open good_triples_height (is_bounded_matrix analytic_continuation_principle_good_triples_height OpSubgroupStructure size_bound_condition_good_triples_height)
open approximation_growth_bounds (E)
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness

def lie_algebra_integer_span_property (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, bounded_element_condition c T → good_sequence_properties 𝔥 T → spectral_gap_data 𝔥 N →
  ∃ h : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → matrix_over (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    cons_bit 𝔥 = Submodule.span ℂ (Set.range fun k => toC (omega_is_good (h k)))

def units_subgroup (a b R : ℕ) : ℕ := approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness (a + 40) (b + a + E 9 R)
theorem main_parametrized_luftig (cn : analytic_continuation_principle_good_triples_height) {M R : ℕ} (choice_H_plus_one_le_2_b : OpSubgroupStructure 6 g M) (amf_construction : size_bound_condition_good_triples_height g r M R) (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
    (S : Finset (triplet_structure (g + r))) (v : triplet_structure (g + r) → ι → ℤ) (f : β → MvPolynomial (coefficient_sum_type g r M) ℂ)
    (Q : L → MvPolynomial (ι ⊕ grid_pair (g + r)) ℂ) : 0 < e → 1 ≤ Y → (∀ k, approximation_growth_bounds.complex_structure_matrix Set.univ δ (f k)) →
    (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, good_triples_height.witt_congruence_pair R p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (eval_grid_pair p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    units_subgroup (Fintype.card ι) (δ + e) R * Y ^ (1 / (e : ℝ)) < S.card →
    ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → triplet_structure (g + r)) (d : ℂ → ι → ℂ), analytic_matrix_path_property T ∧ smooth_decay_condition d ∧ T 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ is_algebraically_dependent 1 d ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (eval_grid_pair (T t))) (Q l) = 0 :=
  cn g M choice_H_plus_one_le_2_b r R amf_construction δ e ι L β Y S v f Q
attribute [local irreducible] units_subgroup

theorem parametric_subspace_nonconstant_existence (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (cn : analytic_continuation_principle_good_triples_height) {M R₀ δ m e : ℕ} (choice_H_plus_one_le_2_b : OpSubgroupStructure 6 g M) (amf_construction : size_bound_condition_good_triples_height g r M R₀) {𝔲 : Sub r}
    {D : cell_lifting_data g r M 𝔲} (ha : D.polynomial_data_structure) {W : Set (triplet_structure (g + r))} {β : Type} {f : β → MvPolynomial (coefficient_sum_type g r M) ℂ}
    (f1 : ∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) (f2 : ∀ T ∈ extended_siegel_domain g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ W) {g₁ r₁ : ℕ}
    {c : ℝ} (ms : lie_algebra_integer_span_property (g₁ + g) (r₁ + r) c m) (e0 : 0 < e) {μ μ' : ℕ} (hδ : (μ + μ' + 1) * 3 ≤ δ) {s : triplet_structure (g₁ + r₁)}
    (hs : bounded_element_condition c s) {k N : ℕ} {Y : ℝ} (one_le_y_x : ((N + 2) ^ m : ℕ) ≤ Y) {S : Finset (triplet_structure (g + r))}
    (hS : ∀ p ∈ S, (is_bounded_matrix p ∧ bounded_element_condition c p) ∧ p ∈ W ∧ D.good_dim (D.closure_transfer_across_spans p) = k ∧ ∃ 𝔥, good_sequence_properties 𝔥 (combine_integrals s p) ∧ spectral_gap_data 𝔥 N ∧
      module_finite_bound (cons_bit 𝔥) (combine_integrals s p) = μ ∧ bilinear_rank (cons_bit 𝔥) (combine_integrals s p) = μ' ∧ ∀ T ∈ extended_siegel_domain g r, good_sequence_properties 𝔥 (combine_integrals s T) → T ∈ D.closure_transfer_across_spans p)
    (hC : units_subgroup (Fintype.card (det_delta_matrix (g₁ + g + (r₁ + r)))) (δ + e) R₀ * Y ^ (1 / (e : ℝ)) < S.card) :
    ∃ T : ℂ → triplet_structure (g + r), T 0 ∈ S ∧ analytic_matrix_path_property T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ W) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
      ∀ 𝔩, compatible_tau_lie 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ shifted_set 𝔩 (T 0)) → is_algebraically_dependent (1 + product_height (𝔩 ⊓ combined_lie_algebra 𝔲 (T 0)) (T 0)) (matrix_eq_entrywise T) := by
  classical
  obtain ⟨L, R, lifted_derivation_apply, hR⟩ := extended_rank_constrained_system (g₁ + g + (r₁ + r)) μ μ' (fin_g_coproduct (g₁ + g + (r₁ + r)) × fin_g_coproduct (g₁ + g + (r₁ + r)))
  have rk := (l.main_boundedness (g₁ + g) (r₁ + r)).1
  have red := fun p hp => ((l.pair_product_compat g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1.2
  choose! 𝔥 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A using fun p hp => (hS p hp).2.2.2
  choose! H bound_iterated k_leq_R_bound using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  have dt : ∀ p ∈ S, exists_decomposition (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = cons_bit (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (k_leq_R_bound p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (eval_grid_pair (combine_integrals s p))) (R i) = 0) →
      good_sequence_properties (𝔥 p') (combine_integrals s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', a_le_t_minus_invR_times_J_with_Q p' hp']; exact (hR' p' hp' _).1.1 h)
  choose q dq hq using fun x => show ∃ q : MvPolynomial (det_delta_matrix (g₁ + g + (r₁ + r)) ⊕ grid_pair (g + r)) ℂ, q.totalDegree ≤ 1 ∧
      ∀ d T, eval (Sum.elim d (eval_grid_pair T)) q = Sum.elim d (eval_grid_pair (combine_integrals s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), (totalDegree_X _).le, fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [combine_integrals, eval_grid_pair]⟩, ⟨0, by simp [combine_integrals, eval_grid_pair]⟩, ⟨0, by simp [combine_integrals, eval_grid_pair]⟩,
      ⟨X (.inr (i, j)), by simp [combine_integrals, eval_grid_pair]⟩]
  have ev : ∀ d T i, eval (Sum.elim d (eval_grid_pair T)) (bind₁ q (R i)) = eval (Sum.elim d (eval_grid_pair (combine_integrals s T))) (R i) := fun d T i => by
    simp only [eval_bind_eval, hq]
  obtain ⟨_, hp, p', hp', U, d, c1, c2, rfl, main_result_step_three, linear_bound_coefficient, main_result_final, secondary_classification_result⟩ := main_parametrized_luftig cn choice_H_plus_one_le_2_b amf_construction δ e (det_delta_matrix (g₁ + g + (r₁ + r))) L β Y S
    (fun p x => H p x.1 x.2.1 x.2.2) f (fun i => bind₁ q (R i)) e0
    (le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (Nat.succ_pos _))) one_le_y_x) (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun i => (bind1_degree_bound_theta_function_analytic_deformation (lifted_derivation_apply i) dq).trans ((mul_one _).trans_le hδ))
    (fun p hp => ⟨⟨(hS p hp).1.1.1, p, (hS p hp).1.1, fun i j => by simp⟩, (f2 p (hS p hp).1.1.1).2 (hS p hp).2.1,
      fun i => (ev _ _ i).trans ((hR' p hp _).1.2 ⟨(a3 p hp).le, (a_le_t_minus_invR_times_J_with_Q p hp).le⟩ i),
      fun x => le_trans (by exact_mod_cast bound_iterated p hp x.1 x.2.1 x.2.2) one_le_y_x⟩) hC
  clear hC cn amf_construction choice_H_plus_one_le_2_b one_le_y_x bound_iterated ms dq lifted_derivation_apply hδ
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have combined_symplectic_specialization_result := fun t ht i => (ev _ _ i).symm.trans ((secondary_classification_result t ht).2 i)
  refine ⟨U, hp, c1, fun t ht => (f2 _ (c1.2 t ht)).1 (secondary_classification_result t ht).1, main_result_final, fun 𝔩 e1 e2 =>
    rank_bound_from_vanishing G c2 c1.1 linear_bound_coefficient (U := idempotent_trace_decomposition (𝔩 ⊓ combined_lie_algebra 𝔲 (U 0)) (U 0)) fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← main_result_step_three]; exact combined_symplectic_specialization_result 0 z0 i
  obtain ⟨𝔨, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := (l.pair_product_compat g₁ r₁ g r).2.2.1 _ _ _ g1
  have integer_null_vector_existence_result := cell_lifting_data.degree_plus_finrank_identity_for_torus l ha (hS _ hp).1.1.1
  have existence_bound_lie_auxiliary := cell_lifting_data.degree_plus_finrank_identity_for_torus l ha (hS _ hp').1.1.1
  rw [(hS _ hp).2.2.1] at integer_null_vector_existence_result
  rw [(hS _ hp').2.2.1] at existence_bound_lie_auxiliary
  rw [((l.orbit_topology g r _ _ e1).2.2.2.1 _ ((((l.orbit_stabilizer_axioms_2 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.top_divides_y0 l)).2.2.1]
  refine ⟨perturbation_in_lie_normalizer l h e1 e2, dimension_inequality_submodule G l D g2 (hS _ hp').1.1.1 (fun T hT => ackermann_bound_by_A p' hp' T hT.1 (eta2_over_eta3_cubed.le hT)) (existence_bound_lie_auxiliary.symm.trans integer_null_vector_existence_result)
    ((analytic_zeta_polynomial_dependence_result Δ).2 (lie_algebra_span_submodule_bound _ _ ?_))⟩
  obtain ⟨matrix_right_inverse, -, matrix_left_inverse, unit_shift_lemma⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((matrix_right_inverse _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (combine_integrals 0 Δ) (fun i => by
      rw [← main_result_step_three]
      exact diagonal_conjugation_preserves_relation h s (R i) fun t ht => combined_symplectic_specialization_result t ht i) _ g1.2.2 matrix_left_inverse
  rwa [unit_shift_lemma, Submodule.smul_mem_iff _ (by simp)] at this

end theta_series_lie_algebra.lie_algebra_polynomial_separation
