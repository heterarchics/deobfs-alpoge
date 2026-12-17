import Proofs.valuation_rank_monotone

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open automorphic_transfer_framework almost_complex_lattice_automorphic automorphic_transfer_framework.augmented_filter_structure
open fast_growing_bounds_algebraic (growth_param_conditions fast_growing_structure iterate_99)
open approximation_growth_bounds (E)
attribute [local irreducible] approximation_growth_bounds.E

theorem main_result_91 (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) (l1 : dimension_and_lattice_properties) (proper_subgroup_existence : bounded_lattice_enumeration) (pt : embedding_existence_property) (global_result_from_h0 : auxiliary_growth_bound_statement) (all : good_triples_height.transfer_from_height_to_finiteness) {Φ : ℕ → ℕ} {S : zeta_measure_structure} (to_onnf_abbrev : fast_growing_structure Φ) (fac : transfer_property_matrix_determinant_diophantine_approximation Φ S)
    (auxiliary_result_J : dimensional_cardinality_bound Φ S) (deg : main_statement_finite_dimensional Φ S) (abstract_structural_existence : final_estimate Φ S) (main_result_nine : condition_9_property_diophantine_approximation_bounds_8_2 Φ S) : instantiated_finiteness_property (iterate_99 (fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99 Φ))) S := by
  intro g M lv a _ R amf_construction
  obtain ⟨f, cn⟩ := fac g M lv a
  have g1 := g_implies_g_iterated to_onnf_abbrev
  have g2 := g_implies_g g1
  have tower_one_lower_bound := (good_triples_height.P.bound_implies_positive_and_le lv amf_construction.1.1).1
  have lF := fun x => (F_strictly_exceeds_identity to_onnf_abbrev x).le
  obtain ⟨b, hb⟩ : ∃ b, b = Φ R := ⟨_, rfl⟩
  have obtain_divisibility : R ≤ b := (lF R).trans hb.ge
  have sign_form : growth_param_conditions b := tower_one_lower_bound.trans obtain_divisibility
  have prime_bound : E 1 b ≤ Φ b := iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) to_onnf_abbrev sign_form le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99 Φ) (Φ b) := ⟨_, rfl⟩
  have quarter_min : Φ b ≤ c := (F_strictly_exceeds_identity g2 _).le.trans hc.ge
  have cc := ((lF b).trans quarter_min).trans (F_strictly_exceeds_identity g1 c).le
  have fb := monotone_in_matrix_rank_bound amf_construction obtain_divisibility
  have pu : ∀ {μ κ : Type} {x y} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}, good_triples_height.valuation_matrix_data x 𝒢 → x ≤ y → good_triples_height.valuation_matrix_data y 𝒢 :=
    fun h l P u => ⟨good_triples_height.P.bound_monotone_in_R (h P u).1 l l, (h P u).2⟩
  have p := global_result_from_h0 Φ f.closure_transfer_across_spans _ c to_onnf_abbrev (sign_form.trans (lF b)) quarter_min (cn b fb) (hc ▸ pt Φ f.closure_transfer_across_spans _ to_onnf_abbrev (sign_form.trans (lF b)) (cn b fb) (main_result_nine g M lv a f b fb))
    (fun p m d t u => let ⟨N, n1, shift_two⟩ := abstract_structural_existence g M (lv.mono (by norm_num) le_rfl) a f b fb p m d t u
      ⟨N, n1.trans (pow_le_pow_right₀ (by linarith [(good_triples_height.P.bounded_pred_decompose h0 u).2.2, Nat.cast_nonneg (α := ℝ) d]) quarter_min), shift_two⟩)
    fun R' l => (auxiliary_result_J g M (lv.mono (by norm_num) le_rfl) a f R' (monotone_in_matrix_rank_bound fb ((lF b).trans l))).1
  have monomial_to_poly : ∀ Z N N', N ≤ N' → f.closure_transfer_across_spans.bound_predicate Z N → f.closure_transfer_across_spans.bound_predicate Z N' := fun Z N N' l ⟨k, x, u, v, w⟩ =>
    ⟨k, x, u, ⟨theta_series_lie_algebra.counting_function_monotone_in_k v.1 l, v.2.imp fun _ q => ⟨q.1.trans l, q.2⟩⟩, w⟩
  obtain ⟨d0, d1⟩ := deg g M (lv.mono (by norm_num) le_rfl) a f R amf_construction
  rw [← hb] at d0 d1
  have h := all _ _ _ _ _ _ _ _ _ b _ f.model f.spec sign_form ((cn R amf_construction).1.trans hb.ge) cc (monomial_to_poly _ _ _ cc d0)
    (fun Z ⟨k, x, u, _, w⟩ => let ⟨N, v⟩ := (proper_subgroup_existence g a.r a.B).1 k x (((l1 g a.r a.B).2 k x).1 u).1; ⟨N, k, x, u, v, w⟩) monomial_to_poly (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) cc
      refine ⟨(d1 N).1.trans u, fun Z x y i => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, p2⟩, two_pow_le_ack_three⟩ := (d1 N).2 Z x y i
      exact ⟨P, p1, ⟨⟨k, matrix_right_inverse.trans u, matrix_left_inverse⟩, p2⟩, two_pow_le_ack_three⟩) fun μ m 𝒢 u => p μ (m.trans prime_bound) 𝒢 (pu u prime_bound)
  intro μ hμ 𝒢 h𝒢 x d H ha
  obtain ⟨ω, a1, a2⟩ := h μ (hμ.trans obtain_divisibility) 𝒢 (pu h𝒢 obtain_divisibility) x d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ (by linarith [(good_triples_height.P.bounded_pred_decompose h0 ha).2.2, Nat.cast_nonneg (α := ℝ) d]) ?_), a2⟩
  have v1 : ∀ y, iterate_99 Φ y ≤ fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99 Φ) y := fun y => iterate_le_fixed_point (m := 99) to_onnf_abbrev (by omega)
  have v0 : ∀ y, Φ y ≤ fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99 Φ) y := fun y => iterate_le_fixed_point (m := 1) to_onnf_abbrev (by omega)
  have w := iterate_bound_step_diophantine_approximation_bounds_8 (k := 3) g2 (sign_form.trans cc) ((v1 c).trans (iterate_F_succ_bound g2 (hc.le.trans (iterate_F_succ_bound g2 ((v0 b).trans (iterate_F_succ_bound (m := 1) (R := R) g2
    (hb.le.trans (v0 R))))))))
  exact w.trans (iterate_F_monotone_diophantine_approximation_bounds_8 (n := 99) g2 (by norm_num) R)
end diophantine_approximation_bounds_7
