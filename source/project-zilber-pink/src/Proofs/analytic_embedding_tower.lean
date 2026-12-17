import Proofs.smooth_fiber_existence
import Proofs.path_valuation_finite_dim
import Proofs.ackermann_growth_bound_2
import Proofs.rank_bound_via_tangent
import Proofs.polynomial_degree_bounds_4
import Proofs.opaque_bound_implication
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.C.valuation_growth_bounds_2
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial Metric almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open fast_growing_bounds_algebraic (A growth_param_conditions bounded_integral_element_bounded_integrality divisibility_structure fast_growing_structure iterate_99)
open fast_growing_bounds_algebraic.gl_scaling_invariance (filter_mul_step ring_hom_agreement_on_vanishing_elements base_three_property_automorphism_valuation_transfer up)
open automorphic_transfer_framework.N (quaternion_structure respects_quadratic_scaling path_bound_pair vanishing_iff_conditions analytic_continuation_in_lie_subalgebra)
open automorphic_transfer_framework.J (pair_element k_leq_R_bound block_extract_bottom_right_is_left_inverse)
open almost_complex_lattice_automorphic.N.analytic_path_existence (y0_in_domain_X)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r g' r' M k e N R R' : ℕ} {B : augmented_filter_structure g} {B' : augmented_filter_structure g'} {F : ℕ → ℕ} {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic}

theorem sub_2 {σ τ : Type} (s : σ → τ ⊕ ℂ) (P : MvPolynomial σ ℂ) : ∃ P' : MvPolynomial τ ℂ, P'.totalDegree ≤ P.totalDegree ∧
    ∀ w w', (∀ i, (s i).elim w id = w' i) → eval w P' = eval w' P := by
  refine ⟨bind₁ (fun i => (s i).elim MvPolynomial.X C) P, (theta_series_lie_algebra.lie_algebra_polynomial_separation.bind1_degree_bound_theta_function_analytic_deformation (b := 1) le_rfl fun i => ?_).trans_eq (mul_one _), fun w w' h =>
    (eval₂Hom_bind₁ (RingHom.id ℂ) w _ P).trans (congrArg (eval · P) (funext fun i => .trans ?_ (h i)))⟩
  · cases s i
    exacts [(totalDegree_X _).le, (totalDegree_C _).trans_le zero_le_one]
  · cases s i
    exacts [eval_X _, eval_C _]
theorem monotone_in_rank_bound (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem integrality_monotone (h : basis_good_condition B R) (l : R ≤ R') : basis_good_condition B R' :=
  ⟨monotone_in_rank_bound h.1 l, monotone_in_rank_bound h.2.1 l, monotone_in_rank_bound h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem property_D_R_y_monotone_in_R (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {y} (h : divisibility_structure D R y) (b : growth_param_conditions R) (l : R ≤ R') : divisibility_structure D R' y := by
  obtain ⟨P, s, m, χ, w⟩ := h
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) b)
  have q : (R : ℝ) ≤ R' := Nat.cast_le.2 l
  exact ⟨P, fun i j => ⟨(s i j).1.trans (Int.ofNat_le.2 l), (s i j).2.trans (Int.ofNat_le.2 l)⟩, m, χ,
    (a.G.f.sl2_det_approx _ Unit _ _ χ (one_div_pos.2 p) w).1 _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q)⟩
theorem scaled_element_membership (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (to_onnf_abbrev : fast_growing_structure F) (b : growth_param_conditions R) (l : g + r ≤ R) {T : matrix_quadratic_form_bounds.triplet_structure (g + r)} (h : good_triples_height.is_bounded_matrix T) : theta_series_lie_algebra.bounded_element_condition (1 / F R) T := by
  have p : (0 : ℝ) < matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g := by unfold matrix_quadratic_form_bounds.N.truncated_composition_in_kernel; positivity
  have q : (matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g : ℝ) ≤ F R := Nat.cast_le.2 ((good_triples_height.S.eight_times_le_E1 b (le_self_add.trans l)).trans (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) to_onnf_abbrev b le_rfl))
  exact ⟨h.1, (a.G.f.pair_data_approx _).2.1 _ _ _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q) ((fin_n_vector g).2 _ h.2.1), h.2.2⟩
theorem theta_ratio_finset (to_onnf_abbrev : fast_growing_structure F) (b : growth_param_conditions k) (h1 : g + r ≤ k) (h2 : B.E.n ≤ k) : ∃ m, (∀ U (T : matrix_quadratic_form_bounds.triplet_structure (g + r)), theta_series_lie_algebra.module_finite_bound U T < m ∧ theta_series_lie_algebra.bilinear_rank U T < m) ∧
    (m + m + 2) * 3 ≤ F k ∧ Fintype.card (automorphic_transfer_framework.N.separating_model_data B r) ≤ F k ∧ m * m * (F (F k) * k) ≤ F (F (F k)) := by
  have m1 : 4 * ((g + r) * (g + r)) + 1 ≤ A 3 k := fast_growing_bounds_algebraic.gl_scaling_invariance.ad b (filter_mul_step b (ring_hom_agreement_on_vanishing_elements b (by norm_num)) (filter_mul_step b (j := 0) h1 h1)) (ring_hom_agreement_on_vanishing_elements b (by norm_num))
  have double_poly_map := filter_mul_step b (fast_growing_bounds_algebraic.gl_scaling_invariance.ad b (j := 0) h1 h1) (fast_growing_bounds_algebraic.gl_scaling_invariance.ad b (j := 0) h1 h1)
  have l1 := (F_strictly_exceeds_identity to_onnf_abbrev k).le
  have choice_q_H_pi_bound := (F_strictly_exceeds_identity to_onnf_abbrev (F k)).le
  have k_leq_R_bound : growth_param_conditions (F (F k)) := b.trans (l1.trans choice_q_H_pi_bound)
  have ad_J_is_idempotent_cubed := ((up m1).trans (to_onnf_abbrev.le k)).trans choice_q_H_pi_bound
  refine ⟨4 * ((g + r) * (g + r)) + 1, fun U T => ?_, (up (filter_mul_step b (fast_growing_bounds_algebraic.gl_scaling_invariance.ad b (fast_growing_bounds_algebraic.gl_scaling_invariance.ad b m1 m1) (ring_hom_agreement_on_vanishing_elements b (a := 2) (by norm_num)))
    (ring_hom_agreement_on_vanishing_elements b (a := 3) (by norm_num)))).trans (to_onnf_abbrev.le k), le_trans ?_
    ((up (fast_growing_bounds_algebraic.gl_scaling_invariance.ad b (filter_mul_step b double_poly_map double_poly_map) (filter_mul_step b (base_three_property_automorphism_valuation_transfer h2) (base_three_property_automorphism_valuation_transfer h2)))).trans (to_onnf_abbrev.le k)),
    (up (filter_mul_step k_leq_R_bound (filter_mul_step k_leq_R_bound (j := 0) ad_J_is_idempotent_cubed ad_J_is_idempotent_cubed) (filter_mul_step k_leq_R_bound (j := 0) le_rfl (l1.trans choice_q_H_pi_bound)))).trans (to_onnf_abbrev.le _)⟩
  · have height_zero_real : theta_series_lie_algebra.module_finite_bound U T ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
    have r1 : theta_series_lie_algebra.bilinear_rank U T ≤ 4 * ((g + r) * (g + r)) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, le_refl]

structure compatible_embedding_structure (j : B.P r → B'.P r') : Prop where
  mem : ∀ x ∈ B.X r, j x ∈ B'.X r'
  inj : Function.Injective j
  co : ∀ i', ∃ o : _ ⊕ ℂ, ∀ x ∈ B.X r, to_lex_ordering (j x) i' = o.elim (to_lex_ordering x) id
  back : ∀ i, ∃ i', ∀ x ∈ B.X r, to_lex_ordering (j x) i' = to_lex_ordering x i
theorem analytic_path_in_X {x : ℂ → B.P r} (h : is_good_embedding_p_adic_galois_framework x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem compatible_embedding_structure.perturbed_matrix {j : B.P r → B'.P r'} (h : compatible_embedding_structure j) {x : ℂ → B.P r} (u : is_good_embedding_p_adic_galois_framework x) : is_good_embedding_p_adic_galois_framework fun t => j (x t) := by
  have o : matrix_quadratic_form_bounds.smooth_decay_condition fun t => to_lex_ordering (j (x t)) := fun i => by
    obtain ⟨(c | c) | c, w⟩ := h.co i
    exacts [(u.1.1 c).congr fun t m => w _ (analytic_path_in_X u t m), (u.2.1 c).congr fun t m => w _ (analytic_path_in_X u t m),
      (differentiableOn_const c).congr fun t m => w _ (analytic_path_in_X u t m)]
  exact ⟨⟨fun i => o (.inl i), fun t m => (h.mem _ (analytic_path_in_X u t m)).1⟩, fun i => o (.inr i), fun t m => (h.mem _ (analytic_path_in_X u t m)).2,
    u.2.2.2.imp fun t m => ⟨m.1, h.inj.ne m.2⟩⟩
theorem identity_is_analytic_analytic_embedding_tower : compatible_embedding_structure fun x : B.P r => x := ⟨fun _ => id, fun _ _ => id, fun i => ⟨.inl i, fun _ _ => rfl⟩, fun i => ⟨i, fun _ _ => rfl⟩⟩
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses)
include a b
theorem analytic_via_equiv {B₂ : augmented_filter_structure (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : transfer_structure_congruence.is_product_embedding e) {s : B.P r} (hs : s ∈ B.X r) : compatible_embedding_structure (pair_element e s) := by
  have k : ∀ i, ∀ x ∈ B.X r, to_lex_ordering (pair_element e s x) (.inr (e i)) = Sum.elim (B.D.co B.D.y₀ s.2) (B.D.co B.D.y₀ x.2) i := fun i x m => by
    change B₂.D.co B₂.D.y₀ (vec_concat e s.2 x.2) (e i) = _
    rw [product_basepoint_eq q, product_map_commutes_with_co q b.ch y0_in_domain_X hs.2 y0_in_domain_X m.2, sum_elim_inl_inr]
  have k' : ∀ i j, ∀ x ∈ B.X r, to_lex_ordering (pair_element e s x) (.inl (theta_series_lie_algebra.box_add_rearrangement g r g r i, theta_series_lie_algebra.box_add_rearrangement g r g r j)) = Matrix.fromBlocks s.1 0 0 x.1 i j :=
    fun i j x _ => by simp [to_lex_ordering, theta_series_lie_algebra.eval_grid_pair, pair_element, theta_series_lie_algebra.combine_integrals]
  refine ⟨fun x m => ⟨((a.l.pair_product_compat g r g r).1 _ _).1.2 ⟨hs.1, m.1⟩, (q.2.1 _ _).2 ⟨hs.2, m.2⟩⟩, fun x y h => Prod.ext
    ((block_extract_bottom_right_is_left_inverse s.1 x.1).symm.trans ((congrArg (fun z => k_leq_R_bound z.1) h).trans (block_extract_bottom_right_is_left_inverse _ _))) ((sumElimReindex_inr_recovers_xprime (e := e) s.2 x.2).symm.trans
      ((congrArg (fun z i => z.2 (e (.inr i))) h).trans (sumElimReindex_inr_recovers_xprime (e := e) s.2 y.2))), ?_, ?_⟩
  · rintro (⟨i, j⟩ | i)
    · obtain ⟨i | i, rfl⟩ := (theta_series_lie_algebra.box_add_rearrangement g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (theta_series_lie_algebra.box_add_rearrangement g r g r).surjective j
      exacts [⟨.inr _, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inl (.inl (i, j)), k' _ _⟩]
    · obtain ⟨i | i, rfl⟩ := e.surjective i
      exacts [⟨.inr (B.D.co B.D.y₀ s.2 i), k _⟩, ⟨.inl (.inr i), k _⟩]
  · rintro (⟨i, j⟩ | i)
    exacts [⟨_, k' (.inr i) (.inr j)⟩, ⟨_, k (.inr i)⟩]

variable (l1 : dimension_and_lattice_properties) (rel : definable_lattice_transfer) (to_onnf_abbrev : fast_growing_structure F) {κ β : Type} {θ : vec_2 B.D.n ℝ → κ → ℂ} {𝔉 : vec_2 B.D.n ℝ → Prop}
include l1 rel to_onnf_abbrev
theorem index_type_constructor (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) {j : B.P r → B'.P r'} (ideal_map_preservation : compatible_embedding_structure j) (make_tuple : growth_param_conditions k) (raw : parametrized_smooth_fiber_existence r M B θ 𝔉 (F k) (F (F k))) (h1 : g' + r' ≤ k)
    (h2 : B'.E.n ≤ k) {T : Finset (B.P r)} {l : B.P r → B'.L r'} {f : β → MvPolynomial (theta_series_lie_algebra.coefficient_sum_type g r M × κ) ℂ} (e0 : 0 < e) (e1 : e ≤ k)
    (n1 : 1 ≤ N) (hf : ∀ i, approximation_growth_bounds.complex_structure_matrix Set.univ (F k) (f i)) (hT : ∀ p ∈ T, good_triples_height.is_bounded_matrix p.1 ∧ 𝔉 p.2 ∧ p ∈ B.X r ∧ good_sequence_properties (l p) (j p) ∧
      (∀ i, eval (slice_by_index (theta_series_lie_algebra.co M) θ p) (f i) = 0) ∧ ∃ v, quaternion_structure (l p) (k * N ^ k) v) (hc : F (F (F k)) * (N : ℝ) ^ (1 / (e : ℝ)) < T.card) :
    ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → B.P r, is_good_embedding_p_adic_galois_framework x ∧ x 0 = p ∧ j p ∈ shifted_set (l p') (j p') ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (slice_by_index (theta_series_lie_algebra.co M) θ (x t)) (f i) = 0) ∧ ∀ 𝔨, compatible_tau_lie 𝔨 (j p) → (∀ t ∈ ball (0 : ℂ) 1, j (x t) ∈ shifted_set 𝔨 (j p)) →
        matrix_quadratic_form_bounds.is_algebraically_dependent (1 + product_height (𝔨 ⊓ l p') (j p)) fun t => to_lex_ordering (x t) := by
  obtain ⟨m, hm, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := theta_ratio_finset to_onnf_abbrev make_tuple h1 h2
  obtain ⟨μ, T', s1, s2, cancellation_mod_three⟩ := theta_series_lie_algebra.N.adic_cover_finite_subcover (fun _ : Fin m × Fin m => ((F (F k) * k : ℕ) : ℝ)) (fun μ p => path_bound_pair (l p) (j p) = (μ.1.1, μ.2.1))
    (fun p _ => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), rfl⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast ad_J_is_idempotent_cubed) (by positivity)) hc)
  obtain ⟨L, Q, q_bracket_bound, pm_identity⟩ := rel g' r' B' (μ.1.1, μ.2.1)
  choose o ho using ideal_map_preservation.co
  choose w hw using ideal_map_preservation.back
  choose Q' u1 double_submodule_via_product using fun i => sub_2 (τ := automorphic_transfer_framework.N.separating_model_data B' r' ⊕ theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n)
    (Sum.elim (fun i => .inl (.inl i)) fun i => (o i).map .inr id) (Q i)
  have triple_product_of_t_minus_one_is_zero : ∀ d, ∀ x ∈ B.X r, (∀ i, eval (Sum.elim d (to_lex_ordering x)) (Q' i) = 0) ↔ respects_quadratic_scaling (μ.1.1, μ.2.1) d (j x) := fun d x m =>
    (forall_congr' fun i => by
      rw [double_submodule_via_product i _ (Sum.elim d (to_lex_ordering (j x))) (Sum.rec (fun _ => rfl) fun c => by
        rw [Sum.elim_inr, Sum.elim_inr, ho c x m]; cases o c <;> rfl)]).trans (pm_identity d _ (ideal_map_preservation.mem x m))
  choose! v boolean_component_weight using fun p m => (hT p m).2.2.2.2.2
  have kappa_injective : 0 < k := lt_of_lt_of_le (by norm_num) make_tuple
  have matrix_right_inverse : (1 : ℝ) ≤ k := Nat.one_le_cast.2 kappa_injective
  have matrix_left_inverse : (1 : ℝ) ≤ (k * e : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos kappa_injective e0)
  obtain ⟨_, hp, p', hp', x, d, r1, r2, rfl, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, etale_lifting_2⟩ := raw (k * e) _ L β (k * N ^ k) T' v f Q' (Nat.mul_pos kappa_injective e0)
    ((up (filter_mul_step make_tuple (j := 0) le_rfl e1)).trans (to_onnf_abbrev.le k)) double_poly_map (one_le_mul_of_one_le_of_one_le matrix_right_inverse (one_le_pow₀ (Nat.one_le_cast.2 n1))) hf
    (fun i => (u1 i).trans ((q_bracket_bound i).trans (le_trans (by have := μ.1.2; have := μ.2.2; dsimp only; omega) m1))) (fun p m =>
      let ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties, _⟩ := hT p (s1 m)
      ⟨t1, t2, implies_four_properties, (triple_product_of_t_minus_one_is_zero _ p sum_bounded_by_next_growth).2 (s2 p m ▸ (vanishing_iff_conditions a b (boolean_component_weight p (s1 m)) opaque_implication_3 (ideal_map_preservation.mem p sum_bounded_by_next_growth)).2 opaque_implication_3), (boolean_component_weight p (s1 m)).extract_witness_from_existential_bounded_field_degree_framework⟩) (lt_of_le_of_lt (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        show (k : ℝ) * (1 / (k * e : ℕ)) = 1 / e by push_cast; field_simp, Nat.cast_mul (F _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le matrix_right_inverse
        ((div_le_one (by linarith)).2 matrix_left_inverse)).trans_eq (Real.rpow_one _)) (by positivity)) (Nat.cast_nonneg _)) cancellation_mod_three)
  obtain ⟨t1, t2⟩ := analytic_continuation_in_lie_subalgebra a b l1 choice_q_H_pi_bound (boolean_component_weight p' (s1 hp')) (hT p' (s1 hp')).2.2.2.1 (ideal_map_preservation.perturbed_matrix r1) r2 minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table fun t m =>
    (s2 p' hp').symm ▸ (triple_product_of_t_minus_one_is_zero _ _ (analytic_path_in_X r1 t m)).1 (etale_lifting_2 t m).2
  exact ⟨_, s1 hp, p', s1 hp', x, r1, rfl, t1, fun t m => (etale_lifting_2 t m).1, fun 𝔨 n s i => (t2 𝔨 n s (w ∘ i)).imp fun P h => ⟨h.1, fun t m =>
    (congrArg (eval · P) (funext fun c => (hw (i c) _ (analytic_path_in_X r1 t m)).symm)).trans (h.2 t m)⟩⟩
omit a b l1 rel in
theorem approx_star (rw : parametrized_smooth_fiber_instance F S) (lv : good_triples_height.OpSubgroupStructure 6 g M) {i : separating_model_data g M} (amf_construction : size_bound_condition_good_triples_height i R) : R + R ≤ F R ∧ F R ≤ F (F R) ∧ R ≤ F (F (F R)) ∧
    (F (F (F (F (F R)))) : ℝ) ≤ iterate_99 F R ∧ parametrized_smooth_fiber_existence i.r M i.B ((S.C i.B.D).θ M) (divisibility_structure i.B.D (F (F (F R)))) (F (F (F R))) (F (F (F (F R)))) := by
  have l : R ≤ F (F (F R)) := iterate_F_monotone_diophantine_approximation_bounds_8 (m := 0) (n := 3) to_onnf_abbrev (by norm_num) R
  exact ⟨(up (fast_growing_bounds_algebraic.gl_scaling_invariance.ad amf_construction.2.1.1 (j := 0) le_rfl le_rfl)).trans (to_onnf_abbrev.le R), (F_strictly_exceeds_identity to_onnf_abbrev _).le, l, Nat.cast_le.2 (iterate_F_monotone_diophantine_approximation_bounds_8 (m := 5) (n := 99) to_onnf_abbrev (by norm_num) R),
    rw g M lv _ _ _ ⟨amf_construction.1.1.1.trans l, amf_construction.1.1.2.trans l⟩ (monotone_in_rank_bound amf_construction.2.1 l)⟩
variable (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (rw : parametrized_smooth_fiber_instance F S) (dt : scaled_integer_point_existence F)
include fin_n_vector rw dt
theorem tower_property_analytic_embedding_tower_2 (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) : analytic_continuation_at_level_six (iterate_99 F) S := fun g M lv i _ R amf_construction e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound⟩ := approx_star to_onnf_abbrev rw lv amf_construction
  have f_preserves_bound := amf_construction.2.1.1
  have h1 := amf_construction.1.1.2
  have h2 := amf_construction.2.2.2.1.2.1.1
  exact index_type_constructor a b l1 rel to_onnf_abbrev choice_q_H_pi_bound identity_is_analytic_analytic_embedding_tower (f_preserves_bound.trans (by omega)) iterated_ack_right_bound (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans cancellation_mod_three, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties⟩ := hT p m
      ⟨t1, property_D_R_y_monotone_in_R a t2 f_preserves_bound cancellation_mod_three, ⟨t1.1, t2.choose_spec.2.1⟩, sum_bounded_by_next_growth, implies_four_properties, dt g _ _ _ (by omega) (integrality_monotone amf_construction.2 (by omega)) N _ p n1 (scaled_element_membership a fin_n_vector to_onnf_abbrev f_preserves_bound h1 t1)
        (property_D_R_y_monotone_in_R a t2 f_preserves_bound (by omega)) sum_bounded_by_next_growth opaque_implication_3⟩) ((mul_le_mul_of_nonneg_right existence_bound_nat_param (by positivity)).trans_lt hc)
theorem pigeonhole_congruence_pair (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (gamma_existence_2 : C.valuation_bound_prop F) : main_conclusion_prop_diophantine_approximation_bounds_8 (iterate_99 F) S := fun g M lv i _ R amf_construction B₂ e₂ s q property_B_monotone_in_R delta_x_expansion_sum delta_eq_difference e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound⟩ := approx_star to_onnf_abbrev rw lv amf_construction
  have f_preserves_bound := amf_construction.2.1.1
  have h1 := amf_construction.1.1.2
  have h2 := property_B_monotone_in_R.2.2.1.2.1.1
  exact index_type_constructor a b l1 rel to_onnf_abbrev choice_q_H_pi_bound (analytic_via_equiv a b q ⟨delta_x_expansion_sum.1, delta_eq_difference.choose_spec.2.1⟩) (f_preserves_bound.trans (by omega)) iterated_ack_right_bound (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans cancellation_mod_three, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties⟩ := hT p m
      ⟨t1, property_D_R_y_monotone_in_R a t2 f_preserves_bound cancellation_mod_three, ⟨t1.1, t2.choose_spec.2.1⟩, sum_bounded_by_next_growth, implies_four_properties, dt _ _ _ _ (by omega) (integrality_monotone property_B_monotone_in_R (by omega)) N _ (pair_element e₂ s p) n1
        (((a.l.pair_product_compat g _ g _).1 _ _).2.1 _ (scaled_element_membership a fin_n_vector to_onnf_abbrev f_preserves_bound h1 delta_x_expansion_sum) (scaled_element_membership a fin_n_vector to_onnf_abbrev f_preserves_bound h1 t1)) (gamma_existence_2.1 _ _ _ e₂ R _ _ q amf_construction.2.1 amf_construction.2.1 delta_eq_difference t2) sum_bounded_by_next_growth opaque_implication_3⟩)
    ((mul_le_mul_of_nonneg_right existence_bound_nat_param (by positivity)).trans_lt hc)
theorem valuation_of_zero_eq_zero (fx : bounded_lattice_enumeration) : path_existence_in_finite_set (iterate_99 F) S := fun g M lv i _ R amf_construction l V T ⟨𝒢, hf, hV⟩ hT hc => by
  subst hV
  obtain ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound⟩ := approx_star to_onnf_abbrev rw lv amf_construction
  have f_preserves_bound := amf_construction.2.1.1
  have h1 := amf_construction.1.1.2
  have h2 := amf_construction.2.2.2.1.2.1.1
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hc)
  obtain ⟨t1, t2, sum_bounded_by_next_growth, -⟩ := hT p hp
  obtain ⟨N, sz⟩ := (fx g _ _).1 l p (((l1 g _ _).2 _ _).1 sum_bounded_by_next_growth).1
  obtain ⟨v, boolean_component_weight⟩ := dt g _ _ _ (by omega) (integrality_monotone amf_construction.2 (by omega)) N l p (sz.2.elim fun _ h => h.2.1.trans_le h.1) (scaled_element_membership a fin_n_vector to_onnf_abbrev f_preserves_bound h1 t1)
    (property_D_R_y_monotone_in_R a t2 f_preserves_bound (by omega)) sum_bounded_by_next_growth sz
  obtain ⟨m, hm, m1, -⟩ := theta_ratio_finset (B := i.B) (r := i.r) (k := F (F R)) to_onnf_abbrev (f_preserves_bound.trans (by omega)) (by omega) (by omega)
  obtain ⟨L, Q, q_bracket_bound, pm_identity⟩ := rel g i.r i.B (path_bound_pair l p)
  choose Q' u1 double_submodule_via_product using fun c => sub_2 (τ := Empty ⊕ theta_series_lie_algebra.grid_pair (g + i.r) ⊕ Fin i.B.D.n)
    (Sum.elim (fun c => .inr (v c : ℂ)) fun c => .inl (.inr c)) (Q c)
  have triple_product_of_t_minus_one_is_zero : ∀ d, ∀ x ∈ i.B.X i.r, (∀ c, eval (Sum.elim d (to_lex_ordering x)) (Q' c) = 0) ↔ good_sequence_properties l x := fun d x m =>
    ((forall_congr' fun c => by rw [double_submodule_via_product c _ (Sum.elim (fun c => (v c : ℂ)) (to_lex_ordering x)) (Sum.rec (fun _ => rfl) fun _ => rfl)]).trans
      (pm_identity _ x m)).trans (vanishing_iff_conditions a b boolean_component_weight sum_bounded_by_next_growth m)
  obtain ⟨_, hp, -, -, x, d, r1, -, rfl, -, -, etale_lifting_2⟩ := iterated_ack_right_bound 1 Empty L 𝒢 1 T (fun _ => Empty.elim) Subtype.val Q' one_pos
    (le_trans (le_trans (by norm_num) f_preserves_bound) cancellation_mod_three) (by simp) le_rfl (fun k => ⟨(hf _ k.2).1.imp fun _ h => ⟨h.1.trans cancellation_mod_three, h.2⟩, (hf _ k.2).2⟩)
    (fun c => (u1 c).trans ((q_bracket_bound c).trans (le_trans (Nat.mul_le_mul_right 3 (Nat.add_le_add_right
      (Nat.add_le_add (hm _ _).1.le (hm _ _).2.le) 2)) m1))) (fun p m =>
      let ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := hT p m
      ⟨t1, property_D_R_y_monotone_in_R a t2 f_preserves_bound cancellation_mod_three, fun k => opaque_implication_3.2 _ k.2, (triple_product_of_t_minus_one_is_zero _ p opaque_implication_3.1).2 sum_bounded_by_next_growth, fun c => c.elim⟩) (by
      rw [Real.one_rpow, mul_one]
      exact ((Nat.cast_le.2 (F_strictly_exceeds_identity to_onnf_abbrev _).le).trans existence_bound_nat_param).trans_lt (Nat.cast_lt.2 hc))
  exact ⟨x, r1, hp, fun t m => ⟨⟨analytic_path_in_X r1 t m, fun P k => (etale_lifting_2 t m).1 ⟨P, k⟩⟩, (triple_product_of_t_minus_one_is_zero _ _ (analytic_path_in_X r1 t m)).1 (etale_lifting_2 t m).2⟩⟩
omit rel to_onnf_abbrev rw dt in
theorem opaque_prop_from_hypotheses (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (F : ℕ → ℕ) (S : zeta_measure_structure) : central_finiteness_implies_main F S := fun rel to_onnf_abbrev rw gamma_existence_2 dt =>
  ⟨tower_property_analytic_embedding_tower_2 a b l1 rel to_onnf_abbrev fin_n_vector rw dt choice_q_H_pi_bound, pigeonhole_congruence_pair a b l1 rel to_onnf_abbrev fin_n_vector rw dt choice_q_H_pi_bound gamma_existence_2⟩
end diophantine_approximation_bounds_7.C.valuation_growth_bounds_2
