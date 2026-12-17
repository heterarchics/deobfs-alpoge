import Proofs.approximation_data_algebra
import Proofs.analytic_chart_zero_product
import Proofs.bounded_function_subalgebra
import Proofs.theta_series_fiber

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main.shift_le_x
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic analytic_diophantine_approximation Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {r r' s b b' M : ℕ} {ζ : V s}

def fiber_norm_scaling (i : Fin r) (x : V r) : V r := (x i)⁻¹ • x
theorem normalize_at_index_i_th_coord_is_one {i : Fin r} {x : V r} (h : x i ≠ 0) : fiber_norm_scaling i x i = 1 := inv_mul_cancel₀ h
theorem normalize_at_index_respects_proportionality {i : Fin r} {x x' : V r} (h : valid_params_probabilistic_independence_bounds x x') : fiber_norm_scaling i x' = fiber_norm_scaling i x ∧ (x i ≠ 0 → x' i ≠ 0) := by
  obtain ⟨t, t0, rfl⟩ := h
  exact ⟨by rw [fiber_norm_scaling, fiber_norm_scaling, smul_smul, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev, inv_mul_cancel_right₀ t0], mul_ne_zero t0⟩
theorem relation_construction {i : Fin r} {x : V r} {t : ℂ} (h : (t • x) i = 1) : fiber_norm_scaling i x = t • x ∧ x i ≠ 0 :=
  ⟨congrArg (· • x) (eq_inv_of_mul_eq_one_left h).symm, right_ne_zero_of_mul_eq_one h⟩
theorem normalize_at_index_analytic_continuity (product_height : group_action_analytic_solution.m_property) (c : group_action_analytic_solution.chart_data_structure D) {θ : vec_2 D.n ℝ → V r} (m : ∀ l, (θ · l) ∈ D.tempered_analytic_functions) {y} (u : y ∈ D.X) {i} (h : θ y i ≠ 0) :
    (∀ᶠ v in 𝓝 (c.cd y), θ (c.pt v) i ≠ 0) ∧ ∀ l, AnalyticAt ℂ (fun v => fiber_norm_scaling i (θ (c.pt v)) l) (c.cd y) := by
  have a := fun l => ((product_height D c).choose_spec.2.2.2 _).1 (m l).1 _ (c.bij.2 y u).1
  rw [← (c.bij.2 y u).2.1] at h
  exact ⟨(a i).continuousAt.eventually_ne h, fun l => ((a i).inv h).mul (a l)⟩
theorem bound_by_product {x w : ℝ} {c : ℕ} (l : c ≤ b) (bound_iterated : 1 ≤ b) (x0 : 0 ≤ x) (h : w ≤ c * (1 + x)) : w ≤ nat_poly_bound_growth_bound_predicates b x :=
  have : (1 : ℝ) ≤ b := Nat.one_le_cast.2 bound_iterated
  (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity))).trans (le_self_pow₀ (by nlinarith) (by omega))

variable (θ : vec_2 D.n ℝ → V r) (θ' : vec_2 D.n ℝ → V r') (i : Fin r) (i' : Fin r') (h : Fin 2 → MvPolynomial (Fin r) ℂ)
def main_hypotheses_bundle_automorphic_transfer_framework_2 : Set (vec_2 D.n ℝ) := {y ∈ D.X | θ y i ≠ 0 ∧ θ' y i' ≠ 0 ∧ ∀ m, eval (fiber_norm_scaling i (θ y)) (h m) ≠ 0}
def ψ (y : vec_2 D.n ℝ) : V (2 + (r + r')) :=
  Fin.append (fun m => (eval (fiber_norm_scaling i (θ y)) (h m))⁻¹) (Fin.append (fiber_norm_scaling i (θ y)) (fiber_norm_scaling i' (θ' y)))
variable {θ θ' i i' h}
theorem combined_map_first_component (y m) : ψ θ θ' i i' h y (Fin.castAdd _ m) = (eval (fiber_norm_scaling i (θ y)) (h m))⁻¹ := Fin.append_left ..
theorem combined_map_second_block (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 l) = Fin.append (fiber_norm_scaling i (θ y)) (fiber_norm_scaling i' (θ' y)) l := Fin.append_right _ _ l
theorem combined_map_normalized_theta_component (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.castAdd _ l)) = fiber_norm_scaling i (θ y) l := (Fin.append_right ..).trans (Fin.append_left ..)
theorem psi_natAdd_succ_eq (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.natAdd _ l)) = fiber_norm_scaling i' (θ' y) l := (Fin.append_right ..).trans (Fin.append_right ..)

theorem ac (product_height : group_action_analytic_solution.m_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (c : group_action_analytic_solution.chart_data_structure D) {𝒯 hl_bound} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' hl_bound) (block_matrix_type : 3 ∣ M) (l : 2 + (r + r') ≤ b')
    (l' : b + 1 + 1 + 1 ≤ b') (z : ∀ m, is_algebraic_relation ζ (b + 1) (h m)) (g : evaluation_dense_subset ζ b {p | ∃ u u', pair_in_scaled_fiber_product D.X θ θ' (u, u') ∧ p = Fin.append u u'})
    (n : ∀ y ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 θ θ' i i' h, ∃ γ ∈ D.tag_of M, ‖multiplicative_action_instance γ y‖ ≤ nat_poly_bound_growth_bound_predicates b' ‖ψ θ θ' i i' h y‖) : local_chart_independence_structure D M θ' ζ b' (main_hypotheses_bundle_automorphic_transfer_framework_2 θ θ' i i' h) (ψ θ θ' i i' h) := by
  refine ⟨⟨l, fun y ⟨u, v, v', w⟩ => ?_⟩, fun γ a y ⟨u, v, v', w⟩ => ?_, ⟨fun k => Fin.natAdd 2 (Fin.natAdd _ k), fun y u =>
    ⟨_, u.2.2.1, fun k => by rw [psi_natAdd_succ_eq]; exact (mul_inv_cancel_left₀ u.2.2.1 _).symm⟩⟩, fun y ⟨u, v, v', w⟩ p e => ?_, n⟩
  · obtain ⟨a1, a2⟩ := normalize_at_index_analytic_continuity product_height c B.jet_implies u v
    obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := normalize_at_index_analytic_continuity product_height c B'.jet_implies u v'
    have ackermann_bound_by_A : ∀ m, AnalyticAt ℂ (fun x => eval (fiber_norm_scaling i (θ (c.pt x))) (h m)) (c.cd y) := fun m => .aeval_mvPolynomial a2 _
    rw [← (c.bij.2 y u).2.1] at w
    refine ⟨u, Eventually.and self_mem_nhdsWithin ((galois_descent_framework.Ab.eigenvalue_iff_charpoly_root c u).2 (a1.and (a3.and (eventually_all.2 fun m =>
      (ackermann_bound_by_A m).continuousAt.eventually_ne (w m))))), fun k => (galois_descent_framework.Ab.analyticity_chart_equivalence c u).2 ?_⟩
    refine Fin.addCases (fun m => ?_) (Fin.addCases (fun k => ?_) fun k => ?_) k
    · simp only [combined_map_first_component]; exact (ackermann_bound_by_A m).inv (w m)
    · simp only [combined_map_normalized_theta_component]; exact a2 k
    · simp only [psi_natAdd_succ_eq]; exact a_le_t_minus_invR_times_J_with_Q k
  · have m : multiplicative_action_instance γ y ∈ D.X := (((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩
    obtain ⟨e, f⟩ := normalize_at_index_respects_proportionality (i := i) ((B.sep y u _ m).2 ⟨γ, transfer_structure_congruence.set_antitone_in_M block_matrix_type a, rfl⟩)
    obtain ⟨e', f'⟩ := normalize_at_index_respects_proportionality (i := i') ((B'.sep y u _ m).2 ⟨γ, a, rfl⟩)
    exact ⟨⟨m, f v, f' v', e ▸ w⟩, by rw [ψ, ψ, e, e']⟩
  have k : ∀ j P, is_algebraic_relation ζ (b + 1) P → ψ θ θ' i i' h y j * eval (ψ θ θ' i i' h y) P = 1 → p j * eval p P = 1 := fun j P a => by
    simpa only [map_sub, map_mul, eval_X, map_one, sub_eq_zero] using (e _ (approx_le_mono_zeta (approx_add_approximation_data_main (approx_mul_X j a) pow_eq_one_implies_eq_one) l')).1
  have matrix_right_inverse : ∀ j, ψ θ θ' i i' h y j = 1 → p j = 1 := fun j => by
    simpa only [map_one, mul_one] using k j 1 (approx_le_mono_zeta pow_eq_one_implies_eq_one (by omega))
  obtain ⟨_, _, ⟨x, m, t, t', -, -, ⟨⟩⟩, q⟩ := g (ψ θ θ' i i' h y ∘ Fin.natAdd 2)
    ⟨_, _, ⟨y, u, _, _, inv_ne_zero v, inv_ne_zero v', rfl⟩, _root_.funext (combined_map_second_block y)⟩ (p ∘ Fin.natAdd 2) fun Q a => by
      simpa only [eval_rename] using e _ (approx_le_mono_zeta (approx_rename (Fin.natAdd_injective _ 2) a) (by omega))
  have q_bracket_bound : ∀ j, p (Fin.natAdd 2 (Fin.castAdd _ j)) = (t • θ x) j := fun j => (congrFun q _).trans (Fin.append_left ..)
  have pm_identity : ∀ j, p (Fin.natAdd 2 (Fin.natAdd _ j)) = (t' • θ' x) j := fun j => (congrFun q _).trans (Fin.append_right ..)
  obtain ⟨e1, f1⟩ := relation_construction ((q_bracket_bound i).symm.trans (matrix_right_inverse _ ((combined_map_normalized_theta_component y i).trans (normalize_at_index_i_th_coord_is_one v))))
  obtain ⟨e2, f2⟩ := relation_construction ((pm_identity i').symm.trans (matrix_right_inverse _ ((psi_natAdd_succ_eq y i').trans (normalize_at_index_i_th_coord_is_one v'))))
  have matrix_left_inverse : ∀ j, p (Fin.castAdd _ j) * eval (fiber_norm_scaling i (θ x)) (h j) = 1 := fun j => by
    have := k (Fin.castAdd _ j) _ (approx_rename (f := fun l => Fin.natAdd 2 (Fin.castAdd r' l))
      ((Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective r r')) (z j))
    rw [eval_rename, eval_rename, show p ∘ _ = _ from _root_.funext q_bracket_bound, show ψ θ θ' i i' h y ∘ _ = _ from _root_.funext (combined_map_normalized_theta_component y), combined_map_first_component, ← e1] at this
    exact this (inv_mul_cancel₀ (w j))
  refine ⟨x, ⟨m, f1, f2, fun j => right_ne_zero_of_mul_eq_one (matrix_left_inverse j)⟩, _root_.funext (Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) fun j => ?_))⟩
  · rw [combined_map_first_component]; exact (eq_inv_of_mul_eq_one_left (matrix_left_inverse j)).symm
  · rw [combined_map_normalized_theta_component, q_bracket_bound, e1]
  · rw [psi_natAdd_succ_eq, pm_identity, e2]

theorem p_adic_norm_formula {y} (u : y ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 θ θ' i i' h) : ‖fiber_norm_scaling i (θ y)‖ ≤ ‖ψ θ θ' i i' h y‖ ∧ 1 ≤ ‖fiber_norm_scaling i (θ y)‖ :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => combined_map_normalized_theta_component (θ' := θ') (i' := i') (h := h) y l ▸ norm_le_pi_norm _ _,
    (norm_one.symm.trans (congrArg _ (normalize_at_index_i_th_coord_is_one u.2.1).symm)).trans_le (norm_le_pi_norm _ i)⟩
theorem exp_lower_bound_H {y 𝒯} {T : Finset (Fin r)} (m : T ∈ 𝒯) (l : r ≤ b) (e : h 1 = ∏ l ∈ T, X l) (u : y ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 θ θ' i i' h) :
    Real.exp (-((b + 1 : ℕ) * ‖ψ θ θ' i i' h y‖)) ≤ H.product_norm_ratio_sum D θ 𝒯 y := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun T => ∏ l ∈ T, ‖θ y l‖ / ‖θ y‖) (fun _ _ => by positivity) m)
  obtain ⟨n1, shift_two⟩ := p_adic_norm_formula u
  have degree_triple := (combined_map_first_component y 1).symm ▸ norm_le_pi_norm (ψ θ θ' i i' h y) (Fin.castAdd _ 1)
  have square_cubic_bound := norm_pos_iff.2 (u.2.2.2 1)
  have q : ∀ l, ‖θ y l‖ / ‖θ y‖ = ‖fiber_norm_scaling i (θ y) l‖ / ‖fiber_norm_scaling i (θ y)‖ := fun l => by
    rw [fiber_norm_scaling, Pi.smul_apply, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 (inv_ne_zero u.2.1))]
  simp only [combined_map_first_component, e, map_prod, eval_X, norm_inv, norm_prod] at degree_triple square_cubic_bound
  simp only [q, Finset.prod_div_distrib, Finset.prod_const]
  generalize ‖ψ θ θ' i i' h y‖ = x at *
  have x1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, Real.exp_nat_mul, pow_succ', mul_inv, div_eq_mul_inv]
  exact mul_le_mul (inv_le_of_inv_le₀ square_cubic_bound (degree_triple.trans x1)) (inv_anti₀ (by positivity) ((pow_le_pow_right₀ shift_two
    ((Finset.card_le_univ T).trans ((Fintype.card_fin r).trans_le l))).trans (pow_le_pow_left₀ (norm_nonneg _) (n1.trans x1) b)))
    (by positivity) square_cubic_bound.le

theorem gcd_variant_eq_1 (product_height : group_action_analytic_solution.m_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (wz : transfer_structure_congruence.nonvanishing_jacobian_condition) (fr : analytic_torsor_property) (block_extract_lower_right : rank_preserving_integrality) : main_approximation_implication_approximation_data_main := by
  rintro D C K M s ζ b b' ⟨⟨B, submatrix_2, ⟨M0, block_matrix_type, -⟩, r1, r2, rho_commutes_with_smul⟩, ⟨k, matrix_right_inverse, wt, t, Q, t1, hQ⟩, ⟨nu, weight_div_mul_left⟩, co, to_onnf_abbrev⟩ l
  classical
  have general_block_matrix := (C.base 3 three_pos dvd_rfl).1
  have measurable_bounded_measurable_bounded_integrals := (C.base M M0 block_matrix_type).1
  have c : ∀ {a j}, a ≤ 65536 → a ≤ A j b := gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B
  have bound_iterated : 1 ≤ b := le_trans (by decide) B
  have t0 : t ≠ 0 := by rintro rfl; norm_num at t1
  have height_bound_implications : K.N ≤ b := le_trans (by simpa using LinearMap.finrank_le_finrank_of_injective (f := K.B.mulVecLin) K.op.2.2.2.1) submatrix_2.1
  have W : ∀ J, ∀ y ∈ D.X, C.θ 3 y (J 0) ≠ 0 → composed_polynomial_evaluation K.tochart_data_structure (C.θ 3) k y J =
      t * (C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) * eval (fiber_norm_scaling (J 0) (C.θ 3 y)) (Q J)) := fun J y u v => by
    rw [← theta_series_lie_algebra.hom_preserves_smul (hQ J).1, fiber_norm_scaling, smul_inv_smul₀ v, (hQ J).2.2 y u]
  refine ⟨(Finset.univ ×ˢ C.𝒯 3 ×ˢ Finset.univ).image fun a : (Fin (K.N + 1) → _) × _ => main_hypotheses_bundle_automorphic_transfer_framework_2 (C.θ 3) (C.θ M) (a.1 0) a.2.2 ![Q a.1, ∏ l ∈ a.2.1, X l],
    Finset.card_image_le.trans (le_trans ?_ l), fun y u => ?_, Finset.forall_mem_image.2 fun ⟨J, T, i⟩ m => ?_⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1) (gl_scaling_invariance.ad (j := 0) B height_bound_implications bound_iterated)) (gl_scaling_invariance.filter_mul_step B ((Finset.card_le_univ _).trans (by
      rw [Fintype.card_finset, Fintype.card_fin]; exact gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) B (c (by decide)) r1)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r2))
  · obtain ⟨I, w⟩ := (wz D 3 _ _ _ three_pos dvd_rfl general_block_matrix K.tochart_data_structure y u).2
    obtain ⟨j, v⟩ := not_forall.1 fun a => w (det_eq_zero_of_column_eq_zero 0 a)
    obtain ⟨T, m, x⟩ := general_block_matrix.model.Z_F_family y u
    obtain ⟨i, i0⟩ := Function.ne_iff.1 (measurable_bounded_measurable_bounded_integrals.model.ne y u)
    have v : C.θ 3 y ((I ∘ Equiv.swap 0 j) 0) ≠ 0 := by rwa [Function.comp, Equiv.swap_apply_left]
    refine ⟨_, Finset.mem_image_of_mem _ (a := (I ∘ Equiv.swap 0 j, T, i)) (by simpa using m), u, v, i0, Fin.forall_fin_two.2 ⟨fun a => ?_, ?_⟩⟩
    · refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) w ((det_permute (Equiv.swap 0 j) _).symm.trans
        (eq_zero_of_pow_eq_zero ((W _ y u v).trans ?_)))
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ a)
    · change eval _ (∏ l ∈ T, X l) ≠ 0
      simp only [map_prod, eval_X]
      exact Finset.prod_ne_zero_iff.2 fun l a => mul_ne_zero (inv_ne_zero v) (Finset.prod_ne_zero_iff.1 x l a)
  replace m := (Finset.mem_product.1 (Finset.mem_product.1 m).2).1
  have a := ac (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) product_height lv K.tochart_data_structure general_block_matrix measurable_bounded_measurable_bounded_integrals block_matrix_type
    ((gl_scaling_invariance.ad B (c (by decide)) (gl_scaling_invariance.ad B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r2))).trans l) ((gl_scaling_invariance.ad (b := 3) B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (c (by decide))).trans l)
    (Fin.forall_fin_two.2 ⟨approx_le_mono_zeta (hQ J).2.1 b.le_succ, approx_le_mono_zeta (approx_product_X T) (Nat.succ_le_succ
      ((Finset.card_le_univ T).trans ((Fintype.card_fin _).trans_le r1)))⟩) to_onnf_abbrev fun y u => by
    obtain ⟨γ, g1, g2⟩ := weight_div_mul_left y u.1 _ (by positivity) (exp_lower_bound_H m r1 rfl u)
    obtain ⟨τ, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := co γ g1
    refine ⟨_, analytic_zeta_polynomial_dependence_result, bound_by_product ((gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer submatrix_2.1) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.ad (j := 0) (a := b) B le_rfl bound_iterated))).trans l)
      ((c (by decide)).trans l) (norm_nonneg _) ?_⟩
    rw [bounded_lattice_approximation.action_composition_group_action_height_bounds_2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, mul_assoc]
    refine (norm_bound_compatibility_map (inv_N_mem_subring_gen eta2_over_eta3_cubed) _).trans ?_
    gcongr
    refine g2.trans ?_
    rw [mul_add ((b + 1 : ℕ) : ℝ), mul_one]
    gcongr
    exact_mod_cast b.succ_pos
  obtain ⟨-, q, G, G', S₀, S₁, f⟩ := fr D K 3 b k _ (C.θ 3) J B submatrix_2 rho_commutes_with_smul wt.1 matrix_right_inverse r1
    (fun i => by simpa only [mul_one] using (wt.2 1 (C.θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩)
    (fun j f => (wt.2 j f).1) nu
  refine ⟨_, q, _, G, G', S₀, S₁, a, block_extract_lower_right D 3 M _ _ _ q _ _ _ _ G G' S₀ S₁
    (Fin.cons (MvPolynomial.C t⁻¹ * X (Fin.castAdd _ 0)) fun l => X (Fin.natAdd 2 (Fin.castAdd _ l))) (gl_scaling_invariance.tower_one_lower_bound B) block_matrix_type
    (by exact fun y u => ⟨u.1, u.2.1, ne_zero_pow wt.1.ne' ((W J y u.1 u.2.1).trans_ne
      (mul_ne_zero t0 (mul_ne_zero (pow_ne_zero _ u.2.1) (u.2.2.2 0))))⟩) f
    (Fin.cases ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; exact c (by decide)))
      fun l => (totalDegree_X _).trans_le (c (by decide))) (fun y u => ?_) b' (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)).trans l))⟩
  have e0 : C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) / composed_polynomial_evaluation K.tochart_data_structure (C.θ 3) k y J =
      t⁻¹ * ψ (C.θ 3) (C.θ M) (J 0) i ![Q J, ∏ l ∈ T, X l] y (Fin.castAdd _ 0) := by
    rw [W J y u.1 u.2.1, combined_map_first_component, mul_left_comm, div_mul_cancel_left₀ (pow_ne_zero _ u.2.1), mul_inv]; rfl
  have e1 := fun l => (div_eq_inv_mul (C.θ 3 y l) _).trans (combined_map_normalized_theta_component (θ' := C.θ M) (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) y l).symm
  have p : (1 : ℝ) ≤ b := Nat.one_le_cast.2 bound_iterated
  refine ⟨u.1, (a.op.2 y u).2.2, Fin.cases (e0.trans (by simp)) fun l => (e1 l).trans (eval_X _).symm,
    bound_by_product (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (c (by decide)) (by positivity) (le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (Fin.cases ?_ fun l => ?_)) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg y)).trans
        (le_add_of_nonneg_left zero_le_one)) b.cast_nonneg))⟩
  · refine (congrArg _ e0).trans_le ((norm_mul _ _).trans_le (mul_le_mul ?_ (norm_le_pi_norm _ _) (norm_nonneg _) b.cast_nonneg))
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 t0)).2 t1
  · exact (congrArg _ (e1 l)).trans_le ((norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) p))

end fast_growing_bounds_algebraic.approximation_data_main.shift_le_x
