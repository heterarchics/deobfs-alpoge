import Proofs.analytic_invariant_subalgebra
import Proofs.derivative_eigenvector_relations

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.G
open Matrix Complex MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic almost_complex_lattice_automorphic.orbit_closure_filter almost_complex_lattice_automorphic.transcendence_degree automorphic_transfer_framework.A augmented_filter_structure
open matrix_quadratic_form_bounds (triplet_structure fin_g_coproduct extract_row_from_torus matrix_eq_entrywise is_algebraically_dependent)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (sym)
open automorphic_forms_lie_algebra.complex_structure_analytic_matrices (matrix_entrywise_analytic_complex_structure_analytic_matrices)

theorem rank_bound_via_two_maps (ch : N.arc_relation_property) (property_N : N.structural_axioms) {D : data_bundle_almost_complex_lattice_automorphic} {y : ℂ → vec_2 D.n ℝ} {Q : ℂ → sq_matrix D.n ℂ} (ar : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.X)
    (cl : ∀ t ∈ ball (0 : ℂ) 1, almost_complex_lattice_automorphic.G.is_congruent_to_identity_off_diag D (y t) (Q t)) (j) : ∃ p q : MvPolynomial _ ℂ, eval (matrix_eq_entrywise Q 0) p ≠ 0 ∧
      ∀ t ∈ ball (0 : ℂ) 1, eval (matrix_eq_entrywise Q t) p * D.co D.y₀ (y t) j = eval (matrix_eq_entrywise Q t) q := by
  have h0 := basepoint_in_domain_eigenvector_analyticity D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar t ht)
  let T : sq_matrix D.n ℂ → vec_2 D.n ℂ →ₗ[ℂ] sq_matrix D.n ℂ × vec_2 D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.filter_add_step D.y₀ * A) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.filter_add_step D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v boolean_component_weight => ?_
    rw [← (cross_eigenvector_relations (pm_fixed_implies_neg_I_eigen h0 (k 0 z0).1) boolean_component_weight).1, ← fixes_I_eigenvector ((mem_open_map_mul property_N h0 (k 0 z0).1 (k 0 z0).2.1).1 v boolean_component_weight), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.filter_add_step D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => linear_form_represented_by_polynomial (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.filter_add_step D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => linear_form_represented_by_polynomial (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.filter_add_step D.y₀ - D.pm D.y₀)) 0
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : ∀ t, (eval (matrix_eq_entrywise Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine ⟨(Matrix.of M).det, ((Matrix.of M).adjugate *ᵥ r) j, ?_, fun t ht => ?_⟩
  · rw [RingHom.map_det, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, hS, LinearMap.toMatrix'_id, det_one]
    exact one_ne_zero
  · have w := pm_fixed_implies_neg_I_eigen h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.filter_add_step D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := cross_eigenvector_relations w ((mem_open_map_mul property_N h0 (k t ht).1 (k t ht).2.1).2 _ (kernel_element_preserves_eigen (ar t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (e2_product_one h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (matrix_eq_entrywise Q t) ∘ r = (eval (matrix_eq_entrywise Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have g_inverse_lipschitz := (eval (matrix_eq_entrywise Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at g_inverse_lipschitz
    exact g_inverse_lipschitz.symm

def hi_expand (G : ℕ) : Matrix (Fin G) (fin_g_coproduct G) ℂ := fromCols 1 0
theorem left_identity_times_from_rows {G : ℕ} (S T : triplet_structure G) : hi_expand G * fromRows S T = S := by simp [hi_expand, fromCols_mul_fromRows]
theorem lo_times_from_rows {G : ℕ} (S T : triplet_structure G) : lo G * fromRows S T = T := by simp [lo, fromCols_mul_fromRows]
section
variable {N N' : Type} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
theorem block_diagonal_projection_decomposition {p : Matrix N N ℂ} {p' : Matrix N' N' ℂ} {Q} (h : is_congruent_to_identity_off_diag (fromBlocks p 0 0 p') (fromBlocks 1 0 0 0) Q) :
    ((1 - p) * Q.toBlocks₁₁ = 0 ∧ ∃ u, Q.toBlocks₁₁ * u = p) ∧ (1 - p') * Q.toBlocks₂₂ = 0 ∧ ∃ u, Q.toBlocks₂₂ * u = p' := by
  obtain ⟨⟨h1, u, h2⟩, h3⟩ := h
  rw [← fromBlocks_toBlocks Q] at h1 h2 h3
  rw [← fromBlocks_toBlocks u] at h2
  rw [one_sub_fromBlocks, ← fromBlocks_zero] at h1
  simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add] at h1 h2 h3
  simp only [h3.2.1, ← h3.2.2.1, Matrix.zero_mul, add_zero, zero_add] at h2
  exact ⟨⟨h1.1, _, h2.1⟩, h1.2.2.2, _, h2.2.2.2⟩
omit [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
theorem block_diagonal_eval_commutes {m : ℕ} (q : _ → Matrix N N ℂ) (q' : _ → Matrix N' N' ℂ) (z : Fin m → ℂ) :
    weighted_matrix_sum (fun a => fromBlocks (q a) 0 0 (q' a)) z = fromBlocks (weighted_matrix_sum q z) 0 0 (weighted_matrix_sum q' z) := by
  ext (i | i) (k | k) <;> simp [weighted_matrix_sum, Matrix.sum_apply]
end
variable {g r L M : ℕ} {B : augmented_filter_structure g}
def pi_type_subset (x : B.P r) : Matrix (fin_g_coproduct (g + r) ⊕ Fin B.D.n) (fin_g_coproduct (g + r) ⊕ Fin B.D.n) ℂ := fromBlocks (extract_row_from_torus x.1 * lo (g + r)) 0 0 (B.D.filter_add_step x.2)

theorem rank_preservation_under_analytic_family (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) {z : ℂ → B.P r} {Q} {n : ℕ} (m : ∀ t ∈ ball (0 : ℂ) 1, (z t).2 ∈ B.D.X) (jet_implies : matrix_quadratic_form_bounds.smooth_decay_condition fun t => to_lex_ordering (z t))
    (ho : matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise Q)) (cl : ∀ t ∈ ball (0 : ℂ) 1, is_congruent_to_identity_off_diag (pi_type_subset (z t)) (fromBlocks 1 0 0 0) (Q t)) (rk : is_algebraically_dependent n (matrix_eq_entrywise Q)) :
    is_algebraically_dependent n fun t => to_lex_ordering (z t) := by
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  suffices ∀ j, ∃ p q : MvPolynomial _ ℂ, eval (matrix_eq_entrywise Q 0) p ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, eval (matrix_eq_entrywise Q t) p * to_lex_ordering (z t) j = eval (matrix_eq_entrywise Q t) q from
    (a.G.f.trans_degree_bound _ _ n _ _ ho jet_implies rk).2 fun j => (this j).elim fun p ⟨q, h1, h2⟩ => ⟨.C p * .X - .C q, ⟨0, z0, fun e => h1 (by
      simpa [Polynomial.coeff_C] using congrArg (·.coeff 1) e)⟩, fun t u => by simp [h2 t u]⟩
  rintro (j | j)
  · obtain ⟨u, hu⟩ := (block_diagonal_projection_decomposition (cl 0 z0)).1.2
    let K := MvPolynomial ((fin_g_coproduct (g + r) ⊕ Fin B.D.n) × (fin_g_coproduct (g + r) ⊕ Fin B.D.n)) ℂ
    let P := fun A : Matrix (Fin (g + r)) (fin_g_coproduct (g + r)) ℂ => A.map (C : ℂ → K) *
      (of fun i k => MvPolynomial.X (.inl i, .inl k) : matrix_quadratic_form_bounds.matrix_over (g + r) K) * (u * extract_row_from_torus (0 : triplet_structure (g + r))).map (C : ℂ → K)
    have e : ∀ t A, (eval (matrix_eq_entrywise Q t)).mapMatrix (P A) = A * (Q t).toBlocks₁₁ * (u * extract_row_from_torus (0 : triplet_structure (g + r))) := fun t A => by
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      congr 1
      exacts [congrArg₂ _ (Matrix.ext fun _ _ => eval_C _) (Matrix.ext fun _ _ => eval_X _), Matrix.ext fun _ _ => eval_C _]
    refine ⟨(P (lo (g + r))).det, (P (hi_expand (g + r)) * (P (lo (g + r))).adjugate) j.1 j.2, ?_, fun t ht => ?_⟩
    · rw [RingHom.map_det, e, Matrix.mul_assoc, ← Matrix.mul_assoc _ u, hu, Matrix.mul_assoc, lo_mul_inverse_eq_one, lo_mul_action_eq_self, det_one]
      exact one_ne_zero
    · have c := (block_diagonal_projection_decomposition (cl t ht)).1.1
      rw [sub_mul, one_mul, sub_eq_zero] at c
      have c' : (eval (matrix_eq_entrywise Q t)).mapMatrix (P (hi_expand (g + r))) = (z t).1 * (eval (matrix_eq_entrywise Q t)).mapMatrix (P (lo (g + r))) := by
        rw [e, e, ← Matrix.mul_assoc (z t).1, ← Matrix.mul_assoc (z t).1]
        conv_lhs => rw [c, ← Matrix.mul_assoc, ← Matrix.mul_assoc (hi_expand (g + r)), ← Matrix.mul_assoc (hi_expand (g + r)), extract_row_from_torus, left_identity_times_from_rows, Matrix.mul_assoc]
      refine Eq.symm (congrFun (congrFun (show (eval (matrix_eq_entrywise Q t)).mapMatrix _ = eval (matrix_eq_entrywise Q t) (P (lo (g + r))).det • (z t).1 from ?_) j.1) j.2)
      rw [map_mul, c', RingHom.map_adjugate, mul_assoc, mul_adjugate, RingHom.map_det, mul_smul_comm, mul_one]
  · obtain ⟨p, q, h⟩ := rank_bound_via_two_maps x.ch x.aut (Q := fun t => (Q t).toBlocks₂₂) m (fun t u => (block_diagonal_projection_decomposition (cl t u)).2) j
    exact ⟨rename (Prod.map .inr .inr) p, rename (Prod.map .inr .inr) q, by simp only [eval_rename]; exact h⟩

theorem existence_of_analytic_factorization (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (G : automorphic_data_structure_automorphic_transfer_framework B r L M) {l : B.L r} {y} (top_divides_y0 : compatible_tau_lie l y) :
    ∃ (q : _ → group_action_analytic_solution.matrix_over G.to_transfer_data ℂ) (η : group_action_analytic_solution.upper_triangle_function G.to_transfer_data → Fin (product_height l y) → ℂ) (R : group_action_analytic_solution.upper_triangle_function G.to_transfer_data → group_action_analytic_solution.matrix_over G.to_transfer_data ℂ),
      (∀ w, fromBlocks 1 0 0 0 * weighted_matrix_sum q w = weighted_matrix_sum q w * fromBlocks 1 0 0 0) ∧ (∀ z ∈ B.X r, ∀ w, (1 - pi_type_subset z) * weighted_matrix_sum q w = 0 → z ∈ shifted_set l y) ∧
      ∀ v ∈ G.to_transfer_data.X, G.scaled_y0 v ∈ shifted_set l y → (AnalyticAt ℂ η v ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices R v) ∧ (1 - pi_type_subset (G.scaled_y0 v)) * weighted_matrix_sum q (η v) = 0 ∧
        weighted_matrix_sum q (η v) * R v * pi_type_subset (G.scaled_y0 v) = pi_type_subset (G.scaled_y0 v) := by
  obtain ⟨⟨Ω, Φ, op, -, m0, e0, im, analytic, derivative_injectivity, Ξ, b, h⟩, -⟩ := choice_q_H_pi_bound g r B l y top_divides_y0
  generalize product_height l y = m at *
  have approximation_step_ten : shifted_set l y ⊆ B.X r := fun z u => ⟨u.1.1, ((B.prod_card_bound.2.1 _ _).1 u.2.1).2⟩
  have Y_main := approximation_step_ten (im.le ⟨0, m0, e0⟩)
  have o := Y_main.2
  have vec_val_fin_to_nat_valued := (a.l.complex_conjugation_axioms_2 g r _ Y_main.1).1.isUnit
  generalize theta_series_lie_algebra.lifted_char_poly_eval y.1 = F at h vec_val_fin_to_nat_valued
  let Λ₀ := (Fintype.linearCombination ℂ (M := Fin (g + r) → Fin (g + r) → ℂ) Ξ).prod (Fintype.linearCombination ℂ b)
  replace h : ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔ (∃ k : triplet_structure (g + r), k.det ≠ 0 ∧ extract_row_from_torus z.1 * k = F * fromRows (1 : triplet_structure (g + r)) (of (Λ₀ w).1)) ∧
    B.D.co y.2 z.2 = (Λ₀ w).2 := h
  obtain ⟨Λ, hΛ⟩ := Λ₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e => derivative_injectivity 0 m0
    ((HasDerivAt.unique ((analytic 0 m0).differentiableAt.hasFDerivAt.hasLineDerivAt w) ((hasDerivAt_const _ (to_lex_ordering y)).congr_of_eventuallyEq
      (.of_forall fun t => congrArg to_lex_ordering ((h _ y Y_main).2 (by
        simpa only [map_add, map_smul, e, smul_zero, add_zero] using (h 0 y Y_main).1 ⟨m0, e0⟩)).2))).trans (map_zero _).symm))
  have pm : ∀ w, B.D.pm y.2 *ᵥ (Λ₀ w).2 = (Λ₀ w).2 := fun w => by
    obtain ⟨t, t1, t0⟩ := (((((continuous_id.smul continuous_const).tendsto' (0 : ℂ) _ (zero_smul _ w)).eventually (op.mem_nhds m0)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    replace t1 : t • w ∈ Ω := t1
    have u := approximation_step_ten (im.le ⟨_, t1, rfl⟩)
    have := (((x.ch B.D).1 _ o).2 _ u.2).1
    rw [((h _ _ u).1 ⟨t1, rfl⟩).2, map_smul, Prod.smul_snd, mulVec_smul] at this
    exact smul_right_injective _ t0 this
  obtain ⟨q, eq⟩ : ∃ q, ∀ w, weighted_matrix_sum q w = fromBlocks (F * fromRows (1 : triplet_structure (g + r)) (of (Λ₀ w).1) * lo (g + r)) 0 0 (B.D.e2 (Λ₀ w).2 * B.D.filter_add_step y.2) :=
    ⟨_, fun w => (block_diagonal_eval_commutes (fun a => a.2.elim (a.1.elim (F * fromRows (1 : triplet_structure (g + r)) (0 : triplet_structure (g + r)) * lo (g + r)) fun i => F * fromRows (0 : triplet_structure (g + r)) (Ξ i) * lo (g + r)) fun _ => 0)
      (fun a => a.1.elim (a.2.elim (B.D.filter_add_step y.2) fun _ => 0) fun i => a.2.elim (ad B.D.L ℂ (b i) * B.D.filter_add_step y.2) fun j =>
        (2 : ℂ)⁻¹ • (ad B.D.L ℂ (b i) * ad B.D.L ℂ (b j) * B.D.filter_add_step y.2)) w).trans (by
      rw [show of (Λ₀ w).1 = ∑ i, w i • Ξ i from rfl, show fromRows (1 : triplet_structure (g + r)) (∑ i, w i • Ξ i) =
        fromRows 1 0 + ∑ i, w i • fromRows 0 (Ξ i) by ext (i | i) k <;> simp [Matrix.sum_apply],
        show (Λ₀ w).2 = ∑ i, w i • b i from rfl, data_bundle_almost_complex_lattice_automorphic.e2, almost_complex_lattice_automorphic.L.ad_finset_sum, sq, Finset.sum_mul_sum]
      simp only [weighted_matrix_sum, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
        Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, ad_smul_linear_bilinear_symplectic_bounds, smul_mul_smul_comm, add_mul, Finset.sum_mul, Finset.smul_sum,
        add_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add, mul_comm (w _) (w _)])⟩
  let A := fun v : group_action_analytic_solution.upper_triangle_function G.to_transfer_data => F⁻¹ * extract_row_from_torus (G.scaled_y0 v).1
  refine ⟨q, fun v => Λ (of.symm (lo (g + r) * A v * (hi_expand (g + r) * A v)⁻¹), B.D.co y.2 (G.scaled_y0 v).2), fun v => fromBlocks (extract_row_from_torus (0 : triplet_structure (g + r)) * (hi_expand (g + r) * A v) * lo (g + r)) 0 0
    (B.D.e2 (-B.D.co y.2 (G.scaled_y0 v).2)), fun w => by rw [eq, fromBlocks_mul, fromBlocks_mul, one_mul, mul_one, zero_mul, mul_zero],
    fun z hz w e => im.le ⟨w, (h w z hz).2 ?_⟩, fun v boolean_component_weight u => ?_⟩
  · rw [eq, pi_type_subset, one_sub_fromBlocks, fromBlocks_mul, ← fromBlocks_zero, fromBlocks_inj, sub_mul, one_mul, sub_eq_zero] at e
    obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hz.2
    have e1 := congrArg (· * extract_row_from_torus (0 : triplet_structure (g + r))) e.1.symm
    simp only [Matrix.mul_assoc, lo_mul_inverse_eq_one, Matrix.mul_one] at e1
    refine ⟨⟨_, (isUnit_det_of_left_inverse (B := hi_expand (g + r) * (F⁻¹ * extract_row_from_torus z.1)) ?_).ne_zero, e1⟩, neg_add_eq_zero.1 ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ vec_val_fin_to_nat_valued, left_identity_times_from_rows]
    have p2 : B.D.pm y.2 *ᵥ (-B.D.co y.2 z.2 + (Λ₀ w).2) = -B.D.co y.2 z.2 + (Λ₀ w).2 := by rw [mulVec_add, mulVec_neg, p, pm]
    refine inj o p2 fun v boolean_component_weight => ?_
    have k := (mem_open_map_mul x.aut o p t).2 _ (kernel_element_preserves_eigen hz.2 e.2.2.2 v)
    rw [← mulVec_mulVec, fixes_I_eigenvector boolean_component_weight, mulVec_mulVec, ← e2_additive_on_fixed_points o (pm_fixed_implies_neg_I_eigen o p).neg_2 (pm_fixed_implies_neg_I_eigen o (pm w))] at k
    rw [← (cross_eigenvector_relations (pm_fixed_implies_neg_I_eigen o p2) boolean_component_weight).2, sub_mulVec, sub_mulVec, one_mulVec, fixes_I_eigenvector k, k.pm rfl, sub_self, sub_zero]
  obtain ⟨w, hw⟩ := im.ge u
  obtain ⟨⟨k, -, e1⟩, e2⟩ := (h w _ (approximation_step_ten u)).1 hw
  have g_inverse_lipschitz : A v * k = fromRows (1 : triplet_structure (g + r)) (of (Λ₀ w).1) := by rw [Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ vec_val_fin_to_nat_valued]
  have eventually_property_c_at_top : hi_expand (g + r) * A v * k = 1 := by rw [Matrix.mul_assoc, g_inverse_lipschitz, left_identity_times_from_rows]
  have A_monotone_in_k_bounded_matrix_rational_approximation : matrix_entrywise_analytic_complex_structure_analytic_matrices A v := (matrix_entrywise_analytic_complex_structure_analytic_matrices.const _).mul fun i k => i.rec (fun i => matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_entry_analytic (analyticAt_precomp _ v) i k) fun _ => analyticAt_const
  have ac : AnalyticAt ℂ (fun v => B.D.co y.2 (G.scaled_y0 v).2) v := constant_matrix_analytic _ (coefficient_analytic x.ch x.aut x.jet_universe_contains_special_set G.c o boolean_component_weight.2)
  have hy := (approximation_step_ten u).2
  obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hy
  refine ⟨⟨((LinearMap.toContinuousLinearMap Λ).analyticAt _).comp ((((matrix_entrywise_analytic_complex_structure_analytic_matrices.const (lo (g + r))).mul A_monotone_in_k_bounded_matrix_rational_approximation).mul (((matrix_entrywise_analytic_complex_structure_analytic_matrices.const _).mul A_monotone_in_k_bounded_matrix_rational_approximation).action_preserves_membership
    (isUnit_det_of_right_inverse eventually_property_c_at_top).ne_zero)).iInf_mem_x.prod ac), ?_⟩, ?_⟩
  · rintro (i | i) (k | k)
    exacts [((matrix_entrywise_analytic_complex_structure_analytic_matrices.const _).mul ((matrix_entrywise_analytic_complex_structure_analytic_matrices.const _).mul A_monotone_in_k_bounded_matrix_rational_approximation)).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.const _) i k, analyticAt_const, analyticAt_const, analytic_matrix_coefficient ac.neg i k]
  beta_reduce
  rw [inv_eq_right_inv eventually_property_c_at_top, Matrix.mul_assoc (lo (g + r)), g_inverse_lipschitz, lo_times_from_rows, show Λ (of.symm (of (Λ₀ w).1), _) = w from (congrArg (fun s => Λ (_, s)) e2).trans
    (LinearMap.congr_fun hΛ w), eq, ← e1, ← e2, pi_type_subset, one_sub_fromBlocks, fromBlocks_mul, fromBlocks_mul, fromBlocks_mul, ← fromBlocks_zero, fromBlocks_inj, fromBlocks_inj]
  refine ⟨⟨by simp only [sub_mul, one_mul, Matrix.mul_assoc, lo_mul_action_eq_self, sub_self], rfl, rfl, ext_iff_mulVec.2 fun u => ?_⟩, ?_, rfl, rfl,
    ext_iff_mulVec.2 fun u => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, fixes_I_eigenvector ((mem_open_map_mul x.aut o p t).1 _ (shifts_eigenvalue o u)), sub_self, zero_mulVec]
  · generalize hi_expand (g + r) * A v = k' at eventually_property_c_at_top
    simp only [Matrix.mul_assoc, lo_mul_action_eq_self]
    rw [← Matrix.mul_assoc k, mul_eq_one_comm.1 eventually_property_c_at_top, Matrix.one_mul]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, fixes_I_eigenvector ((mem_open_map_mul x.aut o p t).2 _ (shifts_eigenvalue hy u)), mulVec_mulVec,
      (e2_product_one o (pm_fixed_implies_neg_I_eigen o p)).2, one_mulVec]
end automorphic_transfer_framework.G
