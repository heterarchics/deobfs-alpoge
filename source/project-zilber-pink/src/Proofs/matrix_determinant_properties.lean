import Proofs.galois_wronskian_integrality
import Proofs.determinant_eval_invariance

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.G
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (fromBlocks_2 det_border_extension)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)

def indicator_vec {a b : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin b) R) : R := if h : b = a then (M.submatrix (Fin.cast h) id).det else 0
theorem square_det_equals_det {a : ℕ} (M : sq_matrix a ℂ) : indicator_vec M = M.det := dif_pos rfl
theorem square_det_multiplicative {a b c : ℕ} (h : a = b) (h' : b = c) (M : Matrix (Fin a) (Fin b) ℂ) (N : Matrix (Fin b) (Fin c) ℂ) :
    indicator_vec (M * N) = indicator_vec M * indicator_vec N := by subst h h'; simp only [square_det_equals_det, det_mul]
theorem det_cons_identity {a b : ℕ} (e : b + 1 = a + 1) (x : Fin (a + 1) → ℂ) (P : Fin (a + 1) → Fin b → ℂ) (M : Matrix (Fin b) (Fin a) ℂ) :
    (of fun i => Fin.cons (x i) (P i ᵥ* M) : sq_matrix (a + 1) ℂ).det =
      (of fun i => Fin.cons (x (Fin.cast e i)) (P (Fin.cast e i)) : sq_matrix (b + 1) ℂ).det * indicator_vec M := by
  obtain rfl := Nat.succ.inj e
  rw [square_det_equals_det, ← one_mul M.det, ← det_border_extension 1 0, ← det_mul]
  exact congrArg det (Matrix.ext fun i => Fin.cases (by simp [fromBlocks_2, Matrix.mul_apply, Fin.sum_univ_succ]) fun p => by
    simp [fromBlocks_2, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct])
theorem weight_function_sieve_bilinear_intersection_axioms {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℂ} {N : Matrix (Fin b) (Fin a) ℂ} (h : M * N = 1) : a ≤ b := by
  simpa [h] using (rank_mul_le_left M N).trans M.rank_le_width
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) (c' : chart_data_structure D') (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : vec_2 D.n ℝ}
theorem hom_composition_action (β : Matrix (Fin E.n) (Fin D'.n) ℚ) : transpose_2 (β * α) y = transpose_2 β (transpose_2 α y) :=
  (congrArg (· *ᵥ y) (L.rat_det_mul β α)).trans (mulVec_mulVec _ _ _).symm
theorem hom_identity_action : transpose_2 (D' := D) 1 y = y := (congrArg (· *ᵥ y) L.coe_matrix_one).trans (one_mulVec y)
theorem hom_one_x : D.Hom D 1 := ⟨by simp, fun _ h => (hom_identity_action (D := D)).symm.subst (motive := (· ∈ D.X)) h⟩
def to_real_block_matrix (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : vec_2 D.n ℝ) : Matrix (Fin c'.N) (Fin c.N) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ (fun v => c'.cd (transpose_2 α (c.pt v))) (c.cd y)).toLinearMap
theorem transition_matrix_linear_equiv (c₁ : chart_data_structure D) {F : (Fin c.N → ℂ) →ₗ[ℂ] Fin c₁.N → ℂ} (e : ∀ v ∈ c.Ω, c₁.cd (c.pt v) = F v) (h : y ∈ D.X) :
    to_real_block_matrix c c₁ 1 y = LinearMap.toMatrix' F := congrArg (fun A => LinearMap.toMatrix' A.toLinearMap) (F.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
      ((c.op.1.eventually_mem (c.bij.2 y h).1).mono fun v m => (congrArg _ hom_identity_action).trans (e v m))).fderiv
theorem transition_matrix_self_is_identity (h : y ∈ D.X) : to_real_block_matrix c c 1 y = 1 := (transition_matrix_linear_equiv c c (F := .id) (fun v m => (c.bij.1 v m).2) h).trans LinearMap.toMatrix'_id
theorem transition_matrix_constant_on_domain (c₁ : chart_data_structure D) (h : y ∈ D.X) : to_real_block_matrix c c₁ 1 y = to_real_block_matrix c c₁ 1 D.y₀ := by
  obtain ⟨⟨F, -, f⟩, G, g, -⟩ := And.intro (group_action_analytic_solution.bilinear_symplectic_bounds.left c₁) (group_action_analytic_solution.bilinear_symplectic_bounds.left c)
  obtain ⟨T, e⟩ : ∃ T : (Fin c.N → ℂ) →ₗ[ℂ] _, ∀ v ∈ c.Ω, c₁.cd (c.pt v) = T v := ⟨F ∘ₗ c.B.mulVecLin, fun v m =>
    (f _ (c.bij.1 v m).1).symm.trans (congrArg F (group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c m))⟩
  rw [transition_matrix_linear_equiv c c₁ e h, transition_matrix_linear_equiv c c₁ e zero_mem_V]
include hc ce
theorem has_fderiv_chart_composition (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {G : Matrix (Fin c'.N) (Fin D'.n) ℂ}
    (e : G * (D'.pm (map_to_real_x α *ᵥ c.pt v) * c'.B) = 1) : HasFDerivAt (fun v => c'.cd (map_to_real_x α *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * ((map_to_real_x α).map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  have a1 : (map_to_real_x α).map ofReal * D.embed_right_real (c.pt v) = D'.embed_right_real (map_to_real_x α *ᵥ c.pt v) * (map_to_real_x α).map ofReal := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, L.ad_complex_lifts_real, L.ad_complex_lifts_real]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (L.hom_equivariance_of_ad a _)).trans (Matrix.map_mul (f := ofRealHom)))
  have a2 : (map_to_real_x α).map ofReal * D.pm (c.pt v) = D'.pm (map_to_real_x α *ᵥ c.pt v) * (map_to_real_x α).map ofReal := by
    simp only [data_bundle_almost_complex_lattice_automorphic.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
  have m : ∀ x ∈ c.Ω, map_to_real_x α *ᵥ c.pt x ∈ D'.X := fun x hx => a.2 _ (c.bij.1 x hx).1
  generalize map_to_real_x α = g at *
  obtain ⟨F, -, hF⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c'
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.analytic.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations (F.restrictScalars ℝ) _).comp
      (group_action_analytic_solution.analytic_matrix_valued_functions.analytic_at_coe_map hc ce zero_mem_V (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, double_poly_map, -⟩ := c'.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v)) v
    (c'.analytic.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c' hc ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w)
  rw [e2, double_poly_map, L.mat_vec_mul_commutes_real_embedding, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem chart_composition_differentiable (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => c'.cd (transpose_2 α (c.pt v))) v :=
  let ⟨_, e, _⟩ := apply_group_element_at_index c' hc ce (a.2 _ (c.bij.1 v h).1)
  (has_fderiv_chart_composition c c' hc ce a h e).differentiableAt
theorem error_bound_for_injective_evaluation (a : D.Hom D' α) (h : y ∈ D.X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : vec_2 D'.n ℝ → F}
    (d : DifferentiableAt ℂ (fun v => f (c'.pt v)) (c'.cd (transpose_2 α y))) : fderiv ℂ (fun v => f (transpose_2 α (c.pt v))) (c.cd y) =
      (fderiv ℂ (fun v => f (c'.pt v)) (c'.cd (transpose_2 α y))).comp (fderiv ℂ (fun v => c'.cd (transpose_2 α (c.pt v))) (c.cd y)) := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  generalize c.cd y = v at m e
  subst e
  exact ((HasFDerivAt.comp v (f := fun v => c'.cd (transpose_2 α (c.pt v))) d.hasFDerivAt (chart_composition_differentiable c c' hc ce a m).hasFDerivAt).congr_of_eventuallyEq
    ((c.op.1.eventually_mem m).mono fun u k => congrArg f (c'.bij.2 _ (a.2 _ (c.bij.1 u k).1)).2.1.symm)).fderiv
theorem transition_matrix_chain_rule (c'' : chart_data_structure E) {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (a : D.Hom D' α) (b : D'.Hom E β) (h : y ∈ D.X) :
    to_real_block_matrix c c'' (β * α) y = to_real_block_matrix c' c'' β (transpose_2 α y) * to_real_block_matrix c c' α y := by
  simp only [to_real_block_matrix, hom_composition_action]
  rw [error_bound_for_injective_evaluation c c' hc ce a h (f := fun x => c''.cd (transpose_2 β x)) (chart_composition_differentiable c' c'' hc ce b (c'.bij.2 _ (a.2 y h)).1)]
  exact LinearMap.toMatrix'_comp _ _
include c c' in
theorem pullback_preserves_function_class_galois_transfer_and_transition_matrices (a : D.Hom D' α) {f : vec_2 D'.n ℝ → ℂ} (m : f ∈ D'.tempered_analytic_functions) : (fun y => f (transpose_2 α y)) ∈ D.tempered_analytic_functions := by
  obtain ⟨o, C, k, b⟩ := m
  have mm := fun v (boolean_component_weight : v ∈ c.Ω) => c'.bij.2 _ (a.2 _ (c.bij.1 v boolean_component_weight).1)
  obtain ⟨A, p, e⟩ := (map_to_real_x α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(analytic_on_chart_iff c).2 ((((analytic_on_chart_iff c').1 o).comp (fun v m => (chart_composition_differentiable c c' hc ce a m).differentiableWithinAt) fun v boolean_component_weight => (mm v boolean_component_weight).1).congr
    fun v boolean_component_weight => congrArg f (mm v boolean_component_weight).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b (transpose_2 α y) (a.2 y hy)).trans ?_⟩
  have : ‖transpose_2 α y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity) (abs_nonneg C)
theorem transition_matrix_entries_in_class (product_height : group_action_analytic_solution.m_property) (a : D.Hom D' α) (q p) : (fun y => to_real_block_matrix c c' α y q p) ∈ symplectic_family_condition D := by
  obtain ⟨⟨H, h1, h2, -⟩, H', h_coeff_eq_15, -, h3, -⟩ := And.intro (product_height D c) (product_height D' c')
  exact membership_preserved_on_X ((h1 _).1 (h2 (fun v => c'.cd (transpose_2 α (c.pt v)) q) ((h1 _).2
    (membership_preserved_on_X (pullback_preserves_function_class_galois_transfer_and_transition_matrices c c' hc ce a ((h_coeff_eq_15 _).1 (h3 q))) fun y h => by rw [(c.bij.2 y h).2.1])) (Pi.single p 1))) fun y h =>
      (DFunLike.congr_fun (fderiv_apply (chart_composition_differentiable c c' hc ce a (c.bij.2 y h).1) q) _).symm
theorem transition_determinant_in_class (product_height : group_action_analytic_solution.m_property) (a : D.Hom D' α) : (fun y => indicator_vec (to_real_block_matrix c c' α y)) ∈ symplectic_family_condition D := by
  simp only [indicator_vec]
  split_ifs with e
  · simp only [det_apply']
    exact sum_preserves_S _ fun σ => (symplectic_family_condition D).smul_mem (x := fun y => ∏ i, to_real_block_matrix c c' α y (Fin.cast e (σ i)) i)
      (Finset.prod_fn Finset.univ (fun i y => to_real_block_matrix c c' α y (Fin.cast e (σ i)) i) ▸ prod_mem fun i _ => transition_matrix_entries_in_class c c' hc ce product_height a _ i) _
  exact zero_mem _
theorem determinant_times_scaling_equals_one {g : sq_matrix D.n ℚ} (a : D.matroid_isomorphism D g) (h : y ∈ D.X) : D.twisted_determinant (le_pow_base_bound g) y * indicator_vec (to_real_block_matrix c c g y) = 1 := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  obtain ⟨G, g1, g2⟩ := apply_group_element_at_index c hc ce (a.2.2.2 y h)
  rw [square_det_equals_det, show to_real_block_matrix c c g y = G * ((map_to_real_x g).map ofReal * (D.pm (c.pt (c.cd y)) * c.B)) from (congrArg (fun A => LinearMap.toMatrix'
    A.toLinearMap) (has_fderiv_chart_composition c c hc ce a.2.2 m (e.symm ▸ g1)).fderiv).trans (LinearMap.toMatrix'_toLin' _), e,
    show le_pow_base_bound g = (map_to_real_x g).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine transcendence_flatness_framework.P.twisted_discriminant c hc ce (transcendence_flatness_framework.P.submonoid_element_is_nonsingular a) h ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * _) g2).trans ?_))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * _) ((congrArg (· * _) (pm_intertwining_relation (transcendence_flatness_framework.P.submonoid_element_is_nonsingular a).1 y).symm).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _
    (Matrix.mulVec_injective (funext fun x => (mulVec_mulVec _ _ _).symm.trans (pm_y0_idempotent h x))))))

theorem dim_implies_structural_property (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (product_height : group_action_analytic_solution.m_property) : transfer_bounded_covering := fun D D' d α ⟨_, a, β, b, e1, e2, _⟩ => by
  classical
  choose ch _ using matrix_entry_bound_conjTranspose
  have i : ∀ {D D' : data_bundle_almost_complex_lattice_automorphic} {α β}, D.Hom D' α → D'.Hom D β → β * α = 1 → ∀ (c : chart_data_structure D) (c' : chart_data_structure D'), ∀ y ∈ D.X,
      to_real_block_matrix c' c β (transpose_2 α y) * to_real_block_matrix c c' α y = 1 := fun a b e c c' y h => by rw [← transition_matrix_chain_rule c c' hc ce c a b h, e, transition_matrix_self_is_identity c h]
  have n : ∀ (c : chart_data_structure D) (c' : chart_data_structure D'), c.N = c'.N := fun c c' => (weight_function_sieve_bilinear_intersection_axioms (i a b e1 c c' _ zero_mem_V)).antisymm (weight_function_sieve_bilinear_intersection_axioms (i b a e2 c' c _ zero_mem_V))
  have u : ∀ (c : chart_data_structure D) (c' : chart_data_structure D'), ∀ y ∈ D.X, indicator_vec (to_real_block_matrix c' c β (transpose_2 α y)) * indicator_vec (to_real_block_matrix c c' α y) = 1 := fun c c' y h => by
    rw [← square_det_multiplicative (n c c') (n c c').symm, i a b e1 c c' y h, square_det_equals_det, det_one]
  have z := fun y h => right_ne_zero_of_mul_eq_one (u (ch D) (ch D') y h)
  refine ⟨fun y => if y ∈ D.X then (indicator_vec (to_real_block_matrix (ch D) (ch D') α y))⁻¹ else 1, membership_preserved_on_X (pullback_preserves_function_class_galois_transfer_and_transition_matrices (ch D) (ch D') hc ce a
    (transition_determinant_in_class _ _ hc ce product_height b)) fun y h => (if_pos h).trans (eq_inv_of_mul_eq_one_left (u _ _ y h)).symm, membership_preserved_on_X
      (transition_determinant_in_class _ _ hc ce product_height a) fun y h => (congrArg _ (if_pos h)).trans (inv_inv _), fun y h => (if_pos h).trans_ne
        (inv_ne_zero (z y h)), ?_, fun f => pullback_preserves_function_class_galois_transfer_and_transition_matrices (ch D) (ch D') hc ce a, fun g g' p p' e y h => ?_, fun c c' => ?_⟩
  · rintro rfl rfl
    exact funext fun y => ite_eq_right_iff.2 fun h => by rw [transition_matrix_self_is_identity _ h, square_det_equals_det, det_one, inv_one]
  · have := (transition_matrix_chain_rule _ (ch D) hc ce (ch D') p.2.2 a h).symm.trans (e ▸ transition_matrix_chain_rule (ch D) (ch D') hc ce (ch D') a p'.2.2 h)
    replace this := (square_det_multiplicative (n _ _).symm rfl _ _).symm.trans ((congrArg indicator_vec this).trans (square_det_multiplicative rfl (n _ _).symm _ _))
    beta_reduce
    rw [if_pos h, if_pos (show transpose_2 g y ∈ D.X from p.2.2.2 y h), eq_inv_of_mul_eq_one_left (determinant_times_scaling_equals_one (ch D) hc ce p h),
      eq_inv_of_mul_eq_one_left (determinant_times_scaling_equals_one (y := transpose_2 α y) (ch D') hc ce p' (a.2 y h)), ← mul_inv, ← mul_inv, this]
  have k : ∀ y ∈ D.X, indicator_vec (to_real_block_matrix c c' α y) = indicator_vec (to_real_block_matrix (ch D') c' 1 D'.y₀) * indicator_vec (to_real_block_matrix c (ch D) 1 D.y₀) * indicator_vec (to_real_block_matrix (ch D) (ch D') α y) := fun y h => by
    have := transition_matrix_chain_rule c (ch D) hc ce (ch D') hom_one_x a h
    rw [Matrix.mul_one, hom_identity_action, transition_matrix_constant_on_domain c _ h] at this
    rw [mul_right_comm, mul_assoc, ← square_det_multiplicative (n _ _).symm ((n _ c').trans (n c c').symm), ← this, ← transition_matrix_constant_on_domain _ c' (a.2 y h),
      ← square_det_multiplicative ((n c c').symm.trans (n c _)) (n c _).symm]
    exact congrArg indicator_vec ((congrArg (to_real_block_matrix c c' · y) α.one_mul.symm).trans (transition_matrix_chain_rule c _ hc ce c' a hom_one_x h))
  refine ⟨congrArg (· + 1) (n c c').symm, _, left_ne_zero_of_mul ((k _ zero_mem_V).symm.trans_ne (right_ne_zero_of_mul_eq_one
    (u c c' _ zero_mem_V))), fun f m y h => ?_⟩
  beta_reduce
  rw [if_pos h, mul_inv_eq_iff_eq_mul₀ (z y h), mul_right_comm, ← k y h, mul_comm]
  refine .trans (congrArg det (congrArg of (funext fun i => congrArg _ (funext fun p => ?_)))) (det_cons_identity _ (fun i => f i (transpose_2 α y))
    (fun i p => fderiv ℂ (fun v => f i (c'.pt v)) (c'.cd (transpose_2 α y)) (Pi.single p 1)) _)
  rw [error_bound_for_injective_evaluation c c' hc ce a h (((analytic_on_chart_iff c').1 (m i).1).differentiableAt (c'.op.1.mem_nhds (c'.bij.2 _ (a.2 y h)).1)),
    ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
  exact Finset.sum_congr rfl fun q _ => (map_smul _ _ _).trans (mul_comm _ _)

end almost_complex_lattice_automorphic.galois_analytic_division_framework.G
