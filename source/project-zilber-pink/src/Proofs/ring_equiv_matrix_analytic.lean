import Proofs.nilpotent_trace_duality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform
open Matrix Complex Filter Topology frechet_analytic_derivatives
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition structural_axioms arc_relation_property)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (unit_product stability_inverse)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V p_adic_lift_bound E projector_pair_structure E_relates_diag_y0_diag_y p_composition_eq_inter)
variable {D : data_bundle_almost_complex_lattice_automorphic} {y y' : vec_2 D.n ℝ} {f f' f'' g g' : function_fin_to_complex D} {k l : ℕ} (K : matrix_inverse_data D) (c : compatible_data D)

theorem P_idempotent {κ : Type} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (h : A * A = A) :
    ∃ m : ℕ, A.trace = m ∧ (m = 0 → A = 0) := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' A)) (toLin' A) := ⟨fun x => LinearMap.mem_range_self _ x, by
    rintro _ ⟨x, rfl⟩
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  exact ⟨_, (trace_toLin'_eq A).symm.trans p.trace, fun z =>
    toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z))⟩
theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (v : κ → ℂ) :
    t ^ j * MvPolynomial.eval v P = MvPolynomial.eval (fun i => t * v i) P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = j := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (MvPolynomial.mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem base_case_zero_index {a b d : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b d ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem reflexivity {a : Type} [DecidableEq a] (σ : ℂ ≃+* ℂ) : (1 : Matrix a a ℂ).map σ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem ring_equiv_map_symm_map_id {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A :=
  Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem ring_equiv_preserves_matrix_vector_product (σ : ℂ ≃+* ℂ) (G : sq_matrix D.n ℂ) (v : vec_2 D.n ℂ) : σ ∘ (G *ᵥ v) = G.map σ *ᵥ (σ ∘ v) :=
  (phi_mul_vec_compat (σ : ℂ →+* ℂ) G v).symm

def pair_element (w : List (ℂ × vec_2 D.n ℂ)) (k : ℕ) (f : function_fin_to_complex D) (y : vec_2 D.n ℝ) : ℂ := cons_vector_def K.V w (K.hat k f) (1, K.cd y)
theorem hat_eval_smul_analytic {F : ℂ × (Fin K.N → ℂ) → ℂ} {p} (h : AnalyticAt ℂ F p) (a : ℂ) (w) : cons_vector_def K.V w (a • F) =ᶠ[𝓝 p] a • cons_vector_def K.V w F := by
  induction w with
  | nil => rfl
  | cons x w ih => exact (derivative_respects_eventual_eq ih).trans ((iterated_deriv_analytic (V_analytic_at K) h w).eventually_analyticAt.mono fun q b =>
      DFunLike.congr_fun (fderiv_const_smul b.differentiableAt a) _)
theorem hat_smul_linearity (a : ℂ) : K.hat k (a • f) = a • K.hat k f := funext fun _ => mul_left_comm _ _ _
theorem hat_eval_smul_homogeneity (hy : y ∈ D.X) (h : analytic_at_point_galois_descent_framework D f y) (a : ℂ) (w) : pair_element K w k (a • f) y = a * pair_element K w k f y := by
  rw [pair_element, hat_smul_linearity]; exact (hat_eval_smul_analytic K (hat_analytic_at_cd K hy h 1) a w).eq_of_nhds
theorem smul_preserves_domain_condition (h : analytic_at_point_galois_descent_framework D f y) (a : ℂ) : analytic_at_point_galois_descent_framework D (a • f) y :=
  let ⟨_, p, q⟩ := h
  ⟨_, (analyticAt_const (v := a)).mul p, q.mono fun _ e => congrArg (a * ·) e⟩
theorem scaling (hy : y ∈ D.X) (h : analytic_at_point_galois_descent_framework D f y) (s : ℂ) (w) : cons_vector_def K.V w (K.hat k f) (s, K.cd y) = s ^ k * pair_element K w k f y := by
  let Φ := (s • ContinuousLinearMap.fst ℂ ℂ (Fin K.N → ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ (Fin K.N → ℂ))
  have := (pull (τ := id) (p := (1, K.cd y)) (p' := (s, K.cd y)) (V_analytic_at K) (Φ.analyticAt _) (Prod.ext (mul_one s) rfl) (fun x => .of_forall fun q =>
    (DFunLike.congr_fun Φ.fderiv _).trans (Prod.ext (mul_assoc _ _ _).symm rfl)) (hat_analytic_at_cd K (k := k) hy h s)).2.2 w
  rw [List.map_id, show K.hat k f ∘ Φ = K.hat k (s ^ k • f) from funext fun q =>
    (congrArg (· * _) ((mul_pow s q.1 k).trans (mul_comm _ _))).trans (mul_assoc _ _ _)] at this
  exact this.symm.trans (hat_eval_smul_homogeneity K hy h _ w)
theorem jet_equiv_characterization : K.J c k f f' ↔ analytic_at_point_galois_descent_framework D f c.y ∧ analytic_at_point_galois_descent_framework D f' c.y' ∧
    ∀ w, c.σ (pair_element K w k f c.y) = c.s ^ k * pair_element K (w.map c.τ) k f' c.y' :=
  ⟨fun h => have b := hat_k_analytic_converse K c.ok.2.1 c.ok.2.2.2.1 h.2.1
    ⟨hat_k_analytic_converse K c.ok.1 one_ne_zero h.1, b, fun w => (h.2.2 w).trans (scaling K c.ok.2.1 b _ _)⟩,
  fun ⟨a, b, h⟩ => ⟨hat_analytic_at_cd K c.ok.1 a _, hat_analytic_at_cd K c.ok.2.1 b _, fun w => (h w).trans (scaling K c.ok.2.1 b _ _).symm⟩⟩
theorem hat_local_agreement (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) (s : ℂ) : K.hat k f =ᶠ[𝓝 (s, K.cd y)] K.hat k g :=
  (((kauffman_pt_tendsto K hy).comp (continuousAt_snd (p := (s, K.cd y))).tendsto).eventually e).mono fun q a => congrArg (q.1 ^ k * ·) a
theorem ring : ∃ S : Subring _, (∀ F F', (F, F') ∈ S ↔ K.G c F F') ∧ ∀ a, ((fun _ => a), fun _ => c.σ a) ∈ S :=
  ⟨_, fun F F' => ⟨const (V_analytic_at K) 0 (F, F'), fun h => Subring.subset_closure (Or.inr h)⟩, fun a =>
    Subring.subset_closure (Or.inr (const (V_analytic_at K) a _ (Subring.subset_closure (Or.inl rfl))))⟩
theorem j_local_agreement (s : Function.Surjective c.τ) (h : K.J c k f f') : K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'' := by
  refine ⟨fun h' => ?_, fun e => analytic_equivariance.congr h .rfl (hat_local_agreement K c.ok.2.1 e _)⟩
  obtain ⟨S, m, -⟩ := ring K c
  have z := analytic_equivariance.integrable_zero_2 (V_analytic_at K) ((m _ _).1 (sub_mem ((m _ _).2 h) ((m _ _).2 h'))) (fun q => (s (q.1 / c.s, K.B *ᵥ q.2)).imp
    fun x e => (congrArg (K.V · _) e).trans ((V_B_v_formula K _ _ _).trans (Prod.ext (mul_div_cancel₀ _ c.ok.2.2.2.1) rfl)))
    (.of_eq (sub_self _))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (K.analytic.2 _ c.ok.2.1)).eventually z, self_mem_nhdsWithin] with x e hx
  have e : c.s ^ k * f' (K.pt (K.cd x)) - c.s ^ k * f'' (K.pt (K.cd x)) = 0 := e
  rw [(K.bij.2 x hx).2.1] at e
  exact mul_left_cancel₀ (pow_ne_zero k c.ok.2.2.2.1) (sub_eq_zero.1 e)
theorem j_homogeneous_polynomial_eval {κ : Type} {j : ℕ} {θ θ' : vec_2 D.n ℝ → κ → ℂ} {P : MvPolynomial κ ℂ} (h : K.flat_up_to_order c k θ θ') (p : P.IsHomogeneous j) :
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ)) := by
  obtain ⟨S, m, o⟩ := ring K c
  have e : ∀ (θ : vec_2 D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (K.hat (k * j) fun y => MvPolynomial.eval (θ y) P) =
      fun q => MvPolynomial.eval (fun i => K.hat k (θ · i) q) P := fun θ P p => funext fun q =>
    (congrArg (· * _) (pow_mul _ _ _)).trans (hom p _ _)
  rw [matrix_inverse_data.J, e θ P p, e θ' _ (p.map _), ← m]
  clear p
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.map_C, MvPolynomial.eval_C]; exact o a
  | add P Q a b => simp only [map_add]; exact add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]; exact mul_mem a ((m _ _).2 (h i))

variable (property_N : structural_axioms) (ch : arc_relation_property)
include property_N ch
omit K in
theorem map_compatibility_x : projector_pair_structure ((D.filter_add_step c.y).map c.σ) (D.filter_add_step c.y') c.h := by
  obtain ⟨hy, hy', a, -, e⟩ := c.ok
  have p : (D.filter_add_step c.y).map c.σ * (D.filter_add_step c.y).map c.σ = (D.filter_add_step c.y).map c.σ := by rw [← base_case_zero_index, p_composition_eq_inter hy]
  have q := p_composition_eq_inter hy'
  rw [mul_assoc] at e
  have t : ∀ y ∈ D.X, (D.filter_add_step y).trace = (D.filter_add_step D.y₀).trace := fun y h => by
    have := trace_invariance_under_conjugation_matrix_flow_and_coordinate_transform (M := 1) (E_relates_diag_y0_diag_y ch property_N h) (by rw [one_mul, p_composition_eq_inter zero_mem_V])
    rwa [mul_one, mul_nonsing_inv _ (E_relates_diag_y0_diag_y ch property_N h).u, mul_one, mul_one] at this
  have t' : ((D.filter_add_step c.y).map c.σ).trace = (D.filter_add_step c.y').trace := by
    obtain ⟨m, hm, -⟩ := P_idempotent (p_composition_eq_inter hy)
    rw [t _ hy', ← t _ hy, hm, ← map_natCast c.σ, ← hm]
    exact (map_sum c.σ _ _).symm
  generalize (D.filter_add_step c.y).map c.σ = P at *
  generalize D.filter_add_step c.y' = Q at *
  obtain ⟨m, h1, h2⟩ := P_idempotent (A := Q - c.h * (P * (c.h⁻¹ * Q))) (by
    have e' : ∀ X, Q * (c.h * (P * X)) = c.h * (P * X) := fun X => by rw [← mul_assoc c.h, ← mul_assoc, e]
    simp only [mul_sub, sub_mul, mul_assoc, q, e', nonsing_inv_mul_cancel_left _ _ a.1, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.matrix_mul_right_cancel p, sub_self, sub_zero])
  rw [trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, e, trace_mul_comm,
    nonsing_inv_mul_cancel_left _ _ a.1, t', sub_self] at h1
  exact ⟨a.1, p, q, e, (nonsing_inv_mul_cancel_left _ _ a.1).symm.trans
    (congrArg (c.h⁻¹ * ·) (sub_eq_zero.1 (h2 (Nat.cast_eq_zero.1 h1.symm))).symm)⟩
omit c in
theorem special_theta_set (hy : y ∈ D.X) : D.filter_add_step y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.filter_add_step y) = D.filter_add_step y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := star_matrix_relations K
  have b : D.filter_add_step D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.filter_add_step D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (E_relates_diag_y0_diag_y ch property_N hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_symm_c ch property_N hy,
      mul_nonsing_inv_cancel_left _ _ (E_relates_diag_y0_diag_y ch property_N hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.filter_add_step _), (p_adic_lift_bound ch property_N hy).2.2, b, q]
theorem param_matrix : c.h * (E D c.y * K.B.map star).map c.σ =
    E D c.y' * K.B.map star * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ) := by
  rw [← (special_theta_set K property_N ch c.ok.1).1, base_case_zero_index _ (D.filter_add_step _), Matrix.mul_assoc _ c.h, ← Matrix.mul_assoc c.h, ← (map_compatibility_x c property_N ch).a,
    Matrix.mul_assoc (D.filter_add_step _), ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (_ * K.B.map star),
    (special_theta_set K property_N ch c.ok.2.1).2.1]
theorem inverse_gauge_exists : ∃ d : compatible_data D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧
    c.σ (K.lam d) * K.lam c = 1 ∧ (∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧ (∀ x, d.τ (c.τ x) = x) ∧ ∀ x, c.τ (d.τ x) = x := by
  obtain ⟨hy, hy', a, s, -⟩ := c.ok
  let d : compatible_data D := ⟨c.σ.symm, c.y', c.y, c.h⁻¹.map c.σ.symm, c.σ.symm c.s⁻¹, hy', hy,
    invertibility_preserved_under_map (c.σ.symm : ℂ →+* ℂ) (stability_inverse a (mul_nonsing_inv _ a.1)), (map_ne_zero _).2 (inv_ne_zero s), by
      have := congrArg (·.map c.σ.symm) (map_compatibility_x c property_N ch).b
      simp only [base_case_zero_index] at this
      rwa [show ((D.filter_add_step c.y).map c.σ).map c.σ.symm = D.filter_add_step c.y from ring_equiv_map_symm_map_id c.σ.symm _, ← mul_assoc] at this⟩
  have t1 : ∀ x, d.τ (c.τ x) = x := fun x => Prod.ext (c.σ.symm_apply_apply _) ((ring_equiv_preserves_matrix_vector_product _ _ _).symm.trans (by
    show _ ∘ (c.h⁻¹ *ᵥ c.h *ᵥ _) = _
    rw [mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
    exact funext fun i => c.σ.symm_apply_apply _))
  have t2 : ∀ x, c.τ (d.τ x) = x := fun x => Prod.ext (c.σ.apply_symm_apply _) (by
    show c.h *ᵥ (c.σ ∘ (c.h⁻¹.map c.σ.symm *ᵥ _)) = _
    rw [ring_equiv_preserves_matrix_vector_product, ring_equiv_map_symm_map_id, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]
    exact funext fun i => c.σ.apply_symm_apply _)
  refine ⟨d, rfl, rfl, rfl, rfl, ?_, fun k f f' => ?_, t1, t2⟩
  · show c.σ (c.σ.symm c.s⁻¹ * (K.A.map star * c.h⁻¹.map c.σ.symm * (E D c.y' * K.B.map star).map c.σ.symm).det) *
      (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) = 1
    rw [map_mul, c.σ.apply_symm_apply, mul_mul_mul_comm, inv_mul_cancel₀ s, one_mul, c.σ.map_det, ← det_mul,
      RingEquiv.mapMatrix_apply, base_case_zero_index, base_case_zero_index, ring_equiv_map_symm_map_id, ring_equiv_map_symm_map_id, Matrix.mul_assoc, ← param_matrix K c property_N ch, Matrix.mul_assoc,
      ← Matrix.mul_assoc c.h⁻¹, nonsing_inv_mul _ a.1, Matrix.one_mul, ← base_case_zero_index, (special_theta_set K property_N ch hy).2.2, reflexivity, det_one]
  rw [jet_equiv_characterization, jet_equiv_characterization]
  refine ⟨fun ⟨p, q, h⟩ => ⟨q, p, fun w => c.σ.injective ?_⟩, fun ⟨q, p, h⟩ => ⟨p, q, fun w => ?_⟩⟩
  · show c.σ (c.σ.symm _) = c.σ (c.σ.symm c.s⁻¹ ^ k * pair_element K _ k f c.y)
    rw [map_mul, map_pow, h, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := c.τ ∘ d.τ) t2, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ s, one_pow, one_mul]
  · have : c.σ (c.σ.symm (pair_element K _ k f' c.y')) = c.σ (c.σ.symm c.s⁻¹ ^ k * pair_element K _ k f c.y) := congrArg c.σ (h (w.map c.τ))
    rw [map_mul, map_pow, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := d.τ ∘ c.τ) t1] at this
    rw [this, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ s, one_pow, one_mul]
theorem gauge_composition (d : compatible_data D) (e : d.y = c.y') : ∃ e : compatible_data D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧
    e.h = d.h * c.h.map d.σ ∧ e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'' := by
  refine ⟨⟨c.σ.trans d.σ, c.y, d.y', d.h * c.h.map d.σ, d.σ c.s * d.s, c.ok.1, d.ok.2.1,
    unit_product d.ok.2.2.1 (invertibility_preserved_under_map (d.σ : ℂ →+* ℂ) c.ok.2.2.1), mul_ne_zero ((map_ne_zero _).2 c.ok.2.2.2.1) d.ok.2.2.2.1, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, ?_, fun k f f' f'' => ?_⟩
  · show _ * ((D.filter_add_step c.y).map c.σ).map d.σ = _ * ((D.filter_add_step c.y).map c.σ).map d.σ
    rw [mul_assoc, mul_assoc, ← base_case_zero_index, ← (map_compatibility_x c property_N ch).a, base_case_zero_index _ (D.filter_add_step _), ← e, ← mul_assoc d.h, ← mul_assoc, (map_compatibility_x d property_N ch).a]
  · show d.σ c.s * d.s * (K.A.map star * (d.h * c.h.map d.σ) * ((E D c.y * K.B.map star).map c.σ).map d.σ).det =
      d.σ (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) *
        (d.s * (K.A.map star * d.h * (E D d.y * K.B.map star).map d.σ).det)
    rw [map_mul, mul_mul_mul_comm, d.σ.map_det, mul_comm (det _), ← det_mul, RingEquiv.mapMatrix_apply,
      Matrix.mul_assoc (_ * d.h), ← base_case_zero_index, e, ← param_matrix K c property_N ch, base_case_zero_index _ c.h]
    simp only [Matrix.mul_assoc]
  · rw [jet_equiv_characterization, jet_equiv_characterization, jet_equiv_characterization]
    refine fun ⟨p, _, h⟩ ⟨_, q, h'⟩ => ⟨p, q, fun w => ?_⟩
    rw [e] at h'
    show d.σ (c.σ (pair_element K w k f c.y)) = (d.σ c.s * d.s) ^ k * pair_element K _ k f'' d.y'
    rw [h, map_mul, map_pow, h', List.map_map, mul_pow, mul_assoc]
    congr 4
    exact funext fun x => Prod.ext rfl ((congrArg (d.h *ᵥ ·) (ring_equiv_preserves_matrix_vector_product _ _ _)).trans (mulVec_mulVec _ _ _))
theorem trivial_sigma_J_relation (galois_span : N.spectral_data_statement) (e : c.σ = .refl ℂ) : is_fixed_point_condition D c.h c.y c.y' ∧
    ∀ k f', analytic_at_point_galois_descent_framework D f' c.y' → K.J c k (K.lam c ^ k • rescaled_function D c.h k f') f' := by
  have m := map_compatibility_x c property_N ch
  obtain ⟨σ, y, y', G, s, hy, hy', a, s0, o⟩ := c
  obtain rfl : σ = .refl ℂ := e
  obtain ⟨d1, d2⟩ : D.pm y * G⁻¹ * D.pm y' = D.pm y * G⁻¹ ∧ D.pm y' * G * D.pm y = D.pm y' * G := pm_map_sigma_mul_G_identity (RingHom.id ℂ) a m
  have q : N.matrix_regularity_and_sqrt.mod_p_map (ad D.L ℂ (G *ᵥ unit_conjugate y)) = G * D.pm y * G⁻¹ :=
    (mul_nonsing_inv_cancel_right G _ a.1).symm.trans (congrArg (· * G⁻¹) (N.matrix_regularity_and_sqrt.neg_sqrt_intertwines (a.2 _).symm))
  have t : is_fixed_point_condition D G y y' := ⟨hy', N.matrix_regularity_and_sqrt.pos_sqrt_vec_eigen_one (N.matrix_regularity_and_sqrt.to_module_map (N.matrix_regularity_and_sqrt.uniform_ball hy') (by
    rw [q, mul_assoc G, mul_assoc G]
    exact congrArg _ d1) (by
      rw [q, ← mul_assoc, ← mul_assoc]
      exact (congrArg (· * G⁻¹) d2).trans (mul_nonsing_inv_cancel_right G _ a.1)))⟩
  refine ⟨t, fun k f' h => ?_⟩
  have C := cast_to_complex property_N ch galois_span D K G a
  rw [jet_equiv_characterization]
  refine ⟨smul_preserves_domain_condition ((C y hy y' t).2.2.2 k f' h).1 _, h, fun w => (hat_eval_smul_homogeneity K hy ((C y hy y' t).2.2.2 k f' h).1 _ w).trans ?_⟩
  have n := nonvanishing_on_orbit ch property_N hy a t
  have := (analytic_map_subring_closure (V := K.V) (σ := .refl ℂ) (τ := fun x => (x.1, G *ᵥ x.2)) (p := (1, K.cd y)) (p' := ((D.twisted_determinant G y)⁻¹, K.cd y'))
    {b | ∃ u, analytic_at_point_galois_descent_framework D u y' ∧ b = (K.hat k (rescaled_function D G k u), K.hat k u)} (by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := ((C y hy y' t).2.2.2 k u hu).1
      have h2 := hat_k_vector_field_identity K (k := k) hy' hu (D.twisted_determinant G y)⁻¹
      refine ⟨hat_analytic_at_cd K hy h1 _, hat_analytic_at_cd K hy' hu _, ?_, fun x => ⟨_, Subring.subset_closure ⟨_, hat_k_analytic_converse K hy' (inv_ne_zero n)
        ((frechet_deriv_analytic (V_analytic_at K) (hat_analytic_at_cd K hy' hu _)).congr (h2 (x.1, G *ᵥ x.2))), rfl⟩,
          (hat_k_vector_field_identity K hy h1 _ x).trans (hat_local_agreement K hy ?_ _), h2 _⟩⟩
      · show 1 ^ k * rescaled_function D G k u (K.pt (K.cd y)) = _ ^ k * u (K.pt (K.cd y'))
        rw [(K.bij.2 y hy).2.1, (K.bij.2 y' hy').2.1, rescaled_function, (C y hy y' t).1, one_pow, one_mul, inv_pow, div_eq_inv_mul]
      · obtain ⟨φ, hu⟩ := hu
        filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((C y hy y' t).2.1 _ (structure_lt_m.Z_satisfies_relation ch hu hy')),
          self_mem_nhdsWithin] with z r hz
        rw [Pi.add_apply, ((C z hz _ (r a).1).2.2.2 k u ⟨φ, (r a).2.2⟩).2]
        simp only [rescaled_function, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc])
    _ (Subring.subset_closure ⟨f', h, rfl⟩)).2.2 w
  refine (congrArg₂ (· ^ k * ·) (congrArg (s * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (det_times_eigenvalue_product_one K G y).symm))
    (this.trans (scaling K hy' h _ _))).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel_right₀ n]
  rfl

omit K c in
theorem main_existence_result_matrix_flow_and_coordinate_transform (galois_span : N.spectral_data_statement) : jet_bundle_axioms := fun D K c => by
  obtain ⟨d, d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by, derivation_six_is_zero, t1, t2⟩ := inverse_gauge_exists K c property_N ch
  have sc : Function.Surjective c.τ := fun x => ⟨_, t2 x⟩
  refine ⟨right_ne_zero_of_mul_eq_one complex_sum_bounded_by, ⟨Function.LeftInverse.injective t1, sc⟩,
    index_type_constructor (c.σ : ℂ →+* ℂ) c.ok.1 c.ok.2.2.1 (map_compatibility_x c property_N ch), fun k f f' h => ?_, fun _ _ _ _ _ _ => j_homogeneous_polynomial_eval K c, fun t n => ?_,
    ⟨d, d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by, derivation_six_is_zero⟩, gauge_composition K c property_N ch, fun e => ?_, fun G a y hy y' t => ?_⟩
  · obtain ⟨S, m, o⟩ := ring K c
    refine ⟨((jet_equiv_characterization K c).1 h).1, ((jet_equiv_characterization K c).1 h).2.1, ?_, fun _ => j_local_agreement K c sc h, fun l g g' a h' => ⟨?_, ?_⟩⟩
    · have : c.σ (1 ^ k * f (K.pt (K.cd c.y))) = c.s ^ k * f' (K.pt (K.cd c.y')) := h.2.2 []
      rwa [(K.bij.2 _ c.ok.1).2.1, (K.bij.2 _ c.ok.2.1).2.1, one_pow, one_mul] at this
    · have e : ∀ f g : function_fin_to_complex D, K.hat (k + l) (f * g) = K.hat k f * K.hat l g := fun f g => funext fun q =>
        (congrArg (· * _) (pow_add _ _ _)).trans (mul_mul_mul_comm _ _ _ _)
      rw [matrix_inverse_data.J, e, e]
      exact (m _ _).1 (mul_mem ((m _ _).2 h) ((m _ _).2 h'))
    · rintro rfl
      have e : ∀ (a : ℂ) (f g : function_fin_to_complex D), K.hat k (a • f + g) = (fun _ => a) * K.hat k f + K.hat k g := fun a f g =>
        funext fun q => (mul_add _ _ _).trans (congrArg (· + _) (mul_left_comm _ _ _))
      rw [matrix_inverse_data.J, e, e]
      exact (m _ _).1 (add_mem (mul_mem (o a) ((m _ _).2 h)) ((m _ _).2 h'))
  · refine ⟨⟨c.σ, c.y, c.y', c.h, c.s * t, c.ok.1, c.ok.2.1, c.ok.2.2.1, mul_ne_zero c.ok.2.2.2.1 n, c.ok.2.2.2.2⟩,
      rfl, rfl, rfl, rfl, rfl, fun k f f' => ?_⟩
    have e : ∀ (h : analytic_at_point_galois_descent_framework D f' c.y') w, (c.s * t) ^ k * pair_element K w k f' c.y' = c.s ^ k * pair_element K w k (t ^ k • f') c.y' :=
      fun h w => by rw [hat_eval_smul_homogeneity K c.ok.2.1 h, mul_pow, mul_assoc]
    rw [jet_equiv_characterization, jet_equiv_characterization]
    refine ⟨fun ⟨p, q, h⟩ => ⟨p, smul_preserves_domain_condition q _, fun w => (h w).trans (e q _)⟩, fun ⟨p, q, h⟩ => ?_⟩
    have q' := smul_preserves_domain_condition q (t ^ k)⁻¹
    rw [inv_smul_smul₀ (pow_ne_zero k n)] at q'
    exact ⟨p, q', fun w => (h w).trans (e q' _).symm⟩
  · obtain ⟨t, h⟩ := trivial_sigma_J_relation K c property_N ch galois_span e
    refine ⟨t, fun k f f' => ⟨fun j => ?_, fun ⟨p, q⟩ => analytic_equivariance.congr (h k f' p) (hat_local_agreement K c.ok.1 q.symm _) .rfl⟩⟩
    have p := ((jet_equiv_characterization K c).1 j).2.1
    exact ⟨p, d3 ▸ (j_local_agreement K d (fun x => ⟨_, t1 x⟩) ((derivation_six_is_zero _ _ _).1 j)).1 ((derivation_six_is_zero _ _ _).1 (h k f' p))⟩
  · have n := nonvanishing_on_orbit ch property_N hy a t
    exact ⟨⟨.refl ℂ, y, y', G, (D.twisted_determinant G y)⁻¹, hy, t.1, a, inv_ne_zero n, (mul_assoc _ _ _).trans (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.map_submodule_by_linear hy a t).a⟩,
      rfl, rfl, rfl, rfl, (congrArg (_ * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (det_times_eigenvalue_product_one K G y).symm)).trans
        (inv_mul_cancel₀ n)⟩

end almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform
