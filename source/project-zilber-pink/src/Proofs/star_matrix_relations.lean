import Proofs.analytic_flow_approximation
import Proofs.analytic_chart_zero_product
import Proofs.bounded_function_subalgebra
import Proofs.entrywise_matrix_regularity
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.S
open Matrix Complex Filter Topology MvPolynomial
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (E symplectic_family_condition E_relates_diag_y0_diag_y p_adic_lift_bound gamma_decomposition_galois_analytic_approximation group_action_preserves_subset zero_mem_V)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) {x y : vec_2 D.n ℝ} {f : function_fin_to_complex D} {k m r : ℕ} {S : Set (vec_2 D.n ℝ)} {s : ℂ}

theorem star_matrix_relations : D.filter_add_step D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.ad_orthogonality.2.symm).trans Matrix.map_mul),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
      ((congrArg (·.map (starRingEnd ℂ)) K.ad_orthogonality.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, N.matrix_regularity_and_sqrt.ad_map_eq, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul,
    map_sub, conj_I, conj_ofReal, map_inv₀, map_ofNat]
  ring
def differential_matrix_data (S : Set (vec_2 D.n ℝ)) : Set (ℂ × (Fin K.N → ℂ)) := {0}ᶜ ×ˢ (K.cd '' S)
theorem D_DX : growth_bound_structure D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem nonzero_cd_image_in_nhds (h : growth_bound_structure D S) (hx : x ∈ S) (s0 : s ≠ 0) : differential_matrix_data K S ∈ 𝓝 (s, K.cd x) := prod_mem_nhds (isOpen_ne.mem_nhds s0)
  ((((Ab.chart_tendsto_point K.tochart_data_structure (h x hx).1).eventually (h x hx).2).and (K.op.1.eventually_mem (K.bij.2 x (h x hx).1).1)).mono
    fun v a => ⟨_, a.1, (K.bij.1 v a.2).2⟩)
def alternating_bilinear_form_siegel_parabolic_covering (L : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : ℂ := q.1⁻¹ * (L * K.special_theta_set q).det
def hat_predicate (Q : hermitian_complex_structure D.n r) (k m : ℕ) (σ : ℂ →+* ℂ) (h : sq_matrix D.n ℂ) (θ : vec_2 D.n ℝ → Fin r → ℂ) (G : vec_2 D.n ℝ → sq_matrix D.n ℂ)
    (ω : Matrix (Fin K.N) (Fin D.n) ℂ → ℂ) (q : ℂ × (Fin K.N → ℂ)) : Prop :=
  zeta_measure_structure Q D.L.c (K.B.map star) k σ (fun i => K.hat k (θ · i) q) (of fun i j => K.hat (k * m) (G · i j) q)
    (fun l i => dvd_map K.V (0, h *ᵥ Pi.single l 1) (K.hat k (θ · i)) q)
    (fun l i j => dvd_map K.V (0, h *ᵥ Pi.single l 1) (K.hat (k * m) (G · i j)) q) ω
theorem hat_linear_in_z (minimal_bound_implies_main : structure_full_axioms) (z : vec_2 D.n ℂ) : K.seminorm_vanishes_on_j k z f y = ∑ l, z l * K.seminorm_vanishes_on_j k (Pi.single l 1) f y :=
  (congrArg ((fderiv ℂ (K.hat k f) (1, K.cd y)).toLinearMap ∘ₗ ((minimal_bound_implies_main D K).2.1 (1, K.cd y)).1.mk' ∘ₗ LinearMap.inr ℂ ℂ _)
    (pi_eq_sum_univ' z)).trans (by simp only [map_sum, map_smul]; rfl)

section
variable (hy : y ∈ D.X)
include hy
theorem hat_eval_at_cd : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem hat_matrix_eval_at_cd (G : vec_2 D.n ℝ → sq_matrix D.n ℂ) : (of fun i j => K.hat k (G · i j) (s, K.cd y)) = s ^ k • G y :=
  Matrix.ext fun i j => hat_eval_at_cd K (f := (G · i j)) hy
theorem eval_at_cd : K.special_theta_set (s, K.cd y) = E D y * K.B.map star := congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
theorem hat_analytic_at_cd (h : analytic_at_point_galois_descent_framework D f y) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((Ab.analyticity_chart_equivalence K.tochart_data_structure hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem weight_pn_formula (minimal_bound_implies_main : structure_full_axioms) (h : analytic_at_point_galois_descent_framework D f y) (z : ℂ × vec_2 D.n ℂ) :
    dvd_map K.V z (K.hat k f) (s, K.cd y) = s ^ k * (k * z.1 * f y + K.seminorm_vanishes_on_j k z.2 f y) :=
  (((((minimal_bound_implies_main D K).2.2.2.2 y hy).2 s).2 k f).2 h z).self_of_nhds.trans (hat_eval_at_cd K hy)
theorem exp_formula_for_cube_neg_self (minimal_bound_implies_main : structure_full_axioms) (h : analytic_at_point_galois_descent_framework D f y) (g : sq_matrix D.n ℂ) :
    dvd_map K.V (1, g *ᵥ 0) (K.hat k f) (s, K.cd y) = k * K.hat k f (s, K.cd y) := by
  rw [weight_pn_formula K hy minimal_bound_implies_main h, hat_eval_at_cd K hy, hat_linear_in_z K minimal_bound_implies_main]
  simp [mul_left_comm]
theorem hat_sum_identity (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (it : analytic_function_axioms) (minimal_bound_implies_main : structure_full_axioms) (cast_to_complex : trivial_spectrum) {γ : gl_int D.n} (a : preserves_structure D.L D.y₀ γ) {ι : Type} [Fintype ι]
    {u : ι → function_fin_to_complex D} {c : ι → ℂ} (hf : f ∈ D.tempered_analytic_functions) (hu : ∀ i, u i ∈ D.tempered_analytic_functions)
    (e : ∀ x ∈ D.X, f (multiplicative_action_instance γ x) = D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k * ∑ i, c i * u i x) (G : sq_matrix D.n ℂ) (b : Fin D.n) :
    ∑ l, (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ m • (integer_cast_bound_at_level D γ * G)) l b * K.seminorm_vanishes_on_j k (Pi.single l 1) f (multiplicative_action_instance γ y) =
      D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ (m + k) * ∑ i, c i * ∑ l, G l b * K.seminorm_vanishes_on_j k (Pi.single l 1) (u i) y := by
  have t := fun x hx => cast_to_complex D K _ (gamma_decomposition_galois_analytic_approximation a).1 x hx _ ((gamma_decomposition_galois_analytic_approximation a).2.2 x hx)
  have n := fun x hx => pow_ne_zero k (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x (y := x) cn a hx).1
  have q : K.seminorm_vanishes_on_j k (G · b) (rescaled_function D (integer_cast_bound_at_level D γ) k f) y = ∑ i, c i * K.seminorm_vanishes_on_j k (G · b) (u i) y :=
    singletons_iInf (fun i => hat_analytic_at_cd K hy ((it D _).1.1 (hu i).1 y hy)) (Eventually.mono (nonzero_cd_image_in_nhds K D_DX hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      simp only [hat_eval_at_cd K hx, rescaled_function, (t x hx).1, e x hx, mul_div_cancel_left₀ _ (n x hx), Finset.mul_sum _ _ (s ^ k),
        mul_left_comm (s ^ k)])) _
  rw [((t y hy).2.2.2 k f ((it D _).1.1 hf.1 _ (group_action_preserves_subset a hy))).2, rescaled_function, (t y hy).1, div_eq_iff (n y hy), hat_linear_in_z K minimal_bound_implies_main] at q
  simp only [hat_linear_in_z K minimal_bound_implies_main (G · b)] at q
  rw [pow_add, mul_assoc, mul_comm (_ ^ k), ← q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
variable (ch : N.arc_relation_property) (property_N : N.structural_axioms)
include ch property_N
theorem special_theta_set : D.filter_add_step y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.filter_add_step y) = D.filter_add_step y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := star_matrix_relations K
  have b : D.filter_add_step D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.filter_add_step D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (E_relates_diag_y0_diag_y ch property_N hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_symm_c ch property_N hy,
      mul_nonsing_inv_cancel_left _ _ (E_relates_diag_y0_diag_y ch property_N hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.filter_add_step _), (p_adic_lift_bound ch property_N hy).2.2, b, q]
theorem lifted_char_poly_eval {G : sq_matrix D.n ℂ} (h : (1 - D.filter_add_step y) * G * D.filter_add_step D.y₀ = 0) :
    G * K.B.map star = E D y * K.B.map star * (K.A.map star * G * K.B.map star) := by
  have e := congrArg (· * K.B.map star) h
  simp only [(star_matrix_relations K).1, Matrix.mul_assoc, (star_matrix_relations K).2, Matrix.mul_one, Matrix.zero_mul, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_zero] at e
  rw [Matrix.mul_assoc (K.A.map star), e, ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (E D y * _), (special_theta_set K hy ch property_N).2.1]
end

theorem filtration_matroid (ch : N.arc_relation_property) (property_N : N.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : F.theta_abelian_variety_heights) (embed_to_r_vector : matrix_entrywise_analytic_complex_structure_analytic_matrices.equivariance_of_matrix_family) (it : analytic_function_axioms) (minimal_bound_implies_main : structure_full_axioms) (cast_to_complex : trivial_spectrum) : uniform_growth_bound := by
  intro D K k r θ bs
  have ia := fun γ h => (((lv D 3).1 γ).1 h).1
  have d1 : ∀ γ ∈ D.tag_of 3, (integer_cast_bound_at_level D γ).det = 1 := fun γ h => det_is_involution γ (((lv D 3).1 γ).1 h).2
  have theta_specialization := fun j (f : function_fin_to_complex D) (a : f ∈ symplectic_family_condition D) (b : ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X, f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ (k * j) * f y) =>
    bs.2.2.2.2 j f ⟨a, b⟩
  have h1 := fun m G (h : embedding_data_multivariate_system_framework D (k * m) G) => theta_specialization (m * D.n) _ (det_adjugate_in_subalgebra h.1).1 fun γ a y b => by
    simp only [(h.2 y b).2 γ a, det_smul, det_mul, d1 γ a, one_mul, Fintype.card_fin, ← pow_mul, mul_assoc]
  have good_dim := (minimal_bound_implies_main D K).2.2.2.1
  refine ⟨?_, fun m G h => ?_⟩
  · choose P _ hP using fun a : {a : ℕ × (vec_2 D.n ℝ → sq_matrix D.n ℂ) // embedding_data_multivariate_system_framework D (k * a.1) a.2} => h1 _ _ a.2
    obtain ⟨T, t1, t2⟩ := diophantine_union P
    refine ⟨_, t1.image Subtype.val, fun _ ⟨a, _, e⟩ => e ▸ a.2, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 (embed_to_r_vector D 3 three_pos dvd_rfl y hy)
    obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := hm (k * m) (Nat.le_mul_of_pos_left m bs.2.1)
    obtain ⟨a, u, v⟩ := t2 (θ y) ⟨(m, G), g1, eta2_over_eta3_cubed⟩ ((hP _ y hy).symm.trans_ne g2)
    exact ⟨a, ⟨a, u, rfl⟩, (hP a y hy).trans_ne v⟩
  have reduction_coordinate_height_dichotomy := fun j w (F : vec_2 D.n ℝ → sq_matrix D.n ℂ) (e : k * j = k * m * (D.n - 1) + w) (a : ∀ i j, (F · i j) ∈ symplectic_family_condition D)
      (b : ∀ y ∈ D.X, ∀ γ ∈ D.tag_of 3, F (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w • (integer_cast_bound_at_level D γ * F y)) i l =>
    theta_specialization j (fun y => ((G y).adjugate * F y) i l) (map_finset_sum_matrix ((det_adjugate_in_subalgebra h.1).2 i) fun p => a p l) fun γ u y v => by
      simp only [(h.2 y v).2 γ u, b y v γ u, adjugate_smul, adjugate_mul_distrib, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc (G y).adjugate, ← Matrix.mul_assoc (integer_cast_bound_at_level D γ).adjugate, adjugate_mul, d1 γ u, one_smul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, e]
      ring
  refine ⟨h1 m G h, theta_specialization _ _ (pow_mem (det_adjugate_in_subalgebra (F := fun y => K.A.map star * G y * K.B.map star) fun i j => map_finset_sum_matrix
    (fun l => map_finset_sum_matrix (fun _ => (symplectic_family_condition D).algebraMap_mem _) fun p => h.1 p l) fun _ => (symplectic_family_condition D).algebraMap_mem _).1 k)
    fun γ u y v => ?_, fun a => ⟨fun i => theta_specialization _ _ (map_finset_sum_matrix (fun l => h.1 l a) fun l => good_dim _ _ _ (bs.2.2.1 i).1) fun γ u y v => ?_,
      fun i j => ?_⟩⟩
  · have e : K.A.map star * (integer_cast_bound_at_level D γ * G y) * K.B.map star =
        K.A.map star * integer_cast_bound_at_level D γ * E D y * K.B.map star * (K.A.map star * G y * K.B.map star) := by
      simpa only [Matrix.mul_assoc] using congrArg (K.A.map star * integer_cast_bound_at_level D γ * ·) (lifted_char_poly_eval K v ch property_N (h.2 y v).1)
    show (K.A.map star * G (multiplicative_action_instance γ y) * K.B.map star).det ^ k = _ * (K.A.map star * G y * K.B.map star).det ^ k
    rw [(h.2 y v).2 γ u, Matrix.mul_smul, Matrix.smul_mul, det_smul, e, det_mul, ← ((minimal_bound_implies_main D K).2.2.2.2 y v).1, Fintype.card_fin]
    ring
  · simp only [(h.2 y v).2 γ u]
    simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul, Nat.mul_succ] using hat_sum_identity K v cn it minimal_bound_implies_main cast_to_complex (ia γ u)
      (u := fun _ : Unit => (θ · i)) (c := fun _ => 1) (bs.2.2.1 i).1 (fun _ => (bs.2.2.1 i).1) (fun x hx => by
        rw [Fintype.sum_unique, one_mul]
        exact (bs.2.2.1 i).2 γ u x hx) (G y) a
  have e : k * (m * (D.n + 1)) = k * m * (D.n - 1) + (k * m + k * m) := by
    rw [show D.n + 1 = D.n - 1 + 2 by have := a.pos; omega]
    ring
  refine ⟨reduction_coordinate_height_dichotomy _ _ _ e (fun i j => map_finset_sum_matrix (fun l => h.1 l a) fun l => good_dim _ _ _ (h.1 i j)) (fun y v γ u => Matrix.ext fun i j => ?_) i j,
    ?_, fun m' G' h' => reduction_coordinate_height_dichotomy _ _ G' (by ring) h'.1 (fun y v => (h'.2 y v).2) i j⟩
  · simp only [(h.2 y v).2 γ u]
    exact hat_sum_identity K v cn it minimal_bound_implies_main cast_to_complex (ia γ u) (h.1 i j) (fun p => h.1 p j)
      (fun x hx => congrFun (congrFun ((h.2 x hx).2 γ u) i) j) (G y) a
  · simp only [Matrix.mul_assoc]
    refine reduction_coordinate_height_dichotomy _ _ (fun y => ad D.L ℂ (G y · a) * G y) e (N.matrix_regularity_and_sqrt.matrix_entrywise_polynomial_growth_bound.mul (N.matrix_regularity_and_sqrt.is_polynomial_function_analytic_geometry_and_lie_algebra.ad fun l => h.1 l a) h.1) (fun y v γ u => ?_) i j
    simp only [(h.2 y v).2 γ u]
    refine (congrArg (· * _) (L.ad_smul_linear_bilinear_symplectic_bounds _ (integer_cast_bound_at_level D γ *ᵥ (G y · a)))).trans ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← Matrix.mul_assoc, (gamma_decomposition_galois_analytic_approximation (ia γ u)).1.2]

variable {θ : vec_2 D.n ℝ → Fin r → ℂ} {G : vec_2 D.n ℝ → sq_matrix D.n ℂ}
theorem unique_solution_bound (ch : N.arc_relation_property) (property_N : N.structural_axioms) (it : analytic_function_axioms) (minimal_bound_implies_main : structure_full_axioms) (witt_trunc_lift : uniform_growth_bound) (bs : cartan_matrix_condition 3 k θ) (h : embedding_data_multivariate_system_framework D (k * m) G) :
    (∀ x ∈ D.X, (∀ i, analytic_at_point_galois_descent_framework D (θ · i) x) ∧ ∀ a b, analytic_at_point_galois_descent_framework D (G · a b) x) ∧
      ∃ Q : hermitian_complex_structure D.n r, ∀ q ∈ differential_matrix_data K D.X, hat_predicate K Q k m (.id ℂ) 1 θ G (alternating_bilinear_form_siegel_parabolic_covering K · q) q := by
  have h0 := fun x hx => And.intro (fun i => (it D _).1.1 (bs.2.2.1 i).1.1 x hx) fun a b => (it D _).1.1 (h.1 a b).1 x hx
  obtain ⟨⟨poly_q, a1, bound_iterated⟩, ⟨lie_adjoint_and_bilinear_forms, a2, k_leq_R_bound⟩, c⟩ := (witt_trunc_lift D K k r θ bs).2 m G h
  choose gaussian_sum_period_domain a3 card_le_two_pow_T using fun a => (c a).1
  choose least_value_vanishing a_le_t_minus_invR_times_J_with_Q block_matrix_assembly using fun a i j => ((c a).2 i j).1
  choose almost_finite_zeros ackermann_bound_by_A le_two_pow_T using fun a i j => ((c a).2 i j).2.1
  refine ⟨h0, ⟨poly_q, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain, least_value_vanishing, almost_finite_zeros⟩, ?_⟩
  rintro ⟨s, _⟩ ⟨s0, y, hy, rfl⟩
  simp only [hat_predicate, alternating_bilinear_form_siegel_parabolic_covering, hat_eval_at_cd K hy, eval_at_cd K hy, weight_pn_formula K hy minimal_bound_implies_main ((h0 y hy).1 _), weight_pn_formula K hy minimal_bound_implies_main ((h0 y hy).2 _ _), one_mulVec,
    mul_zero, zero_mul, zero_add]
  refine zeta_measure_structure.smul (Q := ⟨poly_q, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain, least_value_vanishing, almost_finite_zeros⟩) (t := θ y) (g := G y) (dt := fun l i => K.seminorm_vanishes_on_j k (Pi.single l 1) (θ · i) y)
    (dg := fun l i j => K.seminorm_vanishes_on_j (k * m) (Pi.single l 1) (G · i j) y) (ω := fun L => (L * (E D y * K.B.map star)).det)
    ⟨bound_iterated y hy, fun L => ?_, (card_le_two_pow_T · · y hy), (block_matrix_assembly · · · y hy), (le_two_pow_T · · · y hy)⟩ a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A s0
  show (L * G y * K.B.map star).det ^ k = eval (θ y) lie_adjoint_and_bilinear_forms * (L * (E D y * K.B.map star)).det ^ k
  rw [← k_leq_R_bound y hy, Matrix.mul_assoc L, lifted_char_poly_eval K hy ch property_N (h.2 y hy).1, ← Matrix.mul_assoc L, det_mul, mul_pow, mul_comm]

abbrev and_for_large_k (k m : ℕ) (θ : vec_2 D.n ℝ → Fin r → ℂ) (G : vec_2 D.n ℝ → sq_matrix D.n ℂ) (w : sq_matrix D.n ℂ) :=
  height_bind_le (fun i => K.hat k (θ · i)) (fun i j => K.hat (k * m) (G · i j)) w⁻¹
theorem zmod_char_group_homomorphism (minimal_bound_implies_main : structure_full_axioms) (Q : hermitian_complex_structure D.n r) (k m : ℕ) : ∃ R : ℂ × vec_2 D.n ℂ → _ → MvPolynomial (Fin r ⊕ (Fin D.n × Fin D.n) ⊕ Unit) ℂ,
    ∀ (σ : ℂ →+* ℂ) h θ G S (w : sq_matrix D.n ℂ), w.det = 1 → growth_bound_structure D S →
      (∀ x ∈ S, (∀ i, analytic_at_point_galois_descent_framework D (θ · i) x) ∧ ∀ a b, analytic_at_point_galois_descent_framework D (G · a b) x) → (∀ q ∈ differential_matrix_data K S, ∃ ω, hat_predicate K Q k m σ h θ G ω q) →
      ∀ s ≠ 0, ∀ x ∈ S, (G x).det ≠ 0 → ∀ j, AnalyticAt ℂ (and_for_large_k K k m θ G w j) (s, K.cd x) ∧ ∀ z : ℂ × vec_2 D.n ℂ,
        dvd_map K.V (σ z.1, (h * w) *ᵥ (σ ∘ z.2)) (and_for_large_k K k m θ G w j) =ᶠ[𝓝 (s, K.cd x)]
          fun q => eval₂ σ (and_for_large_k K k m θ G w · q) (R z j) := by
  refine (loc_product_form_transfer (E := ℂ × (Fin K.N → ℂ)) Q D.L.c (K.B.map star) k (k * m)).imp fun R hR σ h θ G S w w_of_EE_identity op ho property_B_monotone_in_R s s0 x hx d => ?_
  have hX := (op x hx).1
  simp only [← mulVec_mulVec]
  refine hR σ _ (fun z => K.V (z.1, h *ᵥ z.2)) _ _ w w_of_EE_identity
    (fun q => (((minimal_bound_implies_main D K).2.1 q).1.mk' ∘ₗ LinearMap.prodMap .id h.mulVecLin).isLinear) (fun i => hat_analytic_at_cd K hX ((ho x hx).1 i))
    (fun i j => hat_analytic_at_cd K hX ((ho x hx).2 i j)) ((congrArg det (hat_matrix_eval_at_cd K hX G)).trans_ne ((det_smul _ _).trans_ne
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d))) (Eventually.mono (nonzero_cd_image_in_nhds K op hx s0) fun q hq => ⟨property_B_monotone_in_R q hq, ?_⟩)
  obtain ⟨s, _⟩ := q
  obtain ⟨-, x, hx, rfl⟩ := hq
  exact ⟨fun i => exp_formula_for_cube_neg_self K (op x hx).1 minimal_bound_implies_main ((ho x hx).1 i) h, fun i j => exp_formula_for_cube_neg_self K (op x hx).1 minimal_bound_implies_main ((ho x hx).2 i j) h⟩
theorem pair_action_identity (z : ℂ × vec_2 D.n ℂ) : (RingHom.id ℂ z.1, (1 * 1 : sq_matrix D.n ℂ) *ᵥ (RingHom.id ℂ ∘ z.2)) = z :=
  Prod.ext rfl (by rw [mul_one, one_mulVec]; rfl)

end almost_complex_lattice_automorphic.galois_descent_framework.S
