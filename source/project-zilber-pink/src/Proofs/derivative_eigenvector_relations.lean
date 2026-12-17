import Proofs.analytic_derivations_independence
import Proofs.adjoint_map_lie_properties
import Proofs.adjoint_trace_form
import Proofs.operator_eigen_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)
namespace orbit_closure_filter
open almost_complex_lattice_automorphic.transcendence_degree Filter Topology
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {ξ v : vec_2 D.n ℂ} {a : ℂ}

theorem derivative_action_on_eigenvector_a (h : p_adic_condition y a v) : D.filter_add_step y *ᵥ v = -((2 : ℂ)⁻¹ * (I * a + a * a)) • v := by
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h]
  module
theorem fixes_I_eigenvector (h : p_adic_condition y I v) : D.filter_add_step y *ᵥ v = v := by
  rw [derivative_action_on_eigenvector_a h, I_mul_I]; module
theorem pm_fixed_implies_neg_I_eigen (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) : p_adic_condition y (-I) ξ := h ▸ pm_shifts_eigenvalue hy ξ
theorem cross_eigenvector_relations (h : p_adic_condition y (-I) ξ) (boolean_component_weight : p_adic_condition y I v) : D.filter_add_step y *ᵥ D.e2 ξ *ᵥ v = v ∧
    (1 - D.filter_add_step y - D.pm y) *ᵥ D.e2 ξ *ᵥ v = ad D.L ℂ ξ *ᵥ v := by
  have h1 := h.commutator_x boolean_component_weight
  have h2 := h.commutator_x h1
  have e : D.filter_add_step y + D.pm y = -(D.embed_right_real y * D.embed_right_real y) := by rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, sq]; module
  rw [neg_add_cancel] at h1 h2
  rw [add_zero] at h2
  constructor
  · rw [e2_action_expansion, mulVec_add, mulVec_add, mulVec_smul, fixes_I_eigenvector boolean_component_weight, derivative_action_on_eigenvector_a h1, derivative_action_on_eigenvector_a h2]; simp
  · rw [sub_sub, e, sub_neg_eq_add, add_mulVec, one_mulVec, ← mulVec_mulVec, e2_action_expansion]
    unfold p_adic_condition at boolean_component_weight h1 h2
    simp only [mulVec_add, mulVec_smul, boolean_component_weight, h1, h2, smul_smul, mul_assoc, neg_mul_neg, I_mul_I, zero_smul, mulVec_zero]
    module
theorem inj (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) (z : ∀ v, p_adic_condition y I v → ad D.L ℂ ξ *ᵥ v = 0) : ξ = 0 := by
  have w := pm_fixed_implies_neg_I_eigen hy h
  refine eq_zero_of_mulVec_eq_zero (L.M_nonsingular (R := ℂ) D.mem) (dotProduct_eq_zero _ fun u => ?_)
  have k : ∀ u, (D.embed_right_real y *ᵥ u) ⬝ᵥ transpose_relation D.L ℂ *ᵥ ξ = I * (u ⬝ᵥ transpose_relation D.L ℂ *ᵥ ξ) := fun u => by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, L.ad_skew_orthogonality, show ad D.L ℂ (unit_conjugate y) *ᵥ ξ = -I • ξ from w, mulVec_smul, dotProduct_smul]; simp
  have a1 : (D.filter_add_step y *ᵥ u) ⬝ᵥ transpose_relation D.L ℂ *ᵥ ξ = u ⬝ᵥ transpose_relation D.L ℂ *ᵥ ξ := by
    rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, neg_dotProduct, smul_dotProduct,
      add_dotProduct, smul_dotProduct, k (D.embed_right_real y *ᵥ u), k u]
    simp only [smul_eq_mul]
    linear_combination (-(u ⬝ᵥ transpose_relation D.L ℂ *ᵥ ξ)) * I_mul_I
  have a2 := k (D.filter_add_step y *ᵥ u)
  rw [a1, data_bundle_almost_complex_lattice_automorphic.embed_right_real, L.ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, L.ad_skew_orthogonality, neg_neg, L.ad_antisymmetric_simultaneous_diagonalization_lie, z _ (shifts_eigenvalue hy u), neg_zero, mulVec_zero,
    dotProduct_zero] at a2
  rw [dotProduct_comm]
  exact (mul_eq_zero.1 a2.symm).resolve_left I_ne_zero
theorem mem_open_map_mul (property_N : N.structural_axioms) (hx : x ∈ D.X) (h : D.pm x *ᵥ ξ = ξ) (t : D.structure_morphism_data ξ x y) :
    (∀ v, p_adic_condition x I v → p_adic_condition y I (D.e2 ξ *ᵥ v)) ∧ ∀ u, p_adic_condition y I u → p_adic_condition x I (D.e2 (-ξ) *ᵥ u) := by
  have w := pm_fixed_implies_neg_I_eigen hx h
  have ww : p_adic_condition y I (unit_conjugate y - D.e2 ξ *ᵥ unit_conjugate x) := t.2 ▸ shifts_eigenvalue t.1 _
  have c : D.e2 ξ * D.embed_right_real x = (D.embed_right_real y - ad D.L ℂ (unit_conjugate y - D.e2 ξ *ᵥ unit_conjugate x)) * D.e2 ξ := by
    rw [ad_subtractive_simultaneous_diagonalization_lie, data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, sub_sub_cancel]
    exact ((property_N D).1 ξ (((property_N D).2.2 x hx).2.1 ξ h)).2 _
  refine ⟨fun v boolean_component_weight => ?_, fun u hu => ?_⟩
  · refine group_action_analytic_solution.polynomial_data_structure.matrix_right_inverse (E := (D.embed_right_real y).mulVecLin) (W := (ad D.L ℂ (unit_conjugate y - D.e2 ξ *ᵥ unit_conjugate x)).mulVecLin) I_mul_I
      (fun u => ?_) (fun u => ?_) ?_ <;> simp only [mulVecLin_apply]
    · rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, uniform_ball t.1, neg_mulVec]
    · rw [mulVec_mulVec, ww.shift, add_mulVec, smul_mulVec, mulVec_mulVec]
    · rw [← mulVec_smul, ← show D.embed_right_real x *ᵥ v = I • v from boolean_component_weight, mulVec_mulVec v (D.e2 ξ), c, ← mulVec_mulVec, sub_mulVec,
        sub_sub_cancel]
  · have z := p_adic_condition.integrable_zero_2 t.1 2 (ww.commutator_x hu) (by push_cast; ring) (by norm_num)
    have : D.embed_right_real x * D.e2 (-ξ) = D.e2 (-ξ) * (D.embed_right_real y - ad D.L ℂ (unit_conjugate y - D.e2 ξ *ᵥ unit_conjugate x)) := by
      rw [← one_mul (D.embed_right_real x), ← (e2_product_one hx w).1, mul_assoc _ (D.e2 ξ), c, mul_assoc, mul_assoc, (e2_product_one hx w).2, mul_one]
    rw [p_adic_condition, mulVec_mulVec, this, ← mulVec_mulVec, sub_mulVec, z, sub_zero, hu, mulVec_smul]
theorem kernel_element_preserves_eigen {Q : sq_matrix D.n ℂ} (hy : y ∈ D.X) (h : (1 - D.filter_add_step y) * Q = 0) (u : vec_2 D.n ℂ) : p_adic_condition y I (Q *ᵥ u) := by
  rw [sub_mul, one_mul, sub_eq_zero] at h
  rw [h, ← mulVec_mulVec]; exact shifts_eigenvalue hy _
theorem analytic_matrix_coefficient {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → vec_2 D.n ℂ} {p : E} (h : AnalyticAt ℂ f p)
    (i j : Fin D.n) : AnalyticAt ℂ (fun q => D.e2 (f q) i j) p := by
  have k : ∀ i j, AnalyticAt ℂ (fun q => ad D.L ℂ (f q) i j) p := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_pi_iff.1 h l).mul analyticAt_const
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, sq, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact (analyticAt_const.add (k i j)).add (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ => (k i l).mul (k l j)))
theorem basepoint_in_domain_eigenvector_analyticity (D : data_bundle_almost_complex_lattice_automorphic) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem coefficient_analytic (ch : N.arc_relation_property) (property_N : N.structural_axioms) (galois_span : N.spectral_data_statement) (c : group_action_analytic_solution.chart_data_structure D) (hx : x ∈ D.X) {v : Fin c.N → ℂ} (boolean_component_weight : v ∈ c.Ω) :
    AnalyticAt ℂ (fun v => D.co x (c.pt v)) v := by
  have h0 := basepoint_in_domain_eigenvector_analyticity D
  have pm : ∀ u, D.pm D.y₀ *ᵥ c.B *ᵥ u = c.B *ᵥ u := fun u => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have approx_of_leq_R : ∀ u, N.is_good_transform D (D.e2 (c.B *ᵥ u)) := fun u => (property_N D).1 _ (((property_N D).2.2 _ h0).2.1 _ (pm u))
  have tr : ∀ u ∈ c.Ω, N.is_fixed_point_condition D (D.e2 (c.B *ᵥ u)) D.y₀ (c.pt u) := fun u h => by
    have := ((((ch D).1 _ h0).2 _ (c.bij.1 u h).1).2.1)
    rwa [← (c.bij.2 _ (c.bij.1 u h).1).2.2, (c.bij.1 u h).2] at this
  obtain ⟨Φ, a, -, e⟩ := galois_span D x hx _ (c.bij.1 v boolean_component_weight).1
  have g : AnalyticAt ℂ (fun u i j => D.e2 (c.B *ᵥ (u - v)) i j) v := analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
    analytic_matrix_coefficient (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp (analyticAt_id.sub analyticAt_const)) i j
  have g1 : (fun i j => D.e2 (c.B *ᵥ (v - v)) i j) = (1 : sq_matrix D.n ℂ) := by
    rw [sub_self, mulVec_zero, data_bundle_almost_complex_lattice_automorphic.e2, ad_trivial_kernel]; simp
  have matrix_entry_bound_conjTranspose := g.continuousAt.tendsto
  rw [g1] at matrix_entry_bound_conjTranspose
  refine (a.comp_of_eq g g1).congr ?_
  filter_upwards [matrix_entry_bound_conjTranspose.eventually (e _ univ_mem), c.op.1.mem_nhds boolean_component_weight] with u h hu
  obtain ⟨z, -, t, r⟩ := h (approx_of_leq_R _)
  have t' := ((((property_N D).2.2 _ h0).2.2.2 _ _ (approx_of_leq_R v) (tr v boolean_component_weight)).2.1 _ z (approx_of_leq_R (u - v))).1 t
  rw [← e2_additive_on_fixed_points h0 (pm_fixed_implies_neg_I_eigen h0 (pm _)) (pm_fixed_implies_neg_I_eigen h0 (pm _)), ← mulVec_add, sub_add_cancel] at t'
  rw [← (((property_N D).2.2 _ h0).2.2.2 _ _ (approx_of_leq_R u) (tr u hu)).1 z t']
  exact r.symm

theorem existence_of_analytic_factorization (le_H_plus_one_times_pi : F.gram_matrix_determinant) (ch : N.arc_relation_property) (property_N : N.structural_axioms) (galois_span : N.spectral_data_statement) : G.partition_of_unity_data := by
  intro D c U x o
  obtain ⟨-, -, -, -, -, li, fr, -⟩ := le_H_plus_one_times_pi D U x o
  have b := Module.finBasisOfFinrankEq ℂ _ fr
  obtain ⟨π, hπ⟩ := (D.slice U x).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have pm : ∀ s : D.slice U x, D.pm x *ᵥ s.1 = s.1 := fun s => by
    obtain ⟨u, hu⟩ := s.2.2
    have w : p_adic_condition x (-I) s.1 := hu ▸ pm_shifts_eigenvalue o.1 u
    rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w, mulVec_smul, w, smul_smul, smul_smul,
      neg_mul_neg, mul_neg, I_mul_I]
    module
  let q : Option (Fin (D.product_height U x)) × Option (Fin (D.product_height U x)) → sq_matrix D.n ℂ := fun a => a.1.elim (a.2.elim (D.filter_add_step x) fun _ => 0)
    fun i => a.2.elim (ad D.L ℂ (b i) * D.filter_add_step x) fun j => (2 : ℂ)⁻¹ • (ad D.L ℂ (b i) * ad D.L ℂ (b j) * D.filter_add_step x)
  have eq : ∀ z, G.weighted_matrix_sum q z = D.e2 (b.equivFun.symm z).1 * D.filter_add_step x := fun z => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, data_bundle_almost_complex_lattice_automorphic.e2, L.ad_finset_sum, sq, Finset.sum_mul_sum]
    simp only [G.weighted_matrix_sum, q, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, Submodule.coe_smul, ad_smul_linear_bilinear_symplectic_bounds, smul_mul_smul_comm, add_mul,
      Finset.sum_mul, Finset.smul_sum, add_assoc]
    simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add]
  refine ⟨q, fun v => b.equivFun (π (D.co x (c.pt v))), fun v => D.e2 (-D.co x (c.pt v)), fun y hy z h => ?_,
    fun v boolean_component_weight => ⟨((LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap ∘ₗ π)).analyticAt _).comp (coefficient_analytic ch property_N galois_span c o.1 boolean_component_weight),
      analytic_matrix_coefficient (coefficient_analytic ch property_N galois_span c o.1 boolean_component_weight).neg, fun h => ?_⟩⟩
  · obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 y hy
    rw [eq] at h
    generalize b.equivFun.symm z = s at h
    have p2 : D.pm x *ᵥ (-D.co x y + s.1) = -D.co x y + s.1 := by rw [mulVec_add, mulVec_neg, p, pm]
    have := inj o.1 p2 fun v boolean_component_weight => by
      have k := (mem_open_map_mul property_N o.1 p t).2 _ (kernel_element_preserves_eigen hy h.1 v)
      rw [← mulVec_mulVec, fixes_I_eigenvector boolean_component_weight, mulVec_mulVec, ← e2_additive_on_fixed_points o.1 (pm_fixed_implies_neg_I_eigen o.1 p).neg_2 (pm_fixed_implies_neg_I_eigen o.1 (pm s))] at k
      rw [← (cross_eigenvector_relations (pm_fixed_implies_neg_I_eigen o.1 p2) boolean_component_weight).2, sub_mulVec, sub_mulVec, one_mulVec, fixes_I_eigenvector k, k.pm rfl, sub_self, sub_zero]
    rw [li y hy, neg_add_eq_zero.1 this]; exact s.2
  · have hy := h.1
    obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 _ hy
    have e : (π (D.co x (c.pt v))).1 = D.co x (c.pt v) :=
      congrArg Subtype.val (LinearMap.congr_fun hπ ⟨_, (li _ hy).1 h⟩)
    rw [eq, LinearEquiv.symm_apply_apply, e]
    refine ⟨ext_iff_mulVec.2 fun u => ?_, ext_iff_mulVec.2 fun u => ?_⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, fixes_I_eigenvector ((mem_open_map_mul property_N o.1 p t).1 _ (shifts_eigenvalue o.1 u)), sub_self,
        zero_mulVec]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, fixes_I_eigenvector ((mem_open_map_mul property_N o.1 p t).2 _ (shifts_eigenvalue hy u)), mulVec_mulVec,
        (e2_product_one o.1 (pm_fixed_implies_neg_I_eigen o.1 p)).2, one_mulVec]

theorem linear_form_represented_by_polynomial {n : ℕ} (f : sq_matrix n ℂ →ₗ[ℂ] ℂ) (a : ℂ) : ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ Q : sq_matrix n ℂ, eval (fun r => Q r.1 r.2) p = f Q + a :=
  ⟨∑ r, MvPolynomial.X r * C (f (Matrix.single r.1 r.2 1)) + C a, fun Q => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single Q]
    simp only [map_add, map_sum, map_mul, eval_X, eval_C, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]⟩
theorem order_comparison_on_ball_from_transform (tb : matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds) (ch : N.arc_relation_property) (property_N : N.structural_axioms) : G.order_comparison_on_ball := by
  intro D y Q a ar ho cl rk
  have h0 := basepoint_in_domain_eigenvector_analyticity D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar.2.1 t ht)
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
  refine (tb _ _ a _ _ ho ar.1 rk).2 fun j => ⟨Polynomial.C (Matrix.of M).det * Polynomial.X -
    Polynomial.C (((Matrix.of M).adjugate *ᵥ r) j), ⟨0, z0, fun e => ?_⟩, fun t ht => ?_⟩
  · have := congrArg (fun p => p.coeff 1) e
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, Polynomial.coeff_zero] at this
    rw [RingHom.map_det, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, hS, LinearMap.toMatrix'_id, det_one] at this
    exact one_ne_zero this
  · have w := pm_fixed_implies_neg_I_eigen h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.filter_add_step D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := cross_eigenvector_relations w ((mem_open_map_mul property_N h0 (k t ht).1 (k t ht).2.1).2 _ (kernel_element_preserves_eigen (ar.2.1 t ht) (cl t ht).1 u))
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
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, g_inverse_lipschitz]
    exact sub_self _
end orbit_closure_filter

end almost_complex_lattice_automorphic
