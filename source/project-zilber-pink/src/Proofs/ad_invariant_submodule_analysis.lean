import Proofs.lie_adjugation_intertwining_2
import Proofs.zariski_closure_saturation
import Proofs.exp_submodule_coordinates
import Proofs.adjoint_action_invariance
import Proofs.galois_span_factorization

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
open Matrix Filter Topology Metric Asymptotics almost_complex_lattice_automorphic.L
open NormedSpace (exp)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property uniformly_expressible_family)
open almost_complex_lattice_automorphic.W (irreducibility_and_nonzero)
variable {n M : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {𝒲 : Set (vec_2 D.n ℝ)} {x y Y : vec_2 D.n ℝ}

theorem compact_monoid_power_convergence {G : Type} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [FirstCountableTopology G] [T2Space G] {K : Set G}
    (c : IsCompact K) {k k' : G} (e : k * k' = 1) (h : ∀ m, k ^ m ∈ K ∧ k' ^ m ∈ K) :
    ∃ ν : ℕ → ℕ, (∀ i, 0 < ν i) ∧ Tendsto (fun i => k ^ ν i) atTop (𝓝 1) := by
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun m => (k ^ m, k' ^ m)) h
  have o : a.1 * a.2 = 1 := tendsto_nhds_unique (t.fst_nhds.mul t.snd_nhds)
    (tendsto_const_nhds.congr fun i => (pow_mul_pow_eq_one _ e).symm)
  refine ⟨fun i => φ (i + 1) - φ i, fun i => Nat.sub_pos_of_lt (m i.lt_succ_self), ?_⟩
  rw [← o]
  refine ((t.fst_nhds.comp (tendsto_add_atTop_nat 1)).mul t.snd_nhds).congr fun i => ?_
  change k ^ φ (i + 1) * k' ^ φ i = _
  rw [← pow_sub_mul_pow k (m i.lt_succ_self).le, mul_assoc, pow_mul_pow_eq_one _ e, mul_one]
theorem analytic_exp_linear_map {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : 𝔸 →ₗ[ℝ] E) (δ : 𝔸) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => Φ (exp (t • δ))) t ∧
      HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  ⟨(Φ.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.comp (g := exp) (f := fun t : ℝ => t • δ)
    (NormedSpace.exp_analytic _) (analyticAt_id.smul analyticAt_const)),
    Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)⟩
open scoped Matrix.Norms.Operator in
theorem aeval_is_ad_invariant (A : sq_matrix n ℝ) (y : vec_2 n ℝ) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => exp (t • A) *ᵥ y) t ∧
    HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ y) ((A * exp (t • A)) *ᵥ y) t := analytic_exp_linear_map (toLin'.toLinearMap.flip y) A t
theorem submodule_closed_under_A {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ} {y v : E} (h : DifferentiableAt ℝ F y)
    {c : ℕ → ℝ} {d : ℕ → E} (d0 : Tendsto d atTop (𝓝 0)) (z : ∀ k, F (y + d k) = F y)
    (t : Tendsto (fun k => c k • d k) atTop (𝓝 v)) : fderiv ℝ F y v = 0 := by
  have := (isLittleO_one_iff ℝ).1 (((isBigO_refl c atTop).smul_isLittleO ((hasFDerivAt_iff_isLittleO_nhds_zero.1
    h.hasFDerivAt).comp_tendsto d0)).trans_isBigO (t.isBigO_one ℝ))
  exact neg_eq_zero.1 (tendsto_nhds_unique (((fderiv ℝ F y).continuous.tendsto v).comp t).neg (this.congr fun k => by simp [z]))
theorem ad_invariant_submodule_trichotomy (h : irreducibility_and_nonzero D) {V : Submodule ℝ (vec_2 D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) :
    V = ⊤ ∨ ∀ a, int_to_rat_coe a ∈ V → a = 0 :=
  (h.2 ((V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin D.n))) fun x a (m : int_to_rat_coe a ∈ V) =>
    show int_to_rat_coe _ ∈ V by rw [← ad_real_mulVec_coe]; exact i _ _ m).symm.imp (fun e => top_unique fun v _ => (real_span_le_iff (U := ⊤)).2
      (fun a m => e.ge m) mem_real_span_top) fun e a m => e.le m
theorem implies_E (h : irreducibility_and_nonzero D) : E.is_constructible_curve D := fun a p => by
  refine ((ad_invariant_submodule_trichotomy h (V := ⨅ y ∈ D.X, LinearMap.ker (ad D.L ℝ y).mulVecLin) fun b v m => ?_).resolve_left fun e =>
    h.1 (ad_trivial_kernel D.mem (mulVec_injective (funext fun v => ?_)))) a (by simpa using p)
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    exact fun y c => by rw [twisted_discriminant, m y c, mulVec_zero, add_zero, ad_antisymmetric_simultaneous_diagonalization_lie,
      galois_descent_framework.adjoint_action_invariant_subspace.main_hypothesis_structure_hypothesis_chains_and_bounded_existence.beta_characterization_via_ring_hom m (galois_descent_framework.adjoint_action_invariant_subspace.ad_action_by_element_preserves_subspace b (Submodule.subset_span c)), neg_zero]
  · exact (((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (e.ge (Submodule.mem_top (x := v))) _) matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V :
      ad D.L ℝ D.y₀ *ᵥ v = 0)).trans (zero_mulVec v).symm
theorem proj {V : Submodule ℝ (vec_2 D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) : ∃ p : sq_matrix D.n ℝ, galois_descent_framework.adjoint_action_invariant_subspace.is_idempotent_adjoint_compatible D p ∧
    (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v, v - p *ᵥ v ∈ V := by
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (transpose_relation D.L ℝ)) (W := V) fun a b h => by
    rwa [toBilin'_apply', dot_product_symmetry, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => by_contra fun z =>
      ((bounded_lattice_approximation.posDef_bounded_lattice_approximation matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).dotProduct_mulVec_pos z).ne' (by
        rw [star_trivial, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, neg_eq_zero, dot_product_symmetry, ← toBilin'_apply']
        refine b _ ?_
        rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem a (V.smul_mem _ (i _ _ (i _ _ a)))))
  have i' : ∀ b, ∀ a ∈ (toBilin' (transpose_relation D.L ℝ)).orthogonal V, ad D.L ℝ b *ᵥ a ∈ (toBilin' (transpose_relation D.L ℝ)).orthogonal V :=
    fun b a m v u => show toBilin' (transpose_relation D.L ℝ) v _ = 0 by
      rw [toBilin'_apply', ← neg_eq_zero, ← ad_skew_orthogonality, ← toBilin'_apply']; exact m _ (i b v u)
  generalize (toBilin' (transpose_relation D.L ℝ)).orthogonal V = V' at c i'
  obtain ⟨p, p1, p2⟩ : ∃ p : sq_matrix D.n ℝ, (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v ∈ V', p *ᵥ v = v :=
    ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c 0 V'.subtype), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
      (LinearMap.ofIsCompl_apply_left c ⟨v, m⟩), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
        (LinearMap.ofIsCompl_apply_right c ⟨v, m⟩)⟩
  refine ⟨p, fun z => mulVec_injective (funext fun v => ?_), p1, fun v => ?_⟩ <;>
    obtain ⟨a, s, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  · simp only [← mulVec_mulVec, mulVec_add, p1 a s, p2 b q, p1 _ (i z a s), p2 _ (i' z b q), mulVec_zero]
  · rwa [mulVec_add, p1 a s, p2 b q, zero_add, add_sub_cancel_right]

variable (𝒲) in
def perm_from_sum_elim : Submodule ℝ (vec_2 D.n ℝ) := ⨅ (F : vec_2 D.n ℝ → ℂ) (_ : AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) (y ∈ 𝒲),
  LinearMap.ker ((fderiv ℝ F y).toLinearMap ∘ₗ toLin'.toLinearMap.flip y ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ)
theorem tangent_space_analytic_derivative_characterization : Y ∈ perm_from_sum_elim 𝒲 ↔ ∀ F : vec_2 D.n ℝ → ℂ, (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) → ∀ y ∈ 𝒲,
    fderiv ℝ F y (ad D.L ℝ Y *ᵥ y) = 0 := by
  simp only [perm_from_sum_elim, Submodule.mem_iInf, LinearMap.mem_ker, ad_eq_linear_map]
  rfl
theorem exp_ad_preserves_tangent_space (hx : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (c : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions 𝒲) (h : Y ∈ perm_from_sum_elim 𝒲) (m : y ∈ 𝒲) : exp (ad D.L ℝ Y) *ᵥ y ∈ 𝒲 := by
  obtain ⟨c1, c2⟩ := separation_property_iff.1 c
  have extended_sum_with_sigma : ∀ t : ℝ, exp (t • ad D.L ℝ Y) *ᵥ y ∈ D.X := fun t => by rw [← ad_smul_linear_bilinear_symplectic_bounds]; exact exp_ad_preserves_set _ (c1 m)
  have k : ∀ (i : ℕ) (F : vec_2 D.n ℝ → ℂ), (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) →
      iteratedDeriv i (fun t : ℝ => F (exp (t • ad D.L ℝ Y) *ᵥ y)) 0 = 0 := fun i => by
    induction i with
    | zero => exact fun F a => by simpa using a.2 y m
    | succ i ih =>
      intro F a
      rw [iteratedDeriv_succ', ← ih (fun x => fderiv ℝ F x (ad D.L ℝ Y *ᵥ x)) ⟨fun x u => AnalyticAt.comp₂
        ((ContinuousLinearMap.id ℝ (vec_2 D.n ℝ →L[ℝ] ℂ)).analyticAt_bilinear _) (a.1 x u).fderiv
        (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations (ad D.L ℝ Y).mulVecLin x), tangent_space_analytic_derivative_characterization.1 h F a⟩]
      exact congrArg (iteratedDeriv i · 0) (funext fun t => ((a.1 _ (extended_sum_with_sigma t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (aeval_is_ad_invariant _ y t).2).deriv.trans (congrArg _ (mulVec_mulVec _ _ _).symm))
  by_contra z
  obtain ⟨f, a, b, d⟩ := c2 _ (exp_ad_preserves_set Y (c1 m)) z
  obtain ⟨φ, p, q⟩ := ((hx D).2.1 f a.1).2.1
  have analytic : AnalyticOnNhd ℝ (fun x => φ (D.co D.y₀ x)) D.X := fun x u =>
    (p _ ⟨x, u, rfl⟩).restrictScalars.comp (group_action_analytic_solution.analytic_matrix_valued_functions.analytic_at_coe_map lie_algebra_property_instance lie_instance matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V u)
  have a0 : AnalyticOnNhd ℝ (fun t : ℝ => φ (D.co D.y₀ (exp (t • ad D.L ℝ Y) *ᵥ y))) Set.univ := fun t _ =>
    AnalyticAt.comp (g := fun x => φ (D.co D.y₀ x)) (analytic _ (extended_sum_with_sigma t)) (aeval_is_ad_invariant _ y t).1
  have := a0.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) (analyticOrderAt_eq_top.1
    (ENat.eq_top_iff_forall_ge.2 fun m => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (a0 0 trivial)).2 fun i _ =>
      k i _ ⟨analytic, fun x u => (q x (c1 u)).symm.trans (b x u)⟩)) (Set.mem_univ 1)
  beta_reduce at this
  rw [one_smul] at this
  exact d ((q _ (exp_ad_preserves_set Y (c1 m))).trans this)

theorem subspace_reverse_containment (level_c_preservation : algebraic_group_decomposition.weight_module_invariance) (hx : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (s : irreducibility_and_nonzero D) (M0 : 0 < M) (c : transfer_structure_congruence.compatible_subring_structure D M 𝒲) (ne : 𝒲.Nonempty) {g : ℕ → sq_matrix D.n ℚ}
    (h : ∀ k, D.Hom D (g k) ∧ g k ≠ 1 ∧ ∀ y ∈ 𝒲, map_to_real_x (g k) *ᵥ y ∈ 𝒲) (t : Tendsto (fun k => map_to_real_x (g k)) atTop (𝓝 1)) : 𝒲 = D.X := by
  have c1 := (separation_property_iff.1 c.1).1
  have i := level_c_preservation D M ℝ M0 (implies_E s) (perm_from_sum_elim 𝒲) fun γ u a m => tangent_space_analytic_derivative_characterization.2 fun F b y v => by
    obtain ⟨y, v', rfl⟩ : ∃ y' ∈ 𝒲, y = gl_int_to_matrix_R ℝ γ *ᵥ y' := ⟨_, c.2.le ⟨γ⁻¹, inv_mem u, y, v, rfl⟩, (transfer_structure_congruence.action_inv_right γ⁻¹ y).symm⟩
    have := tangent_space_analytic_derivative_characterization.1 m (fun x => F (gl_int_to_matrix_R ℝ γ *ᵥ x)) ⟨fun x w => AnalyticAt.comp (g := F) (b.1 _ (Z.OpSubgroupStructure.scaled_sum_in_lattice u w))
      (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations (gl_int_to_matrix_R ℝ γ).mulVecLin x), fun x w => b.2 _ (c.2.le ⟨γ, u, x, w, rfl⟩)⟩ y v'
    have e : HasFDerivAt (fun x => F (gl_int_to_matrix_R ℝ γ *ᵥ x)) ((fderiv ℝ F (gl_int_to_matrix_R ℝ γ *ᵥ y)).comp
        (gl_int_to_matrix_R ℝ γ).mulVecLin.toContinuousLinearMap) y := HasFDerivAt.comp (g := F) (f := fun x => gl_int_to_matrix_R ℝ γ *ᵥ x) y
      (b.1 _ (c1 v)).differentiableAt.hasFDerivAt (gl_int_to_matrix_R ℝ γ).mulVecLin.toContinuousLinearMap.hasFDerivAt
    rw [e.fderiv] at this
    exact (congrArg _ (parabolic_automorphism_structure.commutator_x (ad_int_equivariance (((field_property_instance D M).1 γ).1 u).1) a y).symm).trans this
  have A : ∀ y ∈ 𝒲, ∀ x ∈ D.X, x - y ∈ perm_from_sum_elim 𝒲 → x ∈ 𝒲 := fun y m x u v => by
    obtain ⟨Y, a, -, rfl⟩ := transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.exists_exponential_coordinates (c1 m) (fun a _ b w => i a b w) (i y) u v
    exact exp_ad_preserves_tangent_space hx c.1 a m
  refine (ad_invariant_submodule_trichotomy s i).elim (fun e => c1.antisymm fun x u => A _ ne.some_mem x u (e.ge trivial)) fun z => ?_
  exfalso
  obtain ⟨p, p0, p1, p2⟩ := proj i
  have pp : p * p = p := mulVec_injective (funext fun v => by
    have := p1 _ (p2 v)
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
    exact this.symm)
  have B : ∀ y ∈ 𝒲, ∀ x ∈ 𝒲, y + p *ᵥ (x - y) ∈ 𝒲 := fun y m x u => A x u _ (by
    obtain ⟨Z, -, -, rfl⟩ := transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.exists_exponential_coordinates (V := ⊤) (c1 m) (fun _ _ _ _ => trivial) (fun _ _ => trivial) (c1 u) trivial
    rw [transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.ex_base_change (V := ⊤) (fun _ _ => trivial) trivial (A' := ad D.L ℝ (p *ᵥ Z)) (y' := y) (fun v _ => by
      rw [p0.ad, mulVec_mulVec, mulVec_mulVec, mul_assoc, p0, ← mul_assoc, pp]) (by rw [p0.ad, mulVec_mulVec]), add_sub_cancel]
    exact exp_ad_preserves_set _ (c1 m)) (by convert neg_mem (p2 (x - y)) using 1; abel)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → Fin D.n → Fin D.n → ℝ, ∀ k, of (δ k) = p * (map_to_real_x (g k) - 1) := ⟨_, fun _ => rfl⟩
  have d0 : ∀ k, δ k ≠ 0 := fun k e => (h k).2.1 (sub_eq_zero.1 (mulVec_injective (funext fun v => (z _ (by
    have := p2 ((map_to_real_x (g k) - 1) *ᵥ int_to_rat_coe v)
    rw [mulVec_mulVec, ← hδ, e, of_zero, zero_mulVec, sub_zero] at this
    rwa [← coe_matrix_vecMul_commute, show map_to_real_x (g k - 1) = map_to_real_x (g k) - map_to_real_x 1 from Matrix.ext fun _ _ => Rat.cast_sub _ _, coe_matrix_one])).trans
      (zero_mulVec v).symm)))
  obtain ⟨d, d1, φ, h_not_row_op_closed, tendsto_phi⟩ := (isCompact_sphere (0 : Fin D.n → Fin D.n → ℝ) 1).tendsto_subseq (x := fun k => ‖δ k‖⁻¹ • δ k)
    fun k => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (d0 k))
  replace t := t.comp h_not_row_op_closed.tendsto_atTop
  replace tendsto_phi : Tendsto (fun k => ‖δ (φ k)‖⁻¹ • (p * (map_to_real_x (g (φ k)) - 1))) atTop (𝓝 (of d)) :=
    Tendsto.congr (fun k => congrArg (‖δ (φ k)‖⁻¹ • ·) (hδ _)) tendsto_phi
  have trace_sequence := fun v : vec_2 D.n ℝ => ((continuous_id.matrix_mulVec (continuous_const (y := v))).tendsto (of d)).comp tendsto_phi
  obtain ⟨Y, hY⟩ := derivation_is_inner_simultaneous_diagonalization_lie D.mem (δ := of d) fun x => eq_sub_of_add_eq (by
    have := ((((ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional.tendsto _).comp (trace_sequence x)).mul t).add (tendsto_phi.const_mul (ad D.L ℝ x))
    rw [mul_one] at this
    refine tendsto_nhds_unique this ((tendsto_phi.mul_const _).congr fun k => ?_)
    simp only [Function.comp_apply, id, ← ad_eq_linear_map, smul_mulVec, ad_smul_linear_bilinear_symplectic_bounds, ← mulVec_mulVec, p0.ad, sub_mulVec, one_mulVec, ad_subtractive_simultaneous_diagonalization_lie,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
    rw [← mul_assoc (ad D.L ℝ x), p0, mul_assoc, mul_assoc, mul_assoc, ← mul_add, sub_mul, sub_mul, mul_sub (ad D.L ℝ x),
      hom_equivariance_of_ad (h _).1, one_mul, mul_one, sub_add_sub_cancel])
  have m : Y ∈ perm_from_sum_elim 𝒲 := tangent_space_analytic_derivative_characterization.2 fun F b y v => by
    rw [← hY]
    refine submodule_closed_under_A (b.1 y (c1 v)).differentiableAt (c := fun k => ‖δ (φ k)‖⁻¹) (d := fun k => (p * (map_to_real_x (g (φ k)) - 1)) *ᵥ y) ?_
      (fun k => ?_) ((trace_sequence y).congr fun k => smul_mulVec _ _ _)
    · simpa [Function.comp_def] using ((continuous_id.matrix_mulVec (continuous_const (y := y))).tendsto _).comp
        ((t.sub_const 1).const_mul p)
    · rw [← mulVec_mulVec, sub_mulVec, one_mulVec, b.2 _ (B y v _ ((h _).2.2 y v)), b.2 y v]
  have e : p * of d = of d := tendsto_nhds_unique (tendsto_phi.const_mul p) (tendsto_phi.congr fun k => by rw [mul_smul_comm, ← mul_assoc, pp])
  rw [hY, ← p0.ad, p1 Y m, ad_zero_simultaneous_diagonalization_lie, ← hY] at e
  rw [show d = 0 from e.symm, mem_sphere_zero_iff_norm, norm_zero] at d1
  exact zero_ne_one d1

theorem witt_ideal (cn : image_density_property) (level_c_preservation : algebraic_group_decomposition.weight_module_invariance) (hx : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) : lie_ideal_nerette_bound := by
  rintro D M 𝒲 τ s M0 - c ne i ⟨x, m, e⟩ o h
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.ultraproduct_germs_and_hyperfilter.exists_inverse_pair_acting_on_y0 m
  obtain ⟨C, -, -, b⟩ := (cn D).2.2.2.2
  have k : ∀ j : ℕ, D.matroid_isomorphism D (τ ^ j) ∧ map_to_real_x (τ ^ j) *ᵥ a *ᵥ D.y₀ = a *ᵥ D.y₀ ∧ ∀ y ∈ 𝒲, map_to_real_x (τ ^ j) *ᵥ y ∈ 𝒲 := fun j => by
    induction j with
    | zero => rw [pow_zero, coe_matrix_one]; exact ⟨Z.OpSubgroupStructure.identity_satisfies_predicate, one_mulVec _, fun y v => by rwa [one_mulVec]⟩
    | succ j ih =>
      rw [pow_succ', rat_det_mul]
      exact ⟨Z.OpSubgroupStructure.unit_mul_closed i ih.1, by rw [← mulVec_mulVec, ih.2.1]; exact e, fun y v => by
        rw [← mulVec_mulVec]; exact h ⟨_, ih.2.2 y v, rfl⟩⟩
  have u' := mul_eq_one_comm.1 u
  have nat_poly_bound_growth_bound_predicates : ∀ j, (a' * map_to_real_x τ * a) ^ j = a' * map_to_real_x (τ ^ j) * a := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, coe_matrix_one, mul_one, u']
    | succ j ih => rw [pow_succ, pow_succ, ih, rat_det_mul, mul_assoc _ a, ← mul_assoc a, ← mul_assoc a, u, one_mul]; simp only [mul_assoc]
  have submonoid_element_is_nonsingular := fun j => Z.ultraproduct_germs_and_hyperfilter.positive_component_mul (Z.ultraproduct_germs_and_hyperfilter.positive_component_mul r' (galois_descent_framework.K.rational_matrix_to_real_group (k j).1)) r
  haveI : FirstCountableTopology (sq_matrix D.n ℝ) := inferInstanceAs (FirstCountableTopology (Fin D.n → Fin D.n → ℝ))
  have large_bound_formula : @IsCompact (sq_matrix D.n ℝ) _ (Set.univ.pi fun _ => Set.univ.pi fun _ => closedBall (0 : ℝ) (C * (1 + ‖D.y₀‖))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨ν, weight_bound_mul, t⟩ := compact_monoid_power_convergence large_bound_formula (mul_nonsing_inv _ (Z.ultraproduct_germs_and_hyperfilter.positive_component_mul (Z.ultraproduct_germs_and_hyperfilter.positive_component_mul r' (galois_descent_framework.K.rational_matrix_to_real_group i)) r).1.1) fun j => by
      have := b _ (submonoid_element_is_nonsingular j)
      rw [← mulVec_mulVec, ← mulVec_mulVec, (k j).2.1, mulVec_mulVec, u', one_mulVec] at this
      rw [inv_pow', nat_poly_bound_growth_bound_predicates]
      exact ⟨fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).1, fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).2⟩
  refine subspace_reverse_containment level_c_preservation hx s M0 c ne (g := fun j => τ ^ ν j) (fun j => ⟨(k _).1.2.2, fun z => o (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, weight_bound_mul j, z⟩), (k _).2.2⟩) ?_
  have := (t.const_mul a).mul_const a'
  rw [mul_one, u] at this
  exact this.congr fun j => by rw [nat_poly_bound_growth_bound_predicates, ← mul_assoc, ← mul_assoc, u, one_mul, mul_assoc, u, mul_one]

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
