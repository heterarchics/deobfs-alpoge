import Proofs.vector_field_chain_rule

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.main_hypotheses_bundle_automorphic_transfer_framework_2
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.galois_descent_framework almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform Matrix Complex Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level uniformly_expressible_family)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} (H : good_element_structure_graded_factorization_step) {k w r M : ℕ} {θ θ' θ₂ : vec_2 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : vec_2 D.n ℝ → vec_2 D.n ℝ} {J J₂ f f' : function_fin_to_complex D}
  {x y : vec_2 D.n ℝ} {z z' : ℂ × vec_2 D.n ℂ} {ξ : vec_2 D.n ℂ} {d d₂ : compatible_data D} {g e : sq_matrix D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : gl_int D.n}
theorem eqv_preserves_nonpositivity (li : bounded_coefficient_growth) (Λ : sq_matrix r ℂ) {O : ValuationSubring ℂ} {π : ℂ} (p0 : π ≠ 0) (p1 : O.valuation π < 1)
    (s : ⊤ ≤ Submodule.span ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}) :
    (∀ (f : _ → ℂ) a, AnalyticAt ℂ f 0 → f 0 ≠ 0 → (∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) → ∀ᶠ v in 𝓝 0, f v = f 0) ∧
      ∀ Φ, AnalyticAt ℂ Φ 0 → (∀ᶠ v in 𝓝 0, Φ (Λ *ᵥ v) = Λ *ᵥ Φ v) → ∃ L : vec_2 r ℂ →L[ℂ] vec_2 r ℂ, Φ =ᶠ[𝓝 0] L := by
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := exists_linearIndependent ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}
  let b₀ := Module.Basis.mk sum_bounded_by_next_growth (by rwa [Subtype.range_coe, t2])
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin r) ℂ (vec_2 r ℂ), ∀ i, b i ∈ t := ⟨b₀.reindex (b₀.indexEquiv (Pi.basisFun ℂ _)), by simp [b₀]⟩
  choose l l1 choice_q_H_pi_bound using fun i => t1 (hb i)
  let T := b.equivFunL
  have e : ∀ v, T.symm (l * v) = Λ *ᵥ T.symm v := fun v => by
    refine (b.equivFun_symm_apply _).trans (.trans ?_ (congrArg _ (b.equivFun_symm_apply v).symm))
    simp [mulVec_sum, mulVec_smul, choice_q_H_pi_bound, smul_smul, mul_comm]
  have z : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' _ _ (map_zero _)
  have k := fun (f : _ → ℂ) a (u : AnalyticAt ℂ f 0) (v : ∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) => li r l (f ∘ T.symm) O π a p0 p1 l1
    (u.comp_of_eq (T.symm.analyticAt 0) (map_zero _)) (((T.symm.continuous.tendsto' _ _ (map_zero _)).eventually v).mono fun v m =>
      (congrArg f (e v)).trans m)
  refine ⟨fun f a u n v => (z.eventually ((k f a u v).1 ?_)).mono fun v m => by simpa using m, fun Φ u v => ⟨T.symm.toContinuousLinearMap ∘L
    .pi (fun i => fderiv ℂ ((fun v => T (Φ v) i) ∘ T.symm) 0) ∘L T.toContinuousLinearMap, (z.eventually (eventually_all.2 fun i =>
      (k (fun v => T (Φ v) i) (l i) (analyticAt_pi_iff.1 ((T.analyticAt _).comp u) i) (v.mono fun v m => ?_)).2 (l1 i))).mono fun v m =>
        T.eq_symm_apply.2 (funext fun i => by simpa using m i)⟩⟩
  · simpa [n] using v.self_of_nhds.symm
  · rw [m, ← T.symm_apply_apply (Φ v), ← e, T.apply_symm_apply, T.apply_symm_apply]; rfl
theorem int_to_complex_vec (a : uniformly_expressible_family D g) : g.map ofReal * g⁻¹.map ofReal = 1 := by rw [← monotone_sub, mul_nonsing_inv g a.1.1]; simp
theorem relation_transfer_under_sigma {κ : Type} {j a : ℕ} {u : _ → κ → ℂ} (a0 : 0 < a) (p : transcendence_period_bounds D (fun z => σ z = z) j θ (deriv_coefficient_vanishing D a u)) (hx : x ∈ D.X) (hy : y ∈ D.X)
    (n : u x ≠ 0) : valid_params_probabilistic_independence_bounds (σ ∘ θ y) (θ x) → valid_params_probabilistic_independence_bounds (σ ∘ u y) (u x) := fun ⟨s, _, e⟩ => by
  obtain ⟨t, P, t0, p⟩ := p
  refine divisibility_product_criterion (t := t * s ^ j / σ t) a0 n fun I => ((p I).2.2 x hx).trans ?_
  have := (map_prod σ _ _).symm.trans ((congrArg σ ((p I).2.2 y hy)).trans ((map_mul _ _ _).trans
    (congrArg _ (MvPolynomial.map_eval (σ : ℂ →+* ℂ) _ _))))
  rw [show MvPolynomial.map _ (P I) = P I from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p I).2.1 m)] at this
  erw [this, e, ← hom (p I).1, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero σ).2 t0)]
  rfl
theorem scaling_preserves_relation_analytic_rigidity_jet_transfer {κ : Type} {a : ℕ} {u u' : _ → κ → ℂ} (j : K.flat_up_to_order d k u u') : K.flat_up_to_order d (k * a) (deriv_coefficient_vanishing D a u) (deriv_coefficient_vanishing D a u') := fun I => by
  simpa [deriv_coefficient_vanishing] using j_homogeneous_polynomial_eval K d j (MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun l _ => MvPolynomial.isHomogeneous_X ℂ (I l))
include H
theorem existence_of_nonzero_scalar_j {κ : Type} {j : ℕ} {u : _ → κ → ℂ} (h : K.flat_up_to_order d k θ θ') (e : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ θ' y = J y • θ (ψ y))
    (p : transcendence_period_bounds D (fun z => d.σ z = z) j θ u) : ∃ t : ℂ, t ≠ 0 ∧ K.flat_up_to_order d (k * j) u fun y i => t * J y ^ j * u (ψ y) i := by
  obtain ⟨t, P, t0, p⟩ := p
  refine ⟨d.σ t / t, div_ne_zero ((map_ne_zero _).2 t0) t0, fun i => ((alg_hom_rename H (galois_congruence_uniqueness.J_relation_respects_eq H.over_matrix_identity (galois_congruence_uniqueness.relation_scalar_compat_galois_congruence_uniqueness H.over_matrix_identity (j_homogeneous_polynomial_eval K d h (p i).1) t)
    (fun x m => ((p i).2.2 x m).symm) fun _ _ => rfl)).2.2 _).2 (e.mono fun y m => ?_)⟩
  rw [show MvPolynomial.map _ (P i) = P i from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p i).2.1 m)]
  simp only [Pi.smul_apply, smul_eq_mul, m.2, (p i).2.2 _ m.1]
  erw [← hom (p i).1]
  field_simp
theorem joint_condition_transfer (a : d₂.σ = d.σ) (b : d₂.y = d.y) (c : d₂.y' = d.y') (e : d₂.h = d.h) (j : K.J d₂ k f f') : K.J d k f ((d₂.s / d.s) ^ k • f') := by
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound, h_inv_pow6_lower⟩ := (H.over_matrix_identity D K d).2.2.2.2.2.1 _ (div_ne_zero d₂.ok.2.2.2.1 d.ok.2.2.2.1)
  rw [mul_div_cancel₀ _ d.ok.2.2.2.1] at h_snd_bound
  obtain rfl : d₂ = u := by cases d₂; cases u; simp_all
  exact (h_inv_pow6_lower _ _ _).1 j
theorem existence_of_nonzero_scalar_k {a : ℕ} {t : ℂ} (a0 : 0 < a) (t0 : t ≠ 0) (j : K.flat_up_to_order d k θ θ') (u : K.flat_up_to_order d (k * a) (deriv_coefficient_vanishing D a θ) fun y I => t * deriv_coefficient_vanishing D a θ y I)
    (h : ∀ i, analytic_at_point_galois_descent_framework D (θ · i) d.y') (n : θ d.y' ≠ 0) : ∃ s : ℂ, s ≠ 0 ∧ K.flat_up_to_order d k θ fun y => s • θ y := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have c := fun f o => ((H.it D f).2.1 _ d.ok.2.1 o).1.tendsto
  have v := ((eventually_all.2 fun I => ((alg_hom_rename H (scaling_preserves_relation_analytic_rigidity_jet_transfer j I)).2.2 _).1 (u I)).and ((c _ (h i)).eventually_ne n)).mono fun y m =>
    And.intro m (show (θ' y i / θ y i) ^ a = t by simpa [deriv_coefficient_vanishing, div_pow, div_eq_iff (pow_ne_zero a m.2)] using m.1 fun _ => i)
  have z : ∀ {y}, (θ' y i / θ y i) ^ a = t → θ' y i / θ y i ≠ 0 := fun e o => t0 (by rw [← e, o, zero_pow a0.ne'])
  refine ⟨_, z (v.self_of_nhdsWithin d.ok.2.1).2, fun l => ((alg_hom_rename H (j l)).2.2 _).2 ((v.and (factorization_exponent_stability_result a0 ((c _ (alg_hom_rename H (j i)).2.1).div (c _ (h i)) n)
    (v.mono fun _ m => m.2))).mono fun y m => ?_)⟩
  obtain ⟨s, -, e⟩ := divisibility_product_criterion a0 (fun o => z m.1.2 (by rw [o]; simp)) m.1.1.1
  simp only [← m.2, Pi.div_apply, e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ m.1.1.2]
theorem transform_preserves_class (d : compatible_data D) (K : matrix_inverse_data D) (a : uniformly_expressible_family D g) (hy : y ∈ D.X) (h : analytic_at_point_galois_descent_framework D f (g *ᵥ y)) : analytic_at_point_galois_descent_framework D (fiber_set_bounded_dependence_structure D g k f) y :=
  let ⟨_, _, e, _, _, j⟩ := existence_of_jet_data (K := K) H d a hy; e ▸ (alg_hom_rename H (j k f h)).1
theorem good_point_structure_analytic_rigidity_jet_transfer.map_submodule_by_linear (l : good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J x) (d : compatible_data D) (a : uniformly_expressible_family D g) : ∃ J', good_point_structure_analytic_rigidity_jet_transfer K k (fun y i => fiber_set_bounded_dependence_structure D g k (θ · i) y) θ' (g⁻¹ *ᵥ ψ ·) J' x ∧
    ∀ᶠ y in 𝓝[D.X] x, ∀ w f, p_is_unit w ψ J f y = p_is_unit w (g⁻¹ *ᵥ ψ ·) J' (fiber_set_bounded_dependence_structure D g w f) y := by
  have b := ((H.cn D).2.1 g a).1
  have m := b.2 _ l.lift_zero_mem
  have e : ∀ᶠ y in 𝓝[D.X] x, ∀ w f, p_is_unit w ψ J f y = p_is_unit w (g⁻¹ *ᵥ ψ ·) (p_is_unit 1 ψ J (fiber_set_bounded_dependence_structure D g⁻¹ 1 1)) (fiber_set_bounded_dependence_structure D g w f) y := l.e.mono fun y u w f => by
    rw [p_is_unit, ← galois_descent_framework.K.identity_group_action_invariance_and_polynomial_algebra H.cn (k := w) (f := f) u.1, ← mul_nonsing_inv g a.1.1, ← galois_descent_framework.K.composition_law_group_action_invariance_and_polynomial_algebra H.cn g b u.1]
    simp only [p_is_unit, fiber_set_bounded_dependence_structure, Pi.one_apply]
    ring
  refine ⟨_, ⟨l.m, l.jet_implies (transform_preserves_class H d K b l.lift_zero_mem ⟨1, analyticAt_const, .of_forall fun _ => rfl⟩), fun i => ?_, (l.e.and e).mono fun y u =>
    ⟨b.2 _ u.1.1, funext fun i => (congrFun u.1.2 i).trans (u.2 k (θ · i))⟩, mul_ne_zero (pow_ne_zero _ l.n)
      (one_div_ne_zero (pow_ne_zero _ (galois_descent_framework.K.cocycle_property H.cn b l.lift_zero_mem).1))⟩, e⟩
  convert l.jet_implies (w := 0) (transform_preserves_class (k := 0) (f := (K.cd · i)) H d K b l.lift_zero_mem ((analyticity_equiv K m).2 ((analyticAt_pi_iff.1 analyticAt_id i).congr
    (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ m).1) fun v o => (congrFun (K.bij.1 v o).2 i).symm)))) using 2
  simp [p_is_unit, fiber_set_bounded_dependence_structure]
theorem lex_surjective (K : matrix_inverse_data D) {α} (hx : x ∈ D.X) (n : approx_pair_polynomial_approximation_bounds_2 D x α) : ∃ g β, uniformly_expressible_family D g ∧ uniformly_expressible_family D β ∧ g *ᵥ D.y₀ = x ∧ β *ᵥ D.y₀ = D.y₀ ∧ map_to_real_x α * g = g * β ∧
    (∀ u a, analytic_at_point_galois_descent_framework D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀) ∧
    ∀ φ : _ → vec_2 D.n ℝ, (∀ i, analytic_at_point_galois_descent_framework D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : vec_2 K.N ℂ →L[ℂ] vec_2 K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y) := by
  obtain ⟨v, -, e, -⟩ := ((H.gp D).2.2.2.2 _ zero_mem_V).2.2.1 x hx
  obtain ⟨g, a, rfl⟩ : ∃ g, uniformly_expressible_family D g ∧ x = g *ᵥ D.y₀ := ⟨_, L.exp_ad_preserves_data_structure D v, e⟩
  obtain ⟨q, -, f, O, π, p0, p1, s⟩ := n
  have m : ∀ {g h}, uniformly_expressible_family D g → uniformly_expressible_family D h → uniformly_expressible_family D (g * h) := fun u v =>
    ⟨⟨by rw [det_mul]; exact u.1.1.mul v.1.1, L.parabolic_automorphism_structure.mul u.1.2 v.1.2⟩, fun y o => by rw [← mulVec_mulVec]; exact u.2 _ (v.2 y o)⟩
  have b := m ((H.cn D).2.1 g a).1 (m (galois_descent_framework.K.rational_matrix_to_real_group q.1) a)
  have bound_iterated : (g⁻¹ * (map_to_real_x α * g)) *ᵥ D.y₀ = D.y₀ := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, show map_to_real_x α *ᵥ _ = _ from f, mulVec_mulVec, nonsing_inv_mul g a.1.1, one_mulVec]
  have k_leq_R_bound : g⁻¹ * (map_to_real_x α * g) * g⁻¹ = g⁻¹ * map_to_real_x α := by rw [← mul_assoc, mul_nonsing_inv_cancel_right _ _ a.1.1]
  refine ⟨g, _, a, b, rfl, bound_iterated, (mul_nonsing_inv_cancel_left _ _ a.1.1).symm, ?_⟩
  generalize g⁻¹ * (map_to_real_x α * g) = β at *
  have card_le_two_pow_T := (L.mat_vec_mul_commutes_real_embedding β _).symm.trans (congrArg unit_conjugate bound_iterated)
  have c : ∀ y ∈ D.X, K.cd (β *ᵥ y) = (K.A * β.map ofReal * K.B) *ᵥ K.cd y := fun y o => by
    rw [← B_v_eq_v K (K.cd _), (K.bij.2 _ (b.2 y o)).2.2, derivations_valuations_frobenius.cayley_transform_lie_construction.jacobian_norm_measure_invariance (invertibility_preserved_under_ofReal b.1).2 (int_to_complex_vec b) card_le_two_pow_T (L.mat_vec_mul_commutes_real_embedding β y).symm, ← mulVec_mulVec,
      ← mulVec_mulVec, (K.bij.2 y o).2.2]; rfl
  have z : K.cd D.y₀ = 0 := K.op.2.2.2.1 (((K.bij.2 _ zero_mem_V).2.2.trans determinant_of_identity_is_zero).trans (mulVec_zero _).symm)
  have z' : K.pt 0 = D.y₀ := z ▸ (K.bij.2 _ zero_mem_V).2.1
  have o : ∀ᶠ v in 𝓝 0, K.cd (K.pt v) = v ∧ K.pt ((K.A * β.map ofReal * K.B) *ᵥ v) = β *ᵥ K.pt v :=
    mem_of_superset (K.op.1.mem_nhds (z ▸ (K.bij.2 _ zero_mem_V).1)) fun v o => let ⟨p, q⟩ := K.bij.1 v o
      ⟨q, (congrArg K.pt ((c _ p).trans (congrArg _ q)).symm).trans (K.bij.2 _ (b.2 _ p)).2.1⟩
  obtain ⟨l1, choice_q_H_pi_bound⟩ := eqv_preserves_nonpositivity H.li (K.A * β.map ofReal * K.B) p0 p1 fun w _ => by
    have := (s.trans (iSup₂_le fun l u v o => (Submodule.mem_comap (f := (K.A * g⁻¹.map ofReal).mulVecLin)).2 (Submodule.subset_span
      (s := {v | ∃ l, O.valuation l = O.valuation π ∧ (K.A * β.map ofReal * K.B) *ᵥ v = l • v}) ⟨l, u, by
        rw [mulVecLin_apply, ← mulVec_smul, ← show le_pow_base_bound D α *ᵥ v = _ from Module.End.mem_eigenspace_iff.1 o, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc _ K.B, ← Matrix.mul_assoc K.B, K.ad_orthogonality.2, Matrix.mul_assoc, ← mul_assoc, (derivations_valuations_frobenius.cayley_transform_lie_construction.commutation_relations (invertibility_preserved_under_ofReal b.1).2 card_le_two_pow_T).1, ← K.ad_orthogonality.2,
          mul_assoc, ← monotone_sub, k_leq_R_bound, monotone_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, K.ad_orthogonality.1, Matrix.one_mul, le_pow_base_bound]⟩)))
      ⟨g.map ofReal *ᵥ K.B *ᵥ w, rfl⟩
    rwa [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec _ (D.pm _), ← (derivations_valuations_frobenius.cayley_transform_lie_construction.commutation_relations (invertibility_preserved_under_ofReal a.1).2 (L.mat_vec_mul_commutes_real_embedding g _).symm).1,
      ← mulVec_mulVec _ _ (D.pm _), pm_y0_B_v_eq_B_v, mulVec_mulVec, Matrix.mul_assoc _ _ (g.map ofReal), mul_eq_one_comm.1 (int_to_complex_vec a), Matrix.mul_one, mulVec_mulVec, K.ad_orthogonality.1,
      one_mulVec] at this
  simp only [Ab.eigenvalue_iff_charpoly_root K.tochart_data_structure zero_mem_V, analyticity_equiv K zero_mem_V, z]
  refine ⟨fun u t p n q => z' ▸ l1 _ t p (z'.symm ▸ n :) ((q.and o).mono fun v m => (congrArg u m.2.2).trans m.1), fun φ p q =>
    (choice_q_H_pi_bound _ (analyticAt_pi_iff.2 p) ((q.and o).mono fun v m => ?_)).imp fun L u => (u.and o).mono fun v m => m.2.1.symm ▸ m.1⟩
  rw [m.2.2, m.1.2, c _ m.1.1]
theorem implies_target_from_hypothesis (c2 : structure_nonempty_galois_descent_framework) : local_constancy_from_eigenvalue := fun D α u a c hc n h n0 e => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨g, β, p, q, rfl, -, s, l, -⟩ := lex_surjective H K hc n
  have b := ((H.cn D).2.1 g p).1
  have i : ∀ v, g *ᵥ g⁻¹ *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_nonsing_inv g p.1.1, one_mulVec]
  have t := group_action_continuous_analytic_rigidity_jet_transfer b hc
  rw [mulVec_mulVec, nonsing_inv_mul g p.1.1, one_mulVec] at t
  simpa [fiber_set_bounded_dependence_structure, i] using t.eventually (l (fiber_set_bounded_dependence_structure D g 0 u) a (transform_preserves_class H ⟨.refl ℂ, _, _, 1, 1, hc, hc, ⟨by simp, by simp⟩, one_ne_zero, by
    simpa using group_action_analytic_solution.polynomial_data_structure.idempotent_padic_matrix_lie_algebra (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 hc)⟩ K p zero_mem_V h) (by simpa [fiber_set_bounded_dependence_structure] using n0) (((group_action_continuous_analytic_rigidity_jet_transfer p zero_mem_V).eventually e).mono fun y m => by
      simpa [fiber_set_bounded_dependence_structure, ← s] using (congrArg u (mulVec_mulVec y (map_to_real_x α) g)).symm.trans m))
end

end fast_growing_bounds_algebraic.irreducible_triple_structure.main_hypotheses_bundle_automorphic_transfer_framework_2
