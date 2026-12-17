import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.weighted_poly_scaling
import Proofs.cone_analytic_proportionality
import Proofs.slice_differentiable_analytic

namespace vanishing_ideal_cone_geometry

open CategoryTheory AlgebraicGeometry Limits MvPolynomial galois_stabilizer_arithmetic axiom_bundle
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : field_structure_def}
set_option linter.unusedSectionVars false
namespace polynomial_evaluation_scaling

open ring_automorphism_lifting.K Filter Topology

theorem and_of_pred (h : complex_analytic_structure e Λ f) : AnalyticOnNhd ℂ f Set.univ :=
  analytic_on_nhd_of_differentiable isOpen_univ h.diff.differentiableOn

theorem ne_zero_of_equiv (h : complex_analytic_structure e Λ f) {z : E} {c : ℂ} {y : ι → ℂ} (k : f z = c • y) : c ≠ 0 := by
  rintro rfl
  exact h.ne z (k.trans (zero_smul _ _))

theorem lattice_discrete_topology (h : complex_analytic_structure e Λ f) : DiscreteTopology Λ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne 0)
  have d := (h.diff 0).hasFDerivAt
  have d' := (d.const_smul (f 0 i)).sub ((hasFDerivAt_pi'.1 d i).smul_const (f 0))
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (f 0 i • fderiv ℂ f 0 -
    ((ContinuousLinearMap.proj i).comp (fderiv ℂ f 0)).smulRight (f 0) : E →L[ℂ] ι → ℂ).toLinearMap
      (LinearMap.ker_eq_bot'.2 fun t ht => h.injective_linear_preserves_rank 0 t (fderiv ℂ f 0 t i / f 0 i) (by
        have : f 0 i • fderiv ℂ f 0 t = fderiv ℂ f 0 t i • f 0 := sub_eq_zero.1 ht
        rw [div_eq_inv_mul, mul_smul, ← this, inv_smul_smul₀ hi]))
  have := eventually_nhdsWithin_iff.1 (d'.eventually_ne (c := 0) ⟨K, hK⟩)
  obtain ⟨V, v1, v2, v3⟩ := eventually_nhds_iff.1 this
  refine discreteTopology_of_isOpen_singleton_zero (isOpen_induced_iff.2 ⟨V, v2, ?_⟩)
  refine Set.eq_singleton_iff_unique_mem.2 ⟨v3, fun x hx => Subtype.ext (by_contra fun c => ?_)⟩
  obtain ⟨a, ha⟩ := (h.inj x 0).2 (by simp)
  refine v1 x hx c ?_
  simp [ha, smul_smul, mul_comm]

end polynomial_evaluation_scaling

open polynomial_evaluation_scaling ring_automorphism_lifting.K Filter Topology

theorem complex_analytic_structure.integrality_gluing (h : complex_analytic_structure e Λ f) : ∃ b : Module.Basis (Fin (2 * Module.finrank ℂ E)) ℝ E,
    Λ = AddSubgroup.closure (Set.range b) := by
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := lattice_discrete_topology h
  have : IsZLattice ℝ L := ⟨by
    by_contra c
    obtain ⟨φ, p0, p1⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 c)
      inferInstance
    obtain ⟨C, c1, c2⟩ := h.compact_set_of_matrices
    obtain ⟨R, hR⟩ := c1.exists_bound_of_continuousOn φ.continuous_of_finiteDimensional.continuousOn
    obtain ⟨v, ratio_le_sum_cross⟩ := DFunLike.ne_iff.1 p0
    obtain ⟨w, period_matrix_col0, period_matrix_col1⟩ := c2 (((R + 1) / φ v) • v)
    have : φ (((R + 1) / φ v) • v - w) = 0 :=
      p1.le (Submodule.mem_map_of_mem (Submodule.subset_span period_matrix_col1))
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ratio_le_sum_cross, sub_eq_zero] at this
    have := (le_abs_self _).trans (hR w period_matrix_col0)
    linarith⟩
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  refine ⟨b.reindex (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans
    (finrank_real_of_complex E))), ?_⟩
  rw [b.range_reindex, ← Submodule.span_int_eq_addSubgroupClosure,
    Module.Basis.ofZLatticeBasis_span]
  rfl

theorem complex_analytic_structure.generic_fiber (h : complex_analytic_structure e Λ f) : Dense {z : E | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ} := by
  obtain ⟨C, c1, c2⟩ := h.compact_set_of_matrices
  obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
  refine fun z => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (R / ε))
  have n0 : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  obtain ⟨w, period_matrix_col0, period_matrix_col1⟩ := c2 (n • z)
  refine ⟨z - (n : ℝ)⁻¹ • w, ⟨n, by exact_mod_cast n0.ne', ?_⟩, ?_⟩
  · rwa [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n (_ • w), smul_inv_smul₀ n0.ne']
  · rw [dist_self_sub_right, norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ n0]
    exact (hR w period_matrix_col0).trans_lt ((div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hn))

theorem complex_analytic_structure.f_is_additive (h : complex_analytic_structure e Λ f) (h' : complex_analytic_structure e Λ' f') {J : Type} [Fintype J]
    (T : (J → E) →L[ℂ] E') (hT : ∀ z, (∀ j, z j ∈ Λ) → T z ∈ Λ') :
    entropy_admissibility e (fun (z : J → E) j => f (z j)) fun z => f' (T z) := by
  have a1 : ∀ j, AnalyticOnNhd ℂ (fun z : J → E => f (z j)) Set.univ := fun j =>
    analytic_on_nhd_of_differentiable isOpen_univ (h.diff.comp (differentiable_apply j)).differentiableOn
  have R := patched_algebra_field_extension (U := Set.univ) (ι := fun _ : J => ι) (g := fun j (z : J → E) => f (z j))
    (f := fun z => f' (T z)) ⟨isOpen_univ, isPreconnected_univ, a1, fun u _ j => h.ne _, by
      obtain ⟨C, c1, c2⟩ := h.compact_set_of_matrices
      choose w period_matrix_col0 period_matrix_col1 using c2
      exact ⟨_, isCompact_univ_pi fun _ => c1, Set.subset_univ _, fun u _ =>
        ⟨fun j => w (u j), fun j _ => period_matrix_col0 _, fun j => (h.inj _ _).2 (period_matrix_col1 _)⟩⟩, fun u _ t k => by
      funext j
      obtain ⟨c, hc⟩ := k j
      rw [show fderiv ℂ (fun z : J → E => f (z j)) u = _ from
        ((h.diff (u j)).hasFDerivAt.comp u (hasFDerivAt_apply j u)).fderiv] at hc
      exact h.injective_linear_preserves_rank _ _ c hc⟩
    (fun u _ u' _ k N hN => by
      have : Tendsto (fun w => w + (u - u')) (𝓝 u') (𝓝 u) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      refine (this.eventually hN).mono fun w hw => ⟨_, hw, fun j => (h.inj _ _).2 ?_⟩
      simpa using (h.inj _ _).1 (k j))
    (analytic_on_nhd_of_differentiable isOpen_univ (h'.diff.comp T.differentiable).differentiableOn)
    (fun u _ => h'.ne _) fun u _ u' _ k => (h'.inj _ _).2 (by
      rw [← map_sub]
      exact hT _ fun j => (h.inj _ _).1 (k j))
  intro a₀
  obtain ⟨p, d, p1, p2, main_composite_result_height_bounds⟩ := R ⟨a₀, trivial⟩
  obtain ⟨B, l, π, l1, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times⟩ := field_extension_transfer_eval (σ := Σ _ : J, ι) e
  obtain ⟨k₀, h₀⟩ := Function.ne_iff.1 p2
  obtain ⟨b, hb⟩ := not_forall.1 (mt (cp_log_q_times_H1_pi_le_q_times (p k₀) _) h₀)
  have field_extension_valuation_closure : ∀ k, IsWeightedHomogeneous (fun s : Σ _ : J, ι => Finsupp.single s.1 1) (π b (p k)) d :=
    fun k m hm => p1 k fun c => hm (by rw [sum_type_cardinality_bound, c, map_zero])
  refine ⟨fun k => π b (p k), d, field_extension_valuation_closure, Function.ne_iff.2 ⟨k₀, hb⟩, fun a => ?_⟩
  have key : ∀ k k', eval₂ e (fun s => f (a s.1) s.2) (π b (p k)) * f' (T a) k' =
      eval₂ e (fun s => f (a s.1) s.2) (π b (p k')) * f' (T a) k := fun k k' => by
    have c1 : ∀ s : Σ _ : J, ι, Continuous fun a : J → E => f (a s.1) s.2 := fun s =>
      (continuous_apply s.2).comp (h.diff.continuous.comp (continuous_apply s.1))
    have c2 : ∀ k, Continuous fun a : J → E => f' (T a) k := fun k =>
      (continuous_apply k).comp (h'.diff.continuous.comp T.continuous)
    refine congrFun (((matrix_content e c1 _).mul (c2 k')).ext_on (dense_pi Set.univ fun _ _ => h.generic_fiber)
      ((matrix_content e c1 _).mul (c2 k)) fun a ha => ?_) a
    choose n n0 hn using fun j => ha j trivial
    choose c x hx using fun j => h.alg _ _ (n0 j) (hn j)
    obtain ⟨c', y, hy⟩ := h'.alg (T a) (∏ j, n j) (Finset.prod_ne_zero_iff.2 fun j _ => n0 j) (by
      rw [← map_nsmul]
      refine hT _ fun j => ?_
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ j)
      rw [hm, mul_comm, Pi.smul_apply, mul_smul]
      exact Λ.nsmul_mem (hn j) m)
    obtain ⟨r, hr⟩ := main_composite_result_height_bounds ⟨a, trivial⟩
    have c0 := fun j => ne_zero_of_equiv h (hx j)
    obtain ⟨t, t0, ht⟩ := weighted_homogeneous_eval_scaling_exists (ι := fun _ => ι) (RingHom.id ℂ) c0 d
    obtain ⟨t', -, ht'⟩ := weighted_homogeneous_eval_scaling_exists (ι := fun _ => ι) e c0 d
    have e1 : ∀ k, t * eval (fun s => e (x s.1 s.2)) (p k) = r * (c' * e (y k)) := fun k => by
      have := congrFun hr k
      simp only [hx, hy, Pi.smul_apply, smul_eq_mul] at this
      rw [← this, ht _ _ (p1 k)]
      rfl
    have e2 : e (y k') * eval (fun s => e (x s.1 s.2)) (p k) =
        e (y k) * eval (fun s => e (x s.1 s.2)) (p k') :=
      mul_left_cancel₀ t0 (by linear_combination e (y k') * e1 k - e (y k) * e1 k')
    have phi_preserves_sum_condition := congrArg (fun z => e (l b z)) e2
    simp only [l1, ← H1_pi_plus_terms_le_exp_T, map_mul] at phi_preserves_sum_condition
    simp only [Pi.mul_apply, hx, hy, Pi.smul_apply, smul_eq_mul]
    rw [ht' _ _ (field_extension_valuation_closure k), ht' _ _ (field_extension_valuation_closure k'), eval_comp_ring_hom e fun s : Σ _ : J, ι => x s.1 s.2,
      eval_comp_ring_hom e fun s : Σ _ : J, ι => x s.1 s.2]
    linear_combination t' * c' * phi_preserves_sum_condition
  obtain ⟨k', hk⟩ := Function.ne_iff.1 (h'.ne (T a))
  exact ⟨eval₂ e (fun s => f (a s.1) s.2) (π b (p k')) / f' (T a) k', funext fun k => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ hk]⟩

theorem complex_analytic_structure.lattice_map_image_in_span (h : complex_analytic_structure e Λ f) (h' : complex_analytic_structure e Λ' f') {J : Type} [Fintype J]
    (T : (J → E) →L[ℂ] E') (hT : ∀ z, (∀ j, z j ∈ Λ) → T z ∈ Λ') {z : J → E}
    (hz : ∀ j, ∃ (c : ℂ) (y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic), f (z j) = c • fun i => e (y i)) :
    ∃ (c : ℂ) (y : κ → algebraic_closure_Q_galois_stabilizer_arithmetic), f' (T z) = c • fun i => e (y i) := by
  obtain ⟨p, d, p1, p2, c', main_composite_result_height_bounds⟩ := (h.f_is_additive h' T hT z).imp fun _ k => k.imp fun _ k =>
    And.intro k.1 (And.intro k.2.1 (k.2.2 z))
  choose c x hx using hz
  obtain ⟨t, -, ht⟩ := weighted_homogeneous_eval_scaling_exists (ι := fun _ => ι) e (fun j => ne_zero_of_equiv h (hx j)) d
  have c0 : c' ≠ 0 := by
    rintro rfl
    exact p2 (main_composite_result_height_bounds.trans (zero_smul _ _))
  refine ⟨c'⁻¹ * t, fun k => eval (fun s => x s.1 s.2) (p k), funext fun k => ?_⟩
  have := congrFun main_composite_result_height_bounds k
  simp only [hx, Pi.smul_apply, smul_eq_mul] at this
  rw [ht _ _ (p1 k), eval_comp_ring_hom e fun s : Σ _ : J, ι => x s.1 s.2] at this
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, this, inv_mul_cancel_left₀ c0]

theorem complex_analytic_structure.implies_alg_closed (h : complex_analytic_structure e Λ f) {y : ι → ℂ} (hy : y ≠ 0) (k : ∀ (p : MvPolynomial ι algebraic_closure_Q_galois_stabilizer_arithmetic) d,
    p.IsHomogeneous d → (∀ z, eval₂ e (f z) p = 0) → eval₂ e y p = 0) :
    ∃ (z : E) (c : ℂ), y = c • f z := by
  have C : Cone Set.univ f := ⟨isOpen_univ, isPreconnected_univ, and_of_pred h, fun u _ => h.ne u, by
    obtain ⟨C, c1, c2⟩ := h.compact_set_of_matrices
    exact ⟨C, c1, Set.subset_univ _, fun u _ => (c2 u).imp fun w k => ⟨k.1, (h.inj _ _).2 k.2⟩⟩,
    fun u _ => h.injective_linear_preserves_rank u⟩
  obtain ⟨B, l, π, -, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times⟩ := field_extension_transfer_eval (σ := ι) e
  refine (C.cone_zero_set_characterization hy fun P hP => ?_).imp fun _ k => k.2
  rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun d hd => cp_log_q_times_H1_pi_le_q_times _ _ fun b => ?_
  have q0 := homogeneousComponent_isHomogeneous d P
  have field_extension_valuation_closure : (π b (homogeneousComponent d P)).IsHomogeneous d :=
    fun m hm => q0 fun c => hm (by rw [sum_type_cardinality_bound, c, map_zero])
  refine k _ d field_extension_valuation_closure fun z => congrFun ((matrix_content e (fun i => (continuous_apply i).comp
    h.diff.continuous) _).ext_on h.generic_fiber continuous_const fun z ⟨n, n0, hn⟩ => ?_) z
  obtain ⟨c, x, hx⟩ := h.alg z n n0 hn
  have : ∑ i ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial i (eval (f z) (homogeneousComponent i P)) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← hP z trivial t, Polynomial.eval_finsetSum]
      conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (eval_homogeneous_scaling_polynomial_evaluation_scaling (RingHom.id ℂ) t _ (homogeneousComponent_isHomogeneous i P)).symm
  have e1 := congrArg (Polynomial.coeff · d) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_pos hd,
    Polynomial.coeff_zero] at e1
  have e2 := eval_homogeneous_scaling_polynomial_evaluation_scaling (RingHom.id ℂ) c (fun i => e (x i)) q0
  rw [← hx] at e2
  have phi_preserves_sum_condition : eval (fun i => e (x i)) (homogeneousComponent d P) = 0 :=
    (mul_eq_zero.1 (e2.symm.trans e1)).resolve_left (pow_ne_zero _ (ne_zero_of_equiv h hx))
  change eval₂ e (f z) _ = 0
  rw [hx, eval_homogeneous_scaling_polynomial_evaluation_scaling e c _ field_extension_valuation_closure, eval_comp_ring_hom, H1_pi_plus_terms_le_exp_T, phi_preserves_sum_condition, map_zero, map_zero, mul_zero]

end vanishing_ideal_cone_geometry
