import Proofs.lattice_weight_support
import Proofs.commutator_eigenvector_stability
import Proofs.lie_algebra_closure_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix Complex almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.L Filter Topology
open NormedSpace (exp)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {t : vec_2 D.n ℤ} {a b : vec_2 D.n ℂ}

def valuation_height_framework (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (y : vec_2 D.n ℝ) : Submodule ℂ (vec_2 D.n ℂ) :=
  LinearMap.ker (ad D.L ℂ (unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat t)))).mulVecLin ⊓
  ⨅ x ∈ D.shifted_set U y, (cons_bit U).comap (D.pm x).mulVecLin
theorem q_submodule_mem_iff : a ∈ valuation_height_framework U t y ↔ ad D.L ℂ (unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat t))) *ᵥ a = 0 ∧ ∀ x ∈ D.shifted_set U y, D.pm x *ᵥ a ∈ cons_bit U := by simp [valuation_height_framework]
theorem q_submodule_eq_alt : a ∈ valuation_height_framework U t y ↔ a ∈ product_at_index_definition D U t y := by
  rw [q_submodule_mem_iff, show unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat t)) = fun i => (t i : ℂ) from funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat], product_at_index_definition, span_equals, Set.mem_setOf]
theorem maps_into_submodule (h : x ∈ real_span_lie U) : unit_conjugate x ∈ cons_bit U := span_equals.le (Submodule.subset_span ⟨x, h, rfl⟩)
theorem span_le_iff {M : Type} [AddCommGroup M] [Module ℂ M] (f : vec_2 D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M} (h : ∀ u ∈ real_span_lie U, f (unit_conjugate u) ∈ W)
    (m : a ∈ cons_bit U) : f a ∈ W := (span_equals.ge.trans (Submodule.span_le.2 (Set.image_subset_iff.2 h) : _ ≤ W.comap f)) m
theorem exists_idempotent_projection (o : D.compatible_tau_lie U y) : ∃ π : sq_matrix D.n ℝ, π * π = π ∧ (∀ v, π.map ofReal *ᵥ v = 0 ↔ v ∈ cons_bit U) ∧ (∀ w, π *ᵥ w = 0 ↔ w ∈ real_span_lie U) ∧
    ∀ u ∈ real_span_lie U, Commute π (ad D.L ℝ u) := by
  obtain ⟨N, v, p⟩ := existence_of_nonsingular_matrix o
  have P : H.eigenvalue_submodule_operator_bound.good_pair_structure_good_pair_approximation D (real_span_lie U) N _ := ⟨transfer_structure_congruence.bounded_approximation_properties.poly_q_is p, fun a _ m => transfer_structure_congruence.bounded_approximation_properties.p_ne_two_jet_integral_uniqueness p a m, nondegenerate_on_span o⟩
  have triangular_action_conditions := (transfer_structure_congruence.bounded_approximation_properties.zeta_eval_pair p).ne'
  generalize matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds v = e at P
  have k : ∀ w, (1 - (N : ℝ)⁻¹ • e) *ᵥ w = 0 ↔ w ∈ real_span_lie U := fun w => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun q => q ▸ Submodule.smul_mem _ _ (P.mem w), fun m => by rw [P.span_implies m, inv_smul_smul₀ triangular_action_conditions]⟩
  refine ⟨_, by rw [mul_sub, mul_one, mul_smul_comm, (ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, (k _).2 (P.mem w), zero_mulVec] : _ * e = 0), smul_zero, sub_zero], fun v => ⟨fun q => ?_,
      span_le_iff (mulVecLin _) (W := ⊥) fun u m => (mat_vec_mul_commutes_real_embedding _ u).symm.trans (by rw [(k u).2 m]; rfl)⟩, k, fun u m =>
    (Commute.one_left _).sub_left ((P.monotone_sub (sub_implies_lie_sub o.2.1 u m)).smul_left _)⟩
  rw [group_action_analytic_solution.polynomial_data_structure.complex_decomposition_real_imag v, mulVec_add, mulVec_smul, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding] at q
  rw [group_action_analytic_solution.polynomial_data_structure.complex_decomposition_real_imag v]
  exact add_mem (maps_into_submodule ((k _).1 ((group_action_analytic_solution.polynomial_data_structure.re_part_of_embedded _ _).symm.trans (by rw [q, map_zero])))) (Submodule.smul_mem _ _
    (maps_into_submodule ((k _).1 ((group_action_analytic_solution.polynomial_data_structure.im_part_of_embedded _ _).symm.trans (by rw [q, map_zero])))))
open scoped Matrix.Norms.Operator in
theorem ad_mul_mem_q_submodule (G : field_data D U t y) (h : a ∈ cons_bit U) (k : b ∈ valuation_height_framework U t y) : ad D.L ℂ a *ᵥ b ∈ valuation_height_framework U t y := by
  refine span_le_iff ((mulVecBilin ℂ ℂ).flip b ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) (fun u m => ?_) h
  obtain ⟨l, hl⟩ := (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun z e => faithfulness_of_pairing fun w => by
    rw [ad_trace_bilinear_form, show ad D.L ℂ z = 0 from e, mul_zero, trace_zero])
  replace hl : ∀ z, l (ad D.L ℂ z) = z := LinearMap.congr_fun hl
  obtain ⟨π, -, p, -⟩ := exists_idempotent_projection (strong_implies_weak_condition G.1)
  refine q_submodule_mem_iff.2 ⟨(twisted_discriminant _ _ b).trans (by
    rw [(q_submodule_mem_iff.1 (q_submodule_eq_alt.2 (mem_set_implies_mem_target G (maps_into_submodule m)))).1, (q_submodule_mem_iff.1 k).1, ad_zero_simultaneous_diagonalization_lie]; simp), fun x n => ?_⟩
  have := H.galois_valuation_matrix_polynomial.mk_derivative_from_leibniz (((π.map ofReal * D.pm x).mulVecLin ∘ₗ l).restrictScalars ℝ) (ad D.L ℂ (unit_conjugate u)) (ad D.L ℂ b) fun s => by
    have e : s • ad D.L ℂ (unit_conjugate u) = (ad D.L ℝ (s • u)).map ofReal := by
      rw [← ad_complex_lifts_real, show unit_conjugate (s • u) = (s : ℂ) • unit_conjugate u from funext fun _ => ofReal_mul _ _, ad_smul_linear_bilinear_symplectic_bounds, coe_smul]
    have c : ∀ A : sq_matrix D.n ℝ, exp (A.map ofReal) = (exp A).map ofReal := fun A => (NormedSpace.map_exp (ofRealHom.mapMatrix : sq_matrix D.n ℝ →+* sq_matrix D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) A).symm
    have i := exp_delta_mul_exp_neg_delta (ad D.L ℂ (unit_conjugate (s • u)))
    have i' := mul_eq_one_comm.1 i
    have g := exp_conjugation_formula (L := D.L) (unit_conjugate (s • u))
    have st := sub_implies_lie_sub G.1.2.1 _ ((real_span_lie U).smul_mem s m)
    have q := (q_submodule_mem_iff.1 k).2 _ ⟨exp_ad_preserves_set (s • u) n.1, sub_mem (exp_preserves_invariant_submodule st x (sub_add_cancel x y ▸ add_mem n.2 G.1.2.2)) G.1.2.2⟩
    rw [pm_via_exponential, mat_vec_mul_commutes_real_embedding, ← c, ← ad_complex_lifts_real, g.adjoin_matrix i, conjugation_equivariance_simultaneous_diagonalization_lie_2 i',
      ← pm_via_exponential] at q
    replace q := span_le_iff (exp (-ad D.L ℂ (unit_conjugate (s • u)))).mulVecLin (fun w r => by
      rw [mulVecLin_apply, ← ad_negation_simultaneous_diagonalization_lie, show -unit_conjugate (s • u) = unit_conjugate (-(s • u)) from funext fun _ => (ofReal_neg _).symm, ad_complex_lifts_real, c,
        ← mat_vec_mul_commutes_real_embedding]
      exact maps_into_submodule (exp_preserves_invariant_submodule (sub_implies_lie_sub G.1.2.1 _ (neg_mem ((real_span_lie U).smul_mem s m))) w r)) q
    rw [mulVecLin_apply, mulVec_mulVec, ← mul_assoc, ← mul_assoc, i', one_mul, ← p, mulVec_mulVec, ← mul_assoc,
      ← mulVec_mulVec] at q
    rw [smul_neg, e, ← ad_complex_lifts_real]
    exact (congrArg (fun M => _ *ᵥ l M) ((g.action_preserves_membership i).ad_linear_expansion i' b).symm).trans ((congrArg _ (hl _)).trans q)
  rw [← ad_antisymmetry_lie_algebra_adjoint_properties] at this
  replace this := (congrArg ((π.map ofReal * D.pm x) *ᵥ ·) (hl _)).symm.trans this
  rwa [← mulVec_mulVec, p, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, neg_mem_iff] at this
theorem ad_mul_mem_q_submodule_both (G : field_data D U t y) (h : a ∈ valuation_height_framework U t y) (k : b ∈ valuation_height_framework U t y) : ad D.L ℂ a *ᵥ b ∈ valuation_height_framework U t y := by
  refine q_submodule_mem_iff.2 ⟨(twisted_discriminant _ _ b).trans (by rw [(q_submodule_mem_iff.1 h).1, (q_submodule_mem_iff.1 k).1, ad_zero_simultaneous_diagonalization_lie]; simp), fun x n => ?_⟩
  have h1 := (q_submodule_mem_iff.1 h).2 x n
  have matrix_right_inverse := (q_submodule_mem_iff.1 k).2 x n
  have z : ∀ a, adjoin_matrix D.L (unit_conjugate x) *ᵥ adjoin_matrix D.L (unit_conjugate x) *ᵥ (a - D.pm x *ᵥ a) = -(adjoin_matrix D.L (unit_conjugate x) *ᵥ (a - D.pm x *ᵥ a)) := fun a => by
    have c : ∀ v, adjoin_matrix D.L (unit_conjugate x) *ᵥ adjoin_matrix D.L (unit_conjugate x) *ᵥ adjoin_matrix D.L (unit_conjugate x) *ᵥ v = adjoin_matrix D.L (unit_conjugate x) *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, (real_vector_in_range (connectedComponentIn_subset _ _ n.1) : triple_nesting_nilpotent D.L (unit_conjugate x))]
    simp only [pm_via_exponential, p_plus, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_add, c, smul_mulVec, add_mulVec]
    module
  have d : ∀ a b, adjoin_matrix D.L (unit_conjugate x) *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (adjoin_matrix D.L (unit_conjugate x) *ᵥ a) *ᵥ b + ad D.L ℂ a *ᵥ adjoin_matrix D.L (unit_conjugate x) *ᵥ b :=
    fun a b => by rw [adjugate_mul_smul_Leibniz, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
  have w := add_mem ((q_submodule_mem_iff.1 (ad_mul_mem_q_submodule G h1 k)).2 x n) (neg_mem ((q_submodule_mem_iff.1 (ad_mul_mem_q_submodule G matrix_right_inverse (sub_mem h (q_submodule_eq_alt.2 (mem_set_implies_mem_target G h1))))).2 x n))
  have complex_norm_bound := z a
  have map_to_V := z b
  rw [← mulVec_neg, ← ad_antisymmetric_simultaneous_diagonalization_lie] at w
  rw [← add_sub_cancel (D.pm x *ᵥ a) a, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, ← congrArg (ad D.L ℂ (a - _) *ᵥ ·)
    (add_sub_cancel (D.pm x *ᵥ b) b), mulVec_add, mulVec_add, ← add_assoc]
  generalize a - D.pm x *ᵥ a = f, b - D.pm x *ᵥ b = f' at complex_norm_bound map_to_V w ⊢
  have c := congrArg (· *ᵥ ad D.L ℂ f *ᵥ f') (real_vector_in_range (connectedComponentIn_subset _ _ n.1) : triple_nesting_nilpotent D.L (unit_conjugate x))
  simp only [← mulVec_mulVec, d, mulVec_add, complex_norm_bound, map_to_V, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg] at c
  rwa [show D.pm x *ᵥ ad D.L ℂ f *ᵥ f' = 0 by
    simp only [pm_via_exponential, p_plus, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_add, complex_norm_bound, map_to_V, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg]
    linear_combination (norm := module) (-6⁻¹ : ℂ) • c, add_zero]
theorem det_analytic_on_univ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (f : V →ₗ[ℝ] sq_matrix n ℝ)
    (A : sq_matrix n ℝ) : AnalyticOnNhd ℝ (fun v => (f v + A).det) Set.univ := fun v _ => group_action_analytic_solution.analytic_matrix_valued_functions.matrix_entry_analytic_analytic_matrix_valued_functions.det fun i j =>
  (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations (entryLinearMap ℝ ℝ i j ∘ₗ f) v).add analyticAt_const
theorem det_nonzero_iff_kernel_inclusion {n : ℕ} {R : Type} [Field R] {π A : sq_matrix n R} (i : π * π = π) (c : Commute π A) :
    (A * π + (1 - π)).det ≠ 0 ↔ ∀ z, A *ᵥ z = 0 → π *ᵥ z = 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h z e => by_contra fun n => h ⟨_, n, by
    rw [mulVec_mulVec, add_mul, mul_assoc, sub_mul, i, one_mul, sub_self, add_zero, ← c.eq, ← mulVec_mulVec, e, mulVec_zero]⟩,
    fun h ⟨z, n, e⟩ => n ?_⟩
  have k := congrArg (π *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, mul_one, i, sub_self, add_zero, ← mul_assoc, c.eq, mulVec_zero] at k
  rw [mul_assoc, i] at k
  rwa [add_mulVec, k, zero_add, sub_mulVec, one_mulVec, ← i, ← mulVec_mulVec, h _ ((mulVec_mulVec _ _ _).trans k),
    sub_zero] at e
open scoped Matrix.Norms.Operator in
theorem eventually_exp_adjoint_decomposition {V : Submodule ℝ (vec_2 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ v ∈ V, ∃ k ∈ V, ad D.L ℝ y *ᵥ k = 0 ∧ t.1 = exp (ad D.L ℝ v) *ᵥ k := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := strict_fderiv_exp_composition_simultaneous_diagonalization_lie (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← ad_eq_linear_map, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  simp only [map_zero, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, ad_zero_simultaneous_diagonalization_lie,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine .of_forall fun v => ?_
  have k := add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))
  exact ⟨_, s y m v v.2, _, k, by
    rw [mulVec_add, mulVec_add, ad_self_zero, zero_add]
    exact (congrArg _ (ad_y_squared_neg_one (x := ad D.L ℝ y *ᵥ v) h ⟨_, rfl⟩)).trans (add_neg_cancel _),
    congrArg Subtype.val (hπ _ (exp_preserves_invariant_submodule (s _ (s y m v v.2)) _ k))⟩
theorem modified_evaluation_map (V : Submodule ℝ (vec_2 D.n ℝ)) {π : sq_matrix D.n ℝ} (i : π * π = π) (c : ∀ u ∈ V, Commute π (ad D.L ℝ u)) {a : V}
    (h : ∀ z, ad D.L ℝ a *ᵥ z = 0 → π *ᵥ z = 0) : (∀ᶠ v : V in 𝓝 a, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0) ∧
      ∀ b, ∃ᶠ v : V in 𝓝 b, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0 := by
  have analytic : AnalyticOnNhd ℝ (fun v : V => (ad D.L ℝ v * π + (1 - π)).det) Set.univ :=
    det_analytic_on_univ (LinearMap.mulRight ℝ π ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ V.subtype) (1 - π)
  simp only [← fun v : V => det_nonzero_iff_kernel_inclusion i (c v v.2)] at h ⊢
  exact ⟨analytic.continuous.continuousAt.eventually_ne h, fun b => not_eventually.1 fun e =>
    h (congrFun (analytic.eq_of_eventuallyEq analyticOnNhd_const e) a)⟩
theorem lift_preserves_property_probabilistic_independence_bounds (G : field_data D U t y) : ∃ b ∈ real_span_lie U, ad D.L ℝ y *ᵥ b = 0 ∧
    ∀ v, ad D.L ℂ (unit_conjugate b) *ᵥ v = 0 → v ∈ cons_bit U ∧ D.embed_right_real y *ᵥ v = 0 := by
  obtain ⟨π, i, -, p, c⟩ := exists_idempotent_projection (strong_implies_weak_condition G.1)
  obtain ⟨⟨m, trace_zero_sl2_subalgebra, my⟩, -, -, -, a, a1, a2⟩ := G
  have s := sub_implies_lie_sub trace_zero_sl2_subalgebra
  have wronskian_growth_bound : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ m).1
  obtain ⟨u, n, v, v1, k, matrix_right_inverse, matrix_left_inverse, e⟩ := (((modified_evaluation_map _ i c (a := ⟨_, coe_mem_real_span a1⟩) fun z e => (p z).2 (real_span_mono.2
    (show (⊥ : nat_le_mul_class D.n).comap (ad D.L ℚ a).mulVecLin ≤ U from a2) (span_rational_comap_iff.2 (by
      rw [← ad_real_commutes_with_coe, e]; exact zero_mem _)))).2 _).and_eventually (eventually_exp_adjoint_decomposition m s my)).exists
  obtain ⟨⟨b, bound_iterated, k_leq_R_bound⟩, n1, shift_two⟩ := (((modified_evaluation_map (real_span_lie U ⊓ LinearMap.ker (ad D.L ℝ y).mulVecLin) (π := -ad D.L ℝ y ^ 2) (by
    linear_combination (norm := noncomm_ring) wronskian_growth_bound * ad D.L ℝ y) (fun k e => (Commute.pow_left (sub_eq_zero.1
      ((ad_antisymmetry_lie_algebra_adjoint_properties y k).symm.trans ((congrArg _ e.2).trans ad_zero_simultaneous_diagonalization_lie))) 2).neg_left) (a := ⟨y, my, ad_self_zero y⟩) fun z q => by
        rw [neg_mulVec, pow_two, ← mulVec_mulVec, q, mulVec_zero, neg_zero]).2 _).and_eventually (modified_evaluation_map (real_span_lie U ⊓ LinearMap.ker
          (ad D.L ℝ y).mulVecLin) i (fun k e => c k e.1) (a := ⟨k, matrix_right_inverse, matrix_left_inverse⟩) fun w q => by
    have := exp_preserves_invariant_submodule (s _ (neg_mem v1)) _ ((p _).1 (n (exp (ad D.L ℝ v) *ᵥ w) (by rw [e, ← (exp_conjugation_formula v).commutator_x, q, mulVec_zero])))
    rwa [mulVec_mulVec, ad_negation_simultaneous_diagonalization_lie, mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta _), one_mulVec, ← p] at this).1).exists
  have r : ∀ z, ad D.L ℝ b *ᵥ z = 0 → unit_conjugate z ∈ cons_bit U ⊓ LinearMap.ker (D.embed_right_real y).mulVecLin := fun z e =>
    ⟨maps_into_submodule ((p z).1 (shift_two z e)), (group_action_analytic_solution.polynomial_data_structure.ad_complex_action_on_embedded y z).trans (by
      rw [← neg_neg (ad D.L ℝ y), ← wronskian_growth_bound, pow_succ', ← mul_neg, ← mulVec_mulVec, n1 z e, mulVec_zero]; rfl)⟩
  refine ⟨b, bound_iterated, k_leq_R_bound, fun v q => ?_⟩
  rw [group_action_analytic_solution.polynomial_data_structure.complex_decomposition_real_imag v, mulVec_add, mulVec_smul, group_action_analytic_solution.polynomial_data_structure.ad_complex_action_on_embedded, group_action_analytic_solution.polynomial_data_structure.ad_complex_action_on_embedded] at q
  have := add_mem (r _ ((group_action_analytic_solution.polynomial_data_structure.re_part_of_embedded _ _).symm.trans (by rw [q, map_zero]))) (Submodule.smul_mem _ I
    (r _ ((group_action_analytic_solution.polynomial_data_structure.im_part_of_embedded _ _).symm.trans (by rw [q, map_zero]))))
  rwa [← group_action_analytic_solution.polynomial_data_structure.complex_decomposition_real_imag v] at this
theorem annihilator_extension_q_submodule_and_formal_series (G : field_data D U t y) (h : a ∈ cons_bit U) (k : ∀ u ∈ U, ad D.L ℂ (unit_conjugate (int_to_rat_coe u)) *ᵥ a = 0)
    (e : ad D.L ℂ (unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat t))) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  have real_to_complex : ∀ (φ : ℂ →ₗ[ℚ] ℚ) u v, ad D.L ℂ (unit_conjugate (int_to_rat_coe u)) *ᵥ v = 0 → ad D.L ℚ u *ᵥ (φ ∘ v) = 0 := fun φ u v e => funext fun i => by
    have := congrArg φ (congrFun e i)
    rw [ad_complex_lifts_real, ad_real_commutes_with_coe] at this
    simpa [mulVec, dotProduct, map_to_real_x, ← Rat.smul_def] using this
  exact span_le_iff ((mulVecBilin ℂ ℂ).flip b ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) (U := U ⊓ D.exists_commute U) (W := ⊥) (fun u m => span_le_iff (mulVecLin _)
    (U := LinearMap.ker (ad D.L ℚ (cast_vec_int_to_rat t)).mulVecLin) (W := ⊥) (fun w r => (group_action_analytic_solution.polynomial_data_structure.ad_complex_action_on_embedded u w).trans (by
      rw [show ad D.L ℝ u *ᵥ w = 0 from ad_real_span_pair_closure (W := ⊥) (fun x a z c => by
        rw [G.2.2.2.1 x a.1 (fun a' q => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_iff_ad_zero.1 a.2 a' q, neg_zero]) z c]
        exact funext fun _ => Rat.cast_zero) u m w r]
      rfl)) (lie_algebra_galois_descent.2 fun φ => real_to_complex φ _ b e)) (lie_algebra_galois_descent.2 fun φ => ⟨lie_algebra_galois_descent.1 h φ, mem_iff_ad_zero.2 fun u m => real_to_complex φ u a (k u m)⟩)
theorem nondegeneracy_of_centralizer_pairing (o : D.compatible_tau_lie U y) (h : a ∈ cons_bit U) (k : ∀ u ∈ U, unit_conjugate (int_to_rat_coe u) ⬝ᵥ transpose_relation D.L ℂ *ᵥ a = 0) : a = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => Rat.cast_eq_zero.1 (congrFun (nondegenerate_on_span o _
    (coe_mem_real_span (lie_algebra_galois_descent.1 h φ)) (rational_orthogonality_lifts_to_real fun u m => by
      have := congrArg φ (k u m)
      rw [dotProduct_mulVec, show unit_conjugate (int_to_rat_coe u) ᵥ* transpose_relation D.L ℂ = fun i => ((u ᵥ* transpose_relation D.L ℚ) i : ℂ) from funext fun i => by
        simp [unit_conjugate, int_to_rat_coe, transpose_relation, vecMul, dotProduct]] at this
      rw [dot_product_symmetry, dotProduct_mulVec]
      simpa [dotProduct, ← Rat.smul_def] using this)) i)

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
