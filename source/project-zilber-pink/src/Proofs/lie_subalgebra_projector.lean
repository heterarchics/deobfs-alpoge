import Proofs.nilpotent_adjoint_action
import Proofs.height_growth_bounded
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N.subalgebra_projector_decomposition
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.N.linear_combination_adjoint (delta_to_real_matrix linear_combination_map_apply_linear_combination_adjoint exponential_linearity G G_at_zero_vanishes G_analytic_at G_tendsto_zero_to_one G_is_in_domain fderiv_G_at_zero e2_satisfies_linear_combination_adjoint pm_mulVec_linear_combination_eigen)
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {x₀ x y : vec_2 D.n ℝ} {Q : sq_matrix D.n ℝ}

theorem ad_mul_stays_in_subspace (h : D.compatible_tau_lie U x₀) : ∀ z ∈ real_span_lie U, ad D.L ℝ x₀ *ᵥ z ∈ real_span_lie U := fun _ hz =>
  (real_span_le_iff (W := (real_span_lie U).comap (ad D.L ℝ x₀).mulVecLin)).2 h.2.2 hz
theorem ad_mul_stays_in_subspace_general (h : D.compatible_tau_lie U x₀) {s : vec_2 D.n ℝ} (hs : s ∈ real_span_lie U) : ∀ z ∈ real_span_lie U, ad D.L ℝ s *ᵥ z ∈ real_span_lie U := fun _ hz =>
  (real_span_le_iff (W := (real_span_lie U).comap (ad D.L ℝ s).mulVecLin)).2 (fun u hu => by
    show ad D.L ℝ s *ᵥ int_to_rat_coe u ∈ real_span_lie U
    rw [ad_antisymmetric_simultaneous_diagonalization_lie]
    exact neg_mem ((real_span_le_iff (W := (real_span_lie U).comap (ad D.L ℝ (int_to_rat_coe u)).mulVecLin)).2 (fun v boolean_component_weight =>
      show ad D.L ℝ (int_to_rat_coe u) *ᵥ int_to_rat_coe v ∈ real_span_lie U from ad_real_mulVec_coe (L := D.L) u v ▸ coe_mem_real_span (h.2.1 u hu v boolean_component_weight)) hs)) hz
theorem maps_into {z : vec_2 D.n ℝ} (h : z ∈ real_span_lie U) : unit_conjugate z ∈ cons_bit U :=
  lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 h (φ ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ))

theorem proj (h : D.compatible_tau_lie U x₀) : ∃ Q : sq_matrix D.n ℝ, (∀ z, Q *ᵥ z = 0 ↔ z ∈ real_span_lie U) ∧
    ∀ s, (∀ z ∈ real_span_lie U, ad D.L ℝ s *ᵥ z ∈ real_span_lie U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q := by
  obtain ⟨W, hW, hc⟩ : ∃ W : Submodule ℝ (vec_2 D.n ℝ), (∀ w, w ∈ W ↔ ∀ z ∈ real_span_lie U, z ⬝ᵥ transpose_relation D.L ℝ *ᵥ w = 0) ∧
      (Disjoint (real_span_lie U) W → IsCompl (real_span_lie U) W) :=
    ⟨(toBilin' (transpose_relation D.L ℝ)).orthogonal (real_span_lie U), fun w => forall₂_congr fun z _ => by
      rw [← toBilin'_apply'], (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun a b e => by
        rwa [toBilin'_apply', dot_product_symmetry, ← toBilin'_apply'] at e).2⟩
  have d : ∀ w ∈ real_span_lie U, w ∈ W → w = 0 := fun w a b => by_contra fun n => by
    have p := (matrix_regularity_and_sqrt.x_in_eigenspace h.1).2.dotProduct_mulVec_pos n
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, dot_product_symmetry, (hW w).1 b _ (by
      rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem a (Submodule.smul_mem _ _ (ad_mul_stays_in_subspace h _ (ad_mul_stays_in_subspace h _ a)))), neg_zero] at p
    exact lt_irrefl _ p
  choose a a1 b bound_iterated e using fun i => Submodule.mem_sup.1
    ((hc (Submodule.disjoint_def.2 d)).sup_eq_top.ge (Submodule.mem_top (x := Pi.single i (1 : ℝ))))
  have q : ∀ z, (of b)ᵀ *ᵥ z ∈ W ∧ z - (of b)ᵀ *ᵥ z ∈ real_span_lie U := fun z => by
    have : (of b)ᵀ *ᵥ z = ∑ i, z i • b i := by rw [mulVec_transpose, vecMul_eq_sum]; rfl
    rw [this]
    refine ⟨sum_mem fun i _ => W.smul_mem _ (bound_iterated i), ?_⟩
    nth_rewrite 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => by rw [← smul_sub, ← e, add_sub_cancel_right]; exact Submodule.smul_mem _ _ (a1 i)
  generalize (of b)ᵀ = Q at q
  refine ⟨Q, fun z => ⟨fun e => by simpa only [e, sub_zero] using (q z).2, fun hz =>
    d _ (sub_sub_cancel z (Q *ᵥ z) ▸ sub_mem hz (q z).2) (q z).1⟩, fun s hs => mulVec_injective (funext fun z => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (d _ ?_ (sub_mem (q _).1 ((hW _).2 fun u hu => ?_)))
  · have := sub_mem (hs _ (q z).2) (q (ad D.L ℝ s *ᵥ z)).2
    rwa [mulVec_sub, sub_sub_sub_cancel_left] at this
  · exact neg_eq_zero.1 ((ad_skew_orthogonality s u _).symm.trans ((hW _).1 (q z).1 _ (hs u hu)))

theorem monotone_sub {s : vec_2 D.n ℝ} (h : Q * ad D.L ℝ s = ad D.L ℝ s * Q) : Commute (Q.map ofReal) (D.embed_right_real s) := by
  rw [embed_right_real, ad_complex_lifts_real]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans (h ▸ Matrix.map_mul (f := ofRealHom))

def hypothesis_structure_nonzero_weights (Q : sq_matrix D.n ℝ) (x : vec_2 D.n ℝ) (g : sq_matrix D.n ℂ) : Prop :=
  Commute (Q.map ofReal) g ∧ Q.map ofReal *ᵥ g *ᵥ unit_conjugate x = Q.map ofReal *ᵥ unit_conjugate x
theorem hypothesis_structure_nonzero_weights.mul {g g' : sq_matrix D.n ℂ} (h : hypothesis_structure_nonzero_weights Q x g) (h' : hypothesis_structure_nonzero_weights Q x g') : hypothesis_structure_nonzero_weights Q x (g * g') := ⟨h.1.mul_right h'.1, by
  rw [← mulVec_mulVec, mulVec_mulVec _ _ g, h.1, ← mulVec_mulVec, h'.2, mulVec_mulVec, ← h.1, ← mulVec_mulVec, h.2]⟩
theorem e2_is_good_element (h : D.compatible_tau_lie U x₀) (q_bracket_bound : ∀ z, Q *ᵥ z = 0 ↔ z ∈ real_span_lie U)
    (pm_identity : ∀ s, (∀ z ∈ real_span_lie U, ad D.L ℝ s *ᵥ z ∈ real_span_lie U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q)
    (hx : Commute (Q.map ofReal) (D.embed_right_real x)) {Z : vec_2 D.n ℂ} (one_point_weighted_sum_probabilistic_independence_bounds : Z ∈ cons_bit U) : hypothesis_structure_nonzero_weights Q x (D.e2 Z) := by
  have h1 : Commute (Q.map ofReal) (ad D.L ℂ Z) ∧ Q.map ofReal *ᵥ Z = 0 := by
    induction one_point_weighted_sum_probabilistic_independence_bounds using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨monotone_sub (pm_identity _ (ad_mul_stays_in_subspace_general h (coe_mem_real_span hu))), (mat_vec_mul_commutes_real_embedding _ _).symm.trans (by
        rw [(q_bracket_bound _).2 (coe_mem_real_span hu)]; exact funext fun _ => ofReal_zero)⟩
    | zero => exact ⟨by rw [ad_zero_simultaneous_diagonalization_lie]; exact Commute.zero_right _, mulVec_zero _⟩
    | add a b _ _ ha hb => exact ⟨by rw [ad_additive_adjoint_structure_constants]; exact ha.1.add_right hb.1, by rw [mulVec_add, ha.2, hb.2, add_zero]⟩
    | smul t a _ ha => exact ⟨by rw [ad_smul_linear_bilinear_symplectic_bounds]; exact ha.1.smul_right t, by rw [mulVec_smul, ha.2, smul_zero]⟩
  have h2 : Q.map ofReal *ᵥ ad D.L ℂ Z *ᵥ unit_conjugate x = 0 := by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, mulVec_mulVec, show Q.map ofReal * ad D.L ℂ (unit_conjugate x) = _ from hx, ← mulVec_mulVec, h1.2,
      mulVec_zero, neg_zero]
  refine ⟨((Commute.one_right _).add_right h1.1).add_right ((h1.1.pow_right 2).smul_right _), ?_⟩
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_add, h2, mulVec_smul,
    mulVec_mulVec, h1.1, ← mulVec_mulVec, h2, mulVec_zero, smul_zero, add_zero, add_zero]

theorem times_x (h : x ∈ D.X) : D.embed_right_real x * D.filter_add_step x = I • D.filter_add_step x ∧ D.filter_add_step x * D.embed_right_real x = I • D.filter_add_step x := by
  have h3 : D.embed_right_real x ^ 3 = -D.embed_right_real x := matrix_regularity_and_sqrt.uniform_ball h
  have c : Commute (D.embed_right_real x) (D.filter_add_step x) :=
    ((((Commute.refl _).smul_right I).add_right ((Commute.refl _).pow_right 2)).smul_right _).neg_right
  rw [← c, and_self_iff, filter_add_step]
  generalize D.embed_right_real x = A at h3
  rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
    smul_smul I, I_mul_I, neg_one_smul, add_comm]

theorem good_element_implies_kernel (property_N : structural_axioms) (hx : x ∈ D.X) (h : Commute (Q.map ofReal) (D.embed_right_real x)) {g : sq_matrix D.n ℂ} (h1 : is_good_transform D g)
    (h2 : hypothesis_structure_nonzero_weights Q x g) (t : is_fixed_point_condition D g x y) : Q *ᵥ (y - x) = 0 := by
  have k : D.good_matrix_predicate (Q.map ofReal) x := by
    have a : Commute (Q.map ofReal) (D.pm x) := ((h.smul_right I).sub_right (h.pow_right 2)).smul_right _
    have b : Commute (Q.map ofReal) (D.filter_add_step x) := (((h.smul_right I).add_right (h.pow_right 2)).smul_right _).neg_right
    have a' : D.pm x * D.pm x = D.pm x := matrix_regularity_and_sqrt.conjugate_matrix_is_idempotent (matrix_regularity_and_sqrt.uniform_ball hx)
    have b' : D.filter_add_step x * D.filter_add_step x = D.filter_add_step x := matrix_regularity_and_sqrt.pos_sqrt_mul_eigen_one (times_x hx).2
    exact ⟨by rw [← a, mul_assoc, mul_sub, mul_one, a', sub_self, mul_zero],
      by rw [mul_assoc, b, ← mul_assoc, sub_mul, one_mul, b', sub_self, zero_mul]⟩
  have c := ((property_N D).2.2 y t.1).2.2.1 Q (((((property_N D).2.2 x hx).2.2.2 g y h1 t).2.2 _).2 (by
    rwa [mul_assoc, h2.1, nonsing_inv_mul_cancel_left _ _ h1.1]))
  have e : D.embed_right_real y *ᵥ (unit_conjugate y - g *ᵥ unit_conjugate x) = I • (unit_conjugate y - g *ᵥ unit_conjugate x) := by
    rw [← t.2, mulVec_mulVec, (times_x t.1).1, smul_mulVec]
  have e1 : Q.map ofReal *ᵥ (unit_conjugate y - g *ᵥ unit_conjugate x) = unit_conjugate (Q *ᵥ (y - x)) := by
    rw [mulVec_sub, h2.2, ← mulVec_sub, mat_vec_mul_commutes_real_embedding]
    exact congrArg _ (funext fun i => (ofReal_sub _ _).symm)
  replace e := congrArg (Q.map ofReal *ᵥ ·) e
  beta_reduce at e
  rw [mulVec_mulVec, monotone_sub c, ← mulVec_mulVec, mulVec_smul, e1, embed_right_real, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding] at e
  generalize Q *ᵥ (y - x) = s at e
  exact funext fun i => by simpa [unit_conjugate] using (congrArg im (congrFun e i)).symm

theorem G_decomposition_and_orthogonality (a : D.cone_data_approximation_admissibility) (h : x ∈ D.X) (V : Submodule ℂ (vec_2 D.n ℂ)) (hV : ∀ z, D.pm x *ᵥ delta_to_real_matrix a ℂ z ∈ V) :
    ∃ (k : ℕ) (ξ : Fin k → vec_2 D.n ℂ) (l : vec_2 D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)), a.m + k = Module.finrank ℂ V ∧
      (∀ i, ξ i ∈ V) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ delta_to_real_matrix a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l V := by
  let f := (D.pm x).mulVecLin ∘ₗ delta_to_real_matrix a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let b := Module.finBasis ℂ ↥(W ⊓ V)
  let T := f.coprod ((W ⊓ V).subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ delta_to_real_matrix a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  have kappa_injective : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (linear_combination_adjoint.inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e'))
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective kappa_injective
  have trace_zero_sl2_subalgebra : LinearMap.range T = V := le_antisymm (by
    rintro _ ⟨p, rfl⟩
    exact add_mem (hV p.1) (b.equivFun.symm p.2).2.2) fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    exact ⟨(z, b.equivFun ⟨w', m, (V.add_mem_iff_right (hV z)).1 e⟩),
      congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  have r := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 kappa_injective)
  rw [trace_zero_sl2_subalgebra, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at r
  refine ⟨_, fun i => (b i).1, l, r.symm, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p,
    fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := trace_zero_sl2_subalgebra.ge m
  obtain ⟨p', rfl⟩ := trace_zero_sl2_subalgebra.ge m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

theorem slice_decomposition_from_composition (ch : arc_relation_property) (property_N : structural_axioms) (jet_universe_contains_special_set : spectral_data_statement) (le_H_plus_one_times_pi : F.gram_matrix_determinant) : matrix_entrywise_analytic_complex_structure_analytic_matrices.slice_decomposition_height_growth_analytic := by
  intro D a U x₀ hn hN
  have h := hn.1
  obtain ⟨-, -, -, -, -, s1, s2, -⟩ := le_H_plus_one_times_pi D U x₀ hn
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := proj hn
  have integer_matrix_one : ∀ z, delta_to_real_matrix a ℂ z ∈ cons_bit U := fun z => linear_combination_map_apply_linear_combination_adjoint a z ▸ sum_mem fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hN j, funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat]⟩)
  have total_scale : ∀ Z ∈ cons_bit U, D.embed_right_real x₀ *ᵥ Z ∈ cons_bit U := fun Z one_point_weighted_sum_probabilistic_independence_bounds =>
    (Submodule.span_le (p := (cons_bit U).comap (D.embed_right_real x₀).mulVecLin)).2 (by
      rintro _ ⟨u, hu, rfl⟩
      show ad D.L ℂ (unit_conjugate x₀) *ᵥ unit_conjugate (int_to_rat_coe u) ∈ cons_bit U
      rw [ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding]
      exact maps_into (hn.2.2 u hu)) one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨k, ξ, l, hk, neg_varpi_le_xi, hl, rel_index_multiplicative_formula⟩ := G_decomposition_and_orthogonality a h (D.slice U x₀) fun z => ⟨by
    rw [pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (total_scale _ (integer_matrix_one z))) (total_scale _ (total_scale _ (integer_matrix_one z)))), _, rfl⟩
  have hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i := fun i => by
    obtain ⟨w, e⟩ := (neg_varpi_le_xi i).2
    rw [← e, mulVecLin_apply, mulVec_mulVec, show D.pm x₀ * D.pm x₀ = D.pm x₀ from matrix_regularity_and_sqrt.conjugate_matrix_is_idempotent (matrix_regularity_and_sqrt.uniform_ball h)]
  have c0 := monotone_sub (pm_identity _ (ad_mul_stays_in_subspace hn))
  refine ⟨k, ξ, hk.trans s2, neg_varpi_le_xi, fun z x y hx t => ⟨t.1, ?_⟩, fun O hO => ?_⟩
  · have c := monotone_sub (pm_identity x fun u hu => by
      rw [← sub_add_cancel x x₀, ad_additive_adjoint_structure_constants, add_mulVec]
      exact add_mem (ad_mul_stays_in_subspace_general hn hx.2 u hu) (ad_mul_stays_in_subspace hn u hu))
    exact sub_add_sub_cancel y x x₀ ▸ add_mem ((q_bracket_bound _).1 (good_element_implies_kernel property_N hx.1 c (e2_satisfies_linear_combination_adjoint a property_N z)
      (e2_is_good_element hn q_bracket_bound pm_identity c (exponential_linearity a z ▸ integer_matrix_one z)) t)) hx.2
  obtain ⟨Φ, phi_is_analytic, fderiv_phi_at_identity, phi_equiv_frame⟩ := jet_universe_contains_special_set D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (property_N D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, is_fixed_point_condition D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((G_tendsto_zero_to_one a ξ).eventually (phi_equiv_frame _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (G_is_in_domain a property_N h hξ p)
      ⟨y, e'⟩
  rw [← G_at_zero_vanishes a ξ] at phi_is_analytic fderiv_phi_at_identity
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (phi_is_analytic.hasStrictFDerivAt.comp 0 (G_analytic_at a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := bracket_structure D.n) (G a ξ) 0 p)) = p
    rw [fderiv_G_at_zero, fderiv_phi_at_identity _ rfl, mulVec_add, pm_mulVec_linear_combination_eigen hξ, hl]
  obtain ⟨y, t, e⟩ := ev.self_of_nhds
  rw [G_at_zero_vanishes] at t
  rw [(c _ _ matrix_regularity_and_sqrt.one_is_in_domain (matrix_regularity_and_sqrt.unit_one_diagonal h)).1 y t] at e
  have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
  rw [S.map_nhds_eq_of_equiv, ← e] at m
  filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt
    ((c1 x₀ h).mono (show D.shifted_set U x₀ ⊆ D.X from fun _ h => h.1))) m, self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
  have w : y ∈ D.shifted_set U x₀ := ⟨t.1, (q_bracket_bound _).1 (good_element_implies_kernel property_N h c0 (G_is_in_domain a property_N h hξ p) ((e2_is_good_element hn q_bracket_bound pm_identity c0
    (exponential_linearity a p.1 ▸ integer_matrix_one p.1)).mul (e2_is_good_element hn q_bracket_bound pm_identity c0 (sum_mem fun i _ => Submodule.smul_mem _ _ (neg_varpi_le_xi i).1))) t)⟩
  have := rel_index_multiplicative_formula ((s1 y t.1).1 w) ((s1 x hx.1).1 hx) ((congrArg l e).trans f)
  exact ⟨p, o, (c _ _ ((property_N D).1 _ (n _ (c2 x hx.1).1)) (c2 x hx.1).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩

end almost_complex_lattice_automorphic.N.subalgebra_projector_decomposition
