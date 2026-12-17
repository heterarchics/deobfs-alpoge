import Proofs.algebra_hom_extension
import Proofs.valuation_subgroup_factorization
import Proofs.lattice_inverse_pair
import Proofs.valuation_ring_lift
import Proofs.height_pairing_transfer
import Proofs.equiv_adjoint_intertwining

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.algebraic_hom_extension
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.galois_analytic_division_framework.B Filter
open almost_complex_lattice_automorphic.galois_analytic_division_framework.G (good_element_structure_graded_factorization_step theta_submodule mk block_embed extend_by_zero_on_subtype action_membership)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition analytic_on_chart_iff zero_mem_V)
open almost_complex_lattice_automorphic.transfer_structure_congruence.Ab (apply_group_element_at_index lam)
open almost_complex_lattice_automorphic.existence_large_set (aeval_scaled_homogeneous_subring_filter_adjoin)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} {z : vec_2 D.n ℝ} (l : Top.morphism_data_spectral_diophantine_framework D₁ D α z)
include l

open Complex in
theorem affine_map_preserves_domain (Y : good_element_structure_graded_factorization_step) {f : vec_2 D.n ℝ → ℂ} (k : f ∈ D.tempered_analytic_functions) : (fun y => f (map_to_real_x α *ᵥ y + z)) ∈ D₁.tempered_analytic_functions := by
  obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.matrix_entry_bound_conjTranspose D₁) (Y.matrix_entry_bound_conjTranspose D)
  obtain ⟨o, C, k, b⟩ := k
  have m : ∀ x ∈ c.Ω, map_to_real_x α *ᵥ c.pt x + z ∈ D.X := fun x hx => l.mem _ (c.bij.1 x hx).1
  obtain ⟨A, p, e⟩ := (map_to_real_x α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(analytic_on_chart_iff c).2 ((((analytic_on_chart_iff c').1 o).comp (f := fun v => c'.cd (map_to_real_x α *ᵥ c.pt v + z)) (fun v h => ?_) fun v h =>
    (c'.bij.2 _ (m v h)).1).congr fun v h => congrArg f (c'.bij.2 _ (m v h)).2.1.symm), |C| * (1 + A + ‖z‖) ^ k, k, fun y hy =>
      (b _ (l.mem y hy)).trans ?_⟩
  · obtain ⟨G, e, -⟩ := apply_group_element_at_index c' Y.hc Y.ce (m v h)
    have a1 : (map_to_real_x α).map ofReal * D₁.embed_right_real (c.pt v) = D.embed_right_real (map_to_real_x α *ᵥ c.pt v + z) * (map_to_real_x α).map ofReal := by
      rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, L.ad_complex_lifts_real, L.ad_complex_lifts_real]
      exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) ((transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ad_equiv_real l.lie _).trans (by
        rw [L.ad_additive_adjoint_structure_constants, Matrix.add_mul, l.exists_commute.1, add_zero]))).trans (Matrix.map_mul (f := ofRealHom)))
    have a2 : (map_to_real_x α).map ofReal * D₁.pm (c.pt v) = D.pm (map_to_real_x α *ᵥ c.pt v + z) * (map_to_real_x α).map ofReal := by
      simp only [data_bundle_almost_complex_lattice_automorphic.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
    generalize map_to_real_x α = g at m e a2 ⊢
    obtain ⟨F, -, hF⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c'
    have o := c.op.1.eventually_mem h
    have d1 := ((LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.analytic.1 v h).differentiableAt.hasFDerivAt).add_const z
    have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v :=
      (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v + z) v ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations (F.restrictScalars ℝ) _).comp
        (group_action_analytic_solution.analytic_matrix_valued_functions.analytic_at_coe_map Y.hc Y.ce zero_mem_V (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
          (o.mono fun x hx => (hF _ (m x hx)).symm)
    obtain ⟨m1, double_poly_map, -⟩ := c'.bij.2 _ (m v h)
    have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v + z)) v
      (c'.analytic.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
        (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
    refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D₁.pm (c.pt v) * c.B))).mulVecLin)
      d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
    have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v + z)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
      congrArg (· w) e1
    have q := lam c' Y.hc Y.ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w)
    rw [e2, double_poly_map, L.mat_vec_mul_commutes_real_embedding, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c Y.hc Y.ce h, mulVec_smul] at q
    change (G * _) *ᵥ w = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero q, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, e, one_mulVec]
  have : ‖map_to_real_x α *ᵥ y + z‖ ≤ A * ‖y‖ + ‖z‖ := (norm_add_le _ _).trans (add_le_add (e y) le_rfl)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y, norm_nonneg z]) k) (by positivity) (abs_nonneg C)
open MvPolynomial Top.height_pairing_transfer transfer_structure_congruence in
theorem to_onnf_abbrev (field_special_element_in_closure : F.special_element_in_closure) (pd : matrix_entries_are_polynomials_of_degree_le) (lp : direct_sum_preserves_structure) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) (sp : transfer_structure_congruence.step_2_commutator_property) (p_lifts_to_ring : all_decomposable) (C : D.galois_descent_data_approximation_admissibility) (C₁ : D₁.galois_descent_data_approximation_admissibility) {x} (hx : x ∈ D₁.X) :
    {x' ∈ D.X | ∀ n (Q : MvPolynomial (_ × _) algebraic_closure_Q_in_C), Q.IsHomogeneous n → (∀ y ∈ D₁.X, aeval (fun p => C₁.θ 3 y p.1 *
      C.θ 3 (map_to_real_x α *ᵥ y + z) p.2) Q = 0) → aeval (fun p => C₁.θ 3 x p.1 * C.θ 3 x' p.2) Q = 0}.Countable := by
  obtain ⟨E, e, perm_cond_apply⟩ := pd D₁ D
  obtain ⟨U, -, -, hU⟩ := (sp D₁).1
  obtain ⟨G, to_onnf_abbrev⟩ := (direct_sum_submodule_correspondence_instance D₁ D E e perm_cond_apply).1 U α
  have g_bound := ((direct_sum_submodule_correspondence_instance D₁ D E e perm_cond_apply).2.2 U α G to_onnf_abbrev).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (field_special_element_in_closure D₁).2.2 ⊤ D₁.y₀ ⟨zero_mem_V, fun _ _ _ _ => trivial, L.mem_real_span_top⟩⟩
  obtain ⟨bounded_index_implies_property, nat_literal_bound⟩ := adjointed_module_structure_transfer l.lie l.exists_commute cm (l.mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, relation_monotone_zero_level⟩ := p_lifts_to_ring D₁ D E e perm_cond_apply C₁ C 3 U α G y₁ _ three_pos dvd_rfl nat_literal_bound to_onnf_abbrev
  have sg : ∀ y y', slice_by_index e (C₁.θ 3) (C.θ 3) (probability_x e y y') = fun p => C₁.θ 3 y p.1 * C.θ 3 y' p.2 := fun y y' =>
    _root_.funext fun p => by rw [slice_by_index, coprod_map_apply_inl, coprod_map_apply_inr]
  refine (lead_from_matrix (z := z) e lp perm_cond_apply g_bound y₁ x).mono fun x' ⟨h1, h2⟩ => t2.ge ⟨(perm_cond_apply.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩
  obtain ⟨n, P, a, -, rfl⟩ := t1 hf
  refine (Submodule.span_le (p := LinearMap.ker (aeval (slice_by_index e (C₁.θ 3) (C.θ 3) (probability_x e x x'))).toLinearMap)).2 ?_ (relation_monotone_zero_level cm bounded_index_implies_property n P a fun τ b => (t2.le b).2 _ hf)
  rintro Q ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩
  obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap algebraic_closure_Q_in_C ℂ) (x := Q)).2 fun c k => by
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 k; exact ⟨⟨_, pm_identity d⟩, rfl⟩
  refine (aeval_map_algebraMap ℂ _ Q).trans (sg x x' ▸ h2 n Q (.of_map Subtype.val_injective q_bracket_bound) fun y hy => sg y _ ▸
    (aeval_map_algebraMap ℂ _ Q).symm.trans (ev_negation_identity _ (bounded_lattice_approximation.subset_of_saturation _ _ ⟨(perm_cond_apply.2.1 _ _).2 ⟨hy, l.mem y hy⟩, ?_⟩)))
  rw [degree_six_exceptional_bound, g_bound, add_sub_add_right_eq_sub, mulVec_sub]
  exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
omit l
variable {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {C : D.galois_descent_data_approximation_admissibility} {M : ℕ} {m : T.main_structure_graded_algebra_evaluation_complex}
theorem scalar_mult_eval_in_domain (t : ℂˣ) (f : T.R) : (fun y => T.ev (t • o.sec y) f) ∈ symplectic_family_condition D := by
  obtain ⟨N, g, d, rfl⟩ := T.to_onnf_abbrev f
  refine Set.mem_of_eq_of_mem (by ext; simp [fun j => ev_homogeneous_scaling (d j)]) (sum_mem fun j (_ : j ∈ Finset.range N) =>
    (symplectic_family_condition D).smul_mem (x := fun y => T.ev (o.sec y) (g j)) ?_ (t.1 ^ j))
  obtain ⟨A, a, b⟩ := T.cocycle_ray_open (g j)
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact ((o.theta_specialization M j _ p).2 ⟨1, fun _ => 1, fun _ => g j, fun _ => ⟨d j, fun a γ s t => b a (q a γ s t)⟩, by simp⟩).1
variable {o}
open MvPolynomial in
theorem multinomial_representation_exists (coefficient_true_branch : galois_analytic_division_framework.morphism_transfer_property) (p : 0 < M) (t : 3 ∣ M) (is : Is o 1 C M m) (x : T.X) : ∃ (B : _ → MvPolynomial m.κ algebraic_closure_Q_in_C) (s : T.X → ℂ), s x ≠ 0 ∧
    ∀ x i, aeval (fun k => T.ev x (m.z k)) (B i) = C.θ 3 (o.pr x) i * s x := by
  obtain ⟨A, l⟩ := exists_subgroup_for_N (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := ev_nonzero_from_zeta (measurable_bounded_measurable_bounded_integrability.from_membership D).choose_spec p t is coefficient_true_branch 3 A three_pos dvd_rfl l
  simp only [measurable_bounded_measurable_bounded_integrability.scaled_y0, measurable_bounded_measurable_bounded_integrability.hom_identity_action] at vr
  choose s s0 e using vr
  obtain ⟨k, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (pr_maps_to_D_X (o := o) x))
  choose B q using fun I => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full (b I)).1 fun g k =>
    (dg I).2 g ((l g).2 (((is.tag_of g).1 k).imp fun _ => And.imp_left fun s => transfer_structure_congruence.set_antitone_in_M t s)))
  exact ⟨fun i => B (Fin.cons i fun _ => k), fun x => s x * C.θ 3 (o.pr x) k ^ a, mul_ne_zero (s0 x) (pow_ne_zero _ n), fun x i =>
    (comp_aeval_apply _ _ _).symm.trans ((congrArg _ (q _)).trans ((e x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm])))⟩
theorem from_valuation_subring_factorization (Y : good_element_structure_graded_factorization_step) (reflection_fixes_v : galois_analytic_division_framework.analytic_division_lemma) (coefficient_true_branch : galois_analytic_division_framework.morphism_transfer_property) (pd : transfer_structure_congruence.matrix_entries_are_polynomials_of_degree_le) (lp : transfer_structure_congruence.direct_sum_preserves_structure) (direct_sum_submodule_correspondence_instance : transfer_structure_congruence.direct_sum_submodule_correspondence) (sp : transfer_structure_congruence.step_2_commutator_property) (p_lifts_to_ring : transfer_structure_congruence.all_decomposable) (f_preserves_bound : existence_of_extension_with_monic_polynomial_valuation_frobenius_approximation) :
    extension_property_2 := by
  intro D C M T o m p t is D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ h_sub_fin α z l
  obtain ⟨T', m', e, can, f_preserves_bound⟩ := f_preserves_bound D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ h_sub_fin
  obtain ⟨c, -⟩ := Y.matrix_entry_bound_conjTranspose D₁
  haveI := galois_analytic_division_framework.G.affine_set Y (D := D₁)
  haveI := galois_analytic_division_framework.G.p_adic_norm_formula c Y reflection_fixes_v
  choose τ h_ring_witness using fun x => (o₁.im.2 _ x).1 (o₁.sc _ (pr_maps_to_D_X x)).1
  have embed_to_r_vector : ∀ {T D} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (t : ℂˣ), ∀ y ∈ D.X, o.pr (t • o.sec y) = y := fun o t y k => ((o.im.2 _ _).2 ⟨t, rfl⟩).symm.trans (o.sc y k).1
  have weight_div_mul_left : ∀ f, (fun y => T.ev (o.sec (map_to_real_x α *ᵥ y + z)) f) ∈ D₁.tempered_analytic_functions := fun f => by simpa only [one_smul] using affine_map_preserves_domain l Y (scalar_mult_eval_in_domain o 1 f)
  obtain ⟨S, s1, s2, cancellation_mod_three⟩ : ∃ S : good_tuple_structure_polynomial_representation_and_determinant_solvers m m₁ (theta_submodule D₁), (∀ y, S.σ y = o₁.sec y) ∧ (∀ x, S.π x = o₁.pr x) ∧ ∀ y, S.l y = o.sec (map_to_real_x α *ᵥ y + z) :=
    ⟨⟨_, fun x => ⟨_, pr_maps_to_D_X x⟩, τ, _, fun x => (h_ring_witness x).symm, fun t y => ⟨Subtype.ext (embed_to_r_vector o₁ t y y.2), (inv_mul_eq_one.1 (measurable_bounded_measurable_bounded_integrability.unit_trivial_if_ev_invariant (m := m₁)
      (x := o₁.sec y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 ((h_ring_witness _).trans (by rw [embed_to_r_vector o₁ t y y.2]))]))⟩, fun t f => (mk (scalar_mult_eval_in_domain o₁ t f)).2,
      fun f => (mk (weight_div_mul_left f)).2, fun x₁ => ⟨_, (to_onnf_abbrev l Y.field_special_element_in_closure pd lp direct_sum_submodule_correspondence_instance sp p_lifts_to_ring C C₁ (pr_maps_to_D_X (o := o₁) x₁)).image o.sec, fun x h => by
        refine ((o.im.2 _ x).1 (o.sc _ (pr_maps_to_D_X x)).1).imp fun s q => ⟨_, ⟨_, ⟨pr_maps_to_D_X x, fun n Q a b => ?_⟩, rfl⟩, q⟩
        obtain ⟨⟨B, u, u0, i⟩, B₁, v, v0, j⟩ := And.intro (multinomial_representation_exists coefficient_true_branch p t is x) (multinomial_representation_exists coefficient_true_branch p₁ t₁ h_sub_fin x₁)
        have k : ∀ x₁ x, MvPolynomial.aeval (twist_unit m m₁ x₁ x) (MvPolynomial.aeval (fun p => (B₁ p.1).rename .inl * (B p.2).rename .inr) Q) =
            MvPolynomial.aeval (fun p => C₁.θ 3 (o₁.pr x₁) p.1 * C.θ 3 (o.pr x) p.2) Q * (v x₁ * u x) ^ n := fun x₁ x => by
          rw [MvPolynomial.comp_aeval_apply, ← aeval_scaled_homogeneous_subring_filter_adjoin a]
          simp only [map_mul, MvPolynomial.aeval_rename, twist_unit, Sum.elim_comp_inl, Sum.elim_comp_inr, i, j, mul_mul_mul_comm]
        exact (mul_eq_zero.1 ((k _ _).symm.trans (h _ fun y t s => by
          rw [k, embed_to_r_vector o₁ t y y.2, embed_to_r_vector o s _ (l.mem y y.2), b y y.2, zero_mul]))).resolve_right (pow_ne_zero _ (mul_ne_zero v0 u0))⟩⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨b, index_three, N, W, ok, block_to_move_alt⟩ := S.diophantine_union
  choose ι n0 using fun y => m.zeta_one_nonzero (S.l y)
  obtain ⟨s, ws⟩ : ∃ s : Fin N → D₁.X → ℂ, ∀ a i y, W a i y = s a y * S.η i y :=
    ⟨fun a y => W a (ι y) y / S.η (ι y) y, fun a i y => (eq_div_of_mul_eq (n0 y) ((ok a).2 i _ y)).trans (mul_div_right_comm _ _ _)⟩
  have hs : ∀ a, DifferentiableOn ℂ (fun v => block_embed (s a) (c.pt v)) c.Ω := fun a v h => by
    have d := (analytic_on_chart_iff c).1 (weight_div_mul_left (m.z (ι ⟨_, (c.bij.1 v h).1⟩))).1 v h
    have n := cancellation_mod_three _ ▸ n0 ⟨_, (c.bij.1 v h).1⟩
    refine (((analytic_on_chart_iff c).1 (action_membership ⟨_, ((ok a).1 (ι ⟨_, (c.bij.1 v h).1⟩)).1⟩).1 v h).mul (d.inv n)).congr_of_eventuallyEq_of_mem ?_ h
    filter_upwards [Tendsto.eventually_ne d.continuousWithinAt n, self_mem_nhdsWithin] with u q r
    refine (eq_mul_inv_iff_mul_eq₀ q).2 ?_
    simp only [extend_by_zero_on_subtype _ (c.bij.1 u r).1, ws, good_tuple_structure_polynomial_representation_and_determinant_solvers.η, cancellation_mod_three]
  have sc : ∀ (t : ℂˣ) y, S.π (e.x (t • y)) = S.π (e.x y) ∧ S.τ (e.x (t • y)) = t * S.τ (e.x y) := fun t y => by
    have := S.e' (t * S.τ (e.x y)) (S.π (e.x y)); rwa [mul_smul, S.e, ← (e.act y).1] at this
  let σ (a y) := (S.τ (e.x y)).1 ^ b * s a (S.π (e.x y))
  let Λ (a) : T.R →ₐ[algebraic_closure_Q_in_C] (T'.X → ℂ) := Pi.algHom _ _ fun y =>
    (Polynomial.eval₂AlgHom (T.ev (S.l (S.π (e.x y)))) (σ a y) fun _ => .all _ _).comp T.indicator_nnreal_module_map_teichmuller
  have ev : ∀ a j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → ∀ y, Λ a f y = σ a y ^ j * T.ev (S.l (S.π (e.x y))) f := fun a j f d y =>
    (congrArg (Polynomial.eval₂ _ _) (graded_map_of_graded_component d)).trans ((Polynomial.eval₂_monomial _ _).trans (mul_comm _ _))
  have hm : ∀ a j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → parabolic_automorphism_structure (b * j) (Λ a f) := fun a j f d t y => by
    simp only [ev a j f d, σ, sc, Units.val_mul, mul_pow, pow_mul, mul_assoc]
  have k : ∀ a j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → (E T').toRingHom.IsIntegralElem (Λ a f) → Λ a f ∈ (E T').range := fun a j f d ⟨P, q, r⟩ =>
    ((f_preserves_bound _ _ (hm a j f d)).2 ⟨(analytic_on_chart_iff c).2 ((((hs a).pow j).mul ((analytic_on_chart_iff c).1 (weight_div_mul_left f).1)).congr fun v h => by
      have := S.e' 1 ⟨_, (c.bij.1 v h).1⟩
      rw [one_smul, s1] at this
      simp [ev a j f d, σ, this, extend_by_zero_on_subtype _ (c.bij.1 v h).1, cancellation_mod_three]), P, q, fun y =>
      (Polynomial.hom_eval₂ P _ (Pi.evalRingHom (fun _ => ℂ) y) _).symm.trans (congrFun r y)⟩).imp fun _ => funext
  let ψ := (AlgEquiv.ofInjective (E T') fun _ _ q => ev_eq_implies_f_eq_f (congrFun q)).symm
  have h_homogeneous_psi : ∀ u, E T' (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (E T').range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (E T').range := m.infl_bound_via_A (S := ((E T').range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => let ⟨P, q, r⟩ := ((ok a).1 i).2
        k a 1 _ (m.integer_matrix_one i) ⟨_, q.map (e.r : T₁.R →+* T'.R), (Polynomial.eval₂_map _ _ _).trans ((Polynomial.eval₂_congr
          (RingHom.ext fun f => funext fun y => by exact (e.act y).2.2 f) (funext fun y => by simp [ev a 1 _ (m.integer_matrix_one i), σ, ws, good_tuple_structure_polynomial_representation_and_determinant_solvers.η, mul_assoc]; rfl) rfl).trans
          ((Polynomial.hom_eval₂ P _ (Pi.ringHom fun y => Pi.evalRingHom (fun _ => ℂ) (e.x y)) _).symm.trans ((congrArg _ r).trans (map_zero _))))⟩
    obtain ⟨n, g, d, rfl⟩ := T.to_onnf_abbrev f
    letI := (E T').toRingHom.toAlgebra
    exact map_sum (Λ a) _ _ ▸ sum_mem fun j _ => k a j _ (d j) ((m.all_elements_integral (g j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (E T').range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => h_homogeneous_psi ⟨_, u f f.2⟩) :)
  refine ⟨T', m', e, ⟨_, N, fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), σ, b, ⟨index_three, fun a j f d =>
    ⟨(h_homogeneous_psi ⟨_, r a f⟩).symm.subst (motive := parabolic_automorphism_structure _) (hm a j f d), fun y => (congrFun (h_homogeneous_psi _) y).trans (ev a j f d y)⟩⟩, fun y =>
      (block_to_move_alt (S.π (e.x y))).imp fun a ⟨i, n⟩ => mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (left_ne_zero_of_mul (ws a i _ ▸ n))⟩,
    can, fun y => ?_, fun j f d => ((f_preserves_bound j _ d).1 ⟨f, fun _ => rfl⟩).1⟩
  rw [← s2]
  exact (congrArg o.pr (cancellation_mod_three _)).trans (o.sc _ (l.mem _ (S.π _).2)).1

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.algebraic_hom_extension
