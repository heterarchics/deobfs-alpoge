import Proofs.bilinear_height_bounds
import Proofs.bounded_growth_family

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main
open height_chain_conjectures.K height_chain_conjectures.T
open E291425 (dual_algebraic_closure_Q complex_structure_matrix)
open MvPolynomial hiding funext
open Matrix hiding map
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul

theorem exists_fixed_equivariant_map (g : ℕ → GL (Fin 3) dual_algebraic_closure_Q) :
    ∃ G : GL (Fin 3) Q, ∀ y, ∀ᶠ n in germ_filter, to_int_finsupp n (G.1 *ᵥ y) = (g n).1 *ᵥ to_int_finsupp n y := by
  obtain ⟨G, e⟩ : ∃ G : Matrix (Fin 3) (Fin 3) Q, ∀ y, ∀ᶠ n in germ_filter, to_int_finsupp n (G *ᵥ y) = (g n).1 *ᵥ to_int_finsupp n y :=
    ⟨of fun i j => block_map dual_algebraic_closure_Q fun n => (g n).1 i j, fun y => (eventually_all.2 fun i => germ_eq_seq_eventually_eq
      (f := ∑ j, (fun n => (g n).1 i j) * germ_rep (y j)) (Eq.trans (Finset.sum_congr rfl fun j _ => by
        rw [map_mul, show block_map dual_algebraic_closure_Q (germ_rep (y j)) = y j from germ_rep_coe_eq_id _]; rfl) (map_sum (block_map dual_algebraic_closure_Q) _ _).symm)).mono
      fun n h => funext fun i => (h i).trans (Finset.sum_apply _ _ _)⟩
  obtain ⟨G, rfl⟩ : IsUnit G := mulVec_injective_iff_isUnit.1 fun y y' h => funext fun i => germ_eq_iff_ae_rep_eq.2
    (((e y).and (e y')).mono fun n a => congrFun (mulVec_injective_iff_isUnit.2 (g n).isUnit
      (a.1.symm.trans ((congrArg (to_int_finsupp n) h).trans a.2))) i)
  exact ⟨G, e⟩

theorem lie_algebra_local_bound_property (den : frame_data_structures.valuation_span_membership) (affine_transform : frame_data_structures.existence_of_Hodge_point) (fin_measurable : height_bound_statement_approximation_germ_main) : property_approximation_germ_main := fun δ S f residue_field_alg_inst A B hA hB dg z hz z' hz' => by
  obtain ⟨g, hg⟩ := exists_fixed_equivariant_map fun n => (S.d n).g
  have p : transcendence_setup_transcendence_approximation_main (fun n => (S.d n).D) fun n => (S.d n).U := .of_forall fun n => ⟨(S.d n).lam_ge_1, (S.d n).one.2⟩
  have ap : ∀ a (y : Fin 3 → Q), ∀ᶠ n in germ_filter, to_int_finsupp n (f.primrec_fst_of_tuple^[a] y) = ((S.d n).f.up (S.d n).σ)^[a] (to_int_finsupp n y) := fun a y => by
    filter_upwards [residue_field_alg_inst.pow a, eventually_all.2 fun i => S.approx_commutes_with_aeval y ((f.pow a).F i)] with n u v
    rw [← f.pow_eval_iterate, ← u]
    exact funext v
  obtain ⟨G, constraint_function, h_frame_closure, p1, p2⟩ : ∃ G : embedding_data_multivariate_system_framework Q 2, complex_structure_matrix G ∧ frame_data_structures.closure_under_ops_analytic_closure_operations (subfield_bounded_by_D_w (fun n => (S.d n).D) fun n => (S.d n).U) G ∧
      (∀ y, eval (g.1 *ᵥ y) G = 0 → eval (g.1 *ᵥ f.primrec_fst_of_tuple y) G = 0) ∧ ∀ y, aeval y (A * B) = 0 → eval (g.1 *ᵥ y) G = 0 := by
    obtain ⟨_, ⟨G, ideal_dimension_formula, G2⟩, p1, p2⟩ := existence_of_invariant_polynomial_predicate (g := g) den affine_transform (bounded_set_is_subring p) f (S.two.trans_eq residue_field_alg_inst.1.symm)
      (fun y a b a_anticommutes_with_b e i j => (membership_iff_scalar_bounded p).2 (number_theoretic_transfer.map_div_2 p ⟨1, by
        filter_upwards [hg y, ap a y, ap b y] with n u v w
        rw [u]
        exact ((S.d n).flat _ ⟨b, a, 1, a_anticommutes_with_b, by rw [← v, ← w, e, one_smul]⟩).trans (le_mul_of_one_le_left
          (zero_le_one.trans (S.d n).one.2) (by simpa using (S.d n).lam_ge_1))⟩ i j)) (A * B)
      (mul_ne_zero hA.1.1 hB.1.1) fun E a b => (a.dvd_or_dvd b).elim (hA.2 E a) (hB.2 E a)
    exact ⟨_, (complex_structure_matrix.is_nonzero_homogeneous_intro (ideal_dimension_formula.2.map _) ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 ideal_dimension_formula.1)).1,
      fun α => by rw [coeff_map]; exact Subtype.prop _, fun y a => (G2 _).2 (p1 y ((G2 y).1 a)), fun y a => (G2 y).2 (p2 y a)⟩
  obtain ⟨c', hc'⟩ := bounded_growth_of_members p (z := fun α : G.support => G.coeff α) fun α => h_frame_closure α
  have key : ∀ y, eval (g.1 *ᵥ y) G = 0 ↔ ∀ᶠ n in germ_filter, eval ((S.d n).g.1 *ᵥ to_int_finsupp n y) (swap_sum_components n G) = 0 := fun y =>
    eval_zero_iff_homogeneous.trans (eventually_congr ((hg y).mono fun n h => by rw [h]))
  have inv := germ_finite_forall_swap (p := fun n y => eval ((S.d n).g.1 *ᵥ y) (swap_sum_components n G) = 0 →
      eval ((S.d n).g.1 *ᵥ (S.d n).f.up (S.d n).σ y) (swap_sum_components n G) = 0) fun y => Ultrafilter.eventually_imp.2 fun h =>
    (((key _).1 (p1 y ((key y).2 h))).and (ap 1 y)).mono fun n a =>
      (congrArg (fun x => eval ((S.d n).g.1 *ᵥ x) (swap_sum_components n G)) a.2).symm.trans a.1
  have sub := germ_finite_forall_swap (p := fun n y => eval y (S.lift_mv_poly n (A * B)) = 0 → eval ((S.d n).g.1 *ᵥ y) (swap_sum_components n G) = 0) fun y =>
    Ultrafilter.eventually_imp.2 fun h => (key y).1 (p2 y (S.aeval_vanishing_from_eval.2 h))
  have ev : ∀ z ∈ S.Y 0, ∀ᶠ n in germ_filter, ∃ t : finsupp_zmod_p dual_algebraic_closure_Q 1, t ≠ 0 ∧ kigami_limit_function t ≤ (S.d n).τ ∧
      germ_rep (algebraMap S.algebraic_closure_type Q (eval (z ∘ .inl) A)) n = eval t (bind₁ (S.ι n 0) (S.lift_mv_poly n A)) ∧
      germ_rep (algebraMap S.algebraic_closure_type Q (eval (z ∘ .inl) B)) n = eval t (bind₁ (S.ι n 0) (S.lift_mv_poly n B)) := fun z hz => by
    filter_upwards [hz, S.approx_commutes_with_aeval (fun i => (z (.inl i) : Q)) A, S.approx_commutes_with_aeval (fun i => (z (.inl i) : Q)) B, S.index_shift_eventually 0 0]
      with n u a b l
    obtain ⟨t, x, e⟩ := u
    obtain ⟨t0, t1⟩ := (S.d n).low _ (by omega) t x
    rw [show to_int_finsupp n (fun i => (z (.inl i) : Q)) = fun i => eval ((S.d n).σ ∘ t) (S.ι n 0 i) from
      funext fun i => congrFun e (.inl i), ← eval_bind_one_eq_ev_compose] at a b
    exact ⟨_, fun w => t0 (funext fun i => (map_eq_zero _).1 (congrFun w i)), (height_chain_conjectures.X.height_of_composed_vector _ _).trans_le t1,
      (congrArg (germ_rep · n) (S.eval_coe_eq_aeval_coe _ A)).trans a, (congrArg (germ_rep · n) (S.eval_coe_eq_aeval_coe _ B)).trans b⟩
  obtain ⟨c, hc⟩ := fin_measurable δ G.totalDegree S.two
  have i := polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth
  have k := polynomially_bounded_transcendence_valuation_bounds.const
  obtain ⟨C, hC⟩ := ((i.mul (k A.totalDegree)).mul ((k 2).add ((k 4).mul ((k 1).add (((k c).mul (i.pow c)).mul
    ((k 1).add ((k c').mul (i.pow c')))))))).chain_module_at_index
  refine Subfield.mem_comap.2 ((membership_iff_scalar_bounded S.degree_tau_bound_convergence).2 ⟨C, ?_⟩)
  rw [map_div₀, map_mul, map_mul]
  have e1 := ev z hz
  have e2 := ev z' hz'
  generalize algebraMap S.algebraic_closure_type Q (eval (z ∘ .inl) A) = x1 at e1 ⊢
  generalize algebraMap S.algebraic_closure_type Q (eval (z ∘ .inl) B) = C0prime_lower_bound at e1 ⊢
  generalize algebraMap S.algebraic_closure_type Q (eval (z' ∘ .inl) A) = n0_cubed_le_n at e2 ⊢
  generalize algebraMap S.algebraic_closure_type Q (eval (z' ∘ .inl) B) = delta_le_v0_times_2T at e2 ⊢
  filter_upwards [e1, e2, germ_div_eventually_div (x1 * delta_le_v0_times_2T) (C0prime_lower_bound * n0_cubed_le_n), germ_mul_eventually_mul x1 delta_le_v0_times_2T, germ_mul_eventually_mul C0prime_lower_bound n0_cubed_le_n, inv, sub, hc',
    eval_germ_poly_coeff_eventually (τ := Fin 3) (K := dual_algebraic_closure_Q), trunc_preserves_property_eventually constraint_function, trunc_preserves_total_degree_eventually G, germ_filter_cofinite c, S.index_shift_eventually 0 G.totalDegree, S.block_matrix_mul_lattice_reduction_congruence A B]
    with n e1 e2 r1 r2 real_inequality_convexity inv sub hc' co scale_integer_matrix dq cn lv a_anticommutes_with_b
  obtain ⟨t, t0, t1, a1, a2⟩ := e1
  obtain ⟨t', s0, s1, a3, a_le_t_minus_invR_times_J_with_Q⟩ := e2
  obtain ⟨sc_inv_lam_pow_le_one, subfield_containment_prop⟩ := (S.d n).one
  rw [r1, r2, real_inequality_convexity, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q]
  refine (ratio_of_evaluations_height_bound (H := (S.d n).τ + c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + ((S.d n).U + c' * ((S.d n).D : ℝ) ^ c' *
    (S.d n).U) / (δ : ℝ) ^ (S.d n).J)) ((S.specialization_preserves_homogeneity hA.1.2 n).aeval _ (S.probability_x n 0).hom.1)
    ((S.specialization_preserves_homogeneity (dg ▸ hB.1.2) n).aeval _ (S.probability_x n 0).hom.1) (fun r w => (hc n _ cn _ _ (S.tag_of n 0) 0 r scale_integer_matrix dq.le inv
      (le_trans (le_of_eq_of_le (congrArg kigami_limit_function (funext fun α => co G α)) (height_chain_conjectures.X.height_comp_le (fun α : (swap_sum_components n G).support =>
        (⟨α, mem_support_iff.2 (eval_germ_poly_coeff_nonzero_implies (mem_support_iff.1 α.2))⟩ : G.support)) (to_int_finsupp n fun α => G.coeff α))) hc') (Nat.zero_le _) lv.2.2
      (sub _ ?_)).trans (le_add_of_nonneg_left (by positivity))) t0 s0 (t1.trans (le_add_of_nonneg_right (by positivity)))
    (s1.trans (le_add_of_nonneg_right (by positivity)))).trans ?_
  · rw [a_anticommutes_with_b, map_mul, Function.iterate_zero_apply, ← eval_bind1_map_commute, ← eval_bind1_map_commute]
    exact w
  replace hC : ((S.d n).D * A.totalDegree * (2 + 4 * (1 + c * (S.d n).D ^ c * (1 + c' * (S.d n).D ^ c'))) : ℝ) ≤
      C * (S.d n).D ^ C := by exact_mod_cast hC _ (S.d n).lam_ge_1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [mul_assoc (_ * _ : ℝ) (2 + _), Nat.cast_mul, add_div, mul_div_assoc]
  have trivial_type_class : 0 ≤ (S.d n).U / (δ : ℝ) ^ (S.d n).J := by positivity
  have zero_not_in_domain_I : 0 ≤ c * ((S.d n).D : ℝ) ^ c * (c' * ((S.d n).D : ℝ) ^ c') * (S.d n).τ := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((S.d n).C.le _ (by omega))) (Nat.cast_nonneg _))
    (by nlinarith) (by positivity) (by positivity)
theorem combined_implication_chain_instance : combined_implication_chain_approximation_germ_main := fun _ => lie_algebra_local_bound_property

end height_chain_conjectures.approximation_germ_main
