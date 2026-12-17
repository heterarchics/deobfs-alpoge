import Proofs.germ_valuation_homogeneous_poly
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
open scoped Classical
theorem implication_to_extension_property_holds : implication_to_extension_property := fun frobenius_composition rational_point_extension weighted_support_sup δ S f hf u => by
  have two := S.two
  have st := hensel_derivative_val_one_factorization S hf
  have sc_iterate_predicate := sigma_tendsto_at_top S hf u
  choose e e1 e2 using fun j => ev_const ((st j).mono fun _ h => h.2.1)
  have : ∀ j, ∃ (small_height_approximation : ℕ → Finset poly_q) (finite_cover_structure : ℕ → poly_q → Finset poly_q), ∀ᶠ n in germ_filter, fiber_structure (map_subst_x (evaluated_function S n j)) (to_end S n j) (small_height_approximation n) (finite_cover_structure n) ∧
      ∀ (G : hermitian_complex_structure dual_algebraic_closure_Q 1) d, G.IsHomogeneous d → ∀ a, (singular_point_of_G G (map_subst_x (evaluated_function S n j) a).rep → singular_point_of_G (bind₁ (evaluated_function S n j).F G) a.rep) ∧
        (a ∉ small_height_approximation n → singular_point_of_G (bind₁ (evaluated_function S n j).F G) a.rep → singular_point_of_G G (map_subst_x (evaluated_function S n j) a).rep) := fun j =>
    ((st j).mono fun n h => span_single (evaluated_function S n j) h.1).choice.imp fun _ h => h.choice
  choose small_height_approximation finite_cover_structure ln using this
  have sum_is_type_fn : ∀ j (T : ℕ → Finset poly_q), (∀ᶠ n in germ_filter, (T n).card ≤ 2 * δ ^ 2) → S.N j {a | ∀ᶠ n in germ_filter, a.at n ∈ T n} :=
    fun j T h c => ⟨T, (h.and (sc_iterate_predicate j (c * (2 * δ ^ 2)))).mono fun _ a => (Nat.mul_le_mul_left _ a.1).trans a.2, fun _ a => a⟩
  have cr : ∀ j, ∀ᶠ n in germ_filter, (small_height_approximation j n).card ≤ 2 * δ ^ 2 := fun j => ((ln j).and (st j)).mono fun _ a =>
    a.1.1.cr.trans (Nat.mul_le_mul_left _ a.2.2.1)
  have mono : ∀ j s s', s ⊆ s' → S.N j s' → S.N j s := fun j s s' l h c => (h c).imp fun _ a => ⟨a.1, fun x y => a.2 x (l y)⟩
  have mapped_sub : ∀ j s, S.N j s → S.N (j + 1) (S.φ j '' s) := fun j s h c => by
    obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).image (map_subst_x (evaluated_function S n j)), (a.and (st j)).mono fun n ⟨x, _, y, z, _⟩ => (Nat.mul_le_mul_left _
      Finset.card_image_le).trans (Nat.le_of_mul_le_mul_left (c := δ ^ 2) ?_ (by positivity)), ?_⟩
    · nlinarith [Nat.mul_le_mul_right (S.m n (j + 1)) y, Nat.mul_le_mul_left δ x]
    · rintro _ ⟨x, y, rfl⟩
      exact ((b x y).and (phi_j_a_at_n_eq S j x)).mono fun n z => z.2 ▸ Finset.mem_image_of_mem _ z.1
  have hom : ∀ {A : hermitian_complex_structure S.algebraic_closure_type 2}, complex_structure_matrix A → ∀ n j, (bind₁ (S.ι n j) (S.lift_mv_poly n A)).IsHomogeneous (S.m n j * A.totalDegree) :=
    fun h n j => (S.specialization_preserves_homogeneity h.2 n).aeval _ (S.probability_x n j).hom.1
  have fourier_transform_sum_b_identity : ∀ j A, complex_structure_matrix A → ∀ᶠ n in germ_filter, ∀ a, (singular_point_of_G (bind₁ (S.ι n (j + 1)) (S.lift_mv_poly n A)) (map_subst_x (evaluated_function S n j) a).rep →
      singular_point_of_G (bind₁ (S.ι n j) (S.lift_mv_poly n (f.pull A))) a.rep) ∧ (a ∉ small_height_approximation j n → singular_point_of_G (bind₁ (S.ι n j) (S.lift_mv_poly n (f.pull A))) a.rep →
        singular_point_of_G (bind₁ (S.ι n (j + 1)) (S.lift_mv_poly n A)) (map_subst_x (evaluated_function S n j) a).rep) := fun j A h => by
    filter_upwards [ln j, eventually_homogeneous_bind_identity S hf j h.2] with n l ⟨c, c0, k⟩ a
    have := l.2 _ _ (hom h n (j + 1)) a
    rwa [k, vanishing_of_constant_times_polynomial c0] at this
  have int_mv_polynomial_eval : ∀ j A, complex_structure_matrix A → ∀ᶠ n in germ_filter, ∀ a, eval (scaled_y0 (S.ι n (j + 1)) (map_subst_x (evaluated_function S n j) a).rep) (S.lift_mv_poly n A) = 0 →
      eval (scaled_y0 (S.ι n j) a.rep) (S.lift_mv_poly n (f.pull A)) = 0 := fun j A h => by
    filter_upwards [eventually_homogeneous_bind_identity S hf j h.2] with n ⟨c, c0, k⟩ a z
    obtain ⟨c', c1, y⟩ := inverse_map_scalar_relation (evaluated_function S n j) a
    have z := (eval_bind_one_eq_ev_compose _ _ _).trans z
    rw [y, eval_smul_homogeneous_height_chain_conjectures (hom h n (j + 1)), ← height_chain_conjectures.homogeneous_injective_system.eval_bind_composition_homogeneous_system_evaluation, k, map_mul, eval_C] at z
    exact (eval_bind_one_eq_ev_compose _ _ _).symm.trans (by simpa [c0, c1] using z)
  have G_composition : ∀ v {A : hermitian_complex_structure S.algebraic_closure_type 2}, complex_structure_matrix A → complex_structure_matrix (f.pull^[v] A) := fun v _ h =>
    Function.Iterate.rec complex_structure_matrix h (fun _ h => (f.pull_preserves_irreducibility_and_degree h).1) v
  have specialized_dimension : ∀ j, Tendsto (fun n => S.m n j) germ_filter atTop := fun j => tendsto_atTop.2 (sc_iterate_predicate j)
  refine ⟨e, fun j a z => ?_, fun j a => coeff_scalar_action_smul.2 ?_, ⟨fun j => ⟨((e2 j).and (st j)).exists.elim fun _ a => a.1 ▸ a.2.1,
    (e1 j).trans_eq (by rw [hf.1])⟩, fun i => ?_⟩, mono, fun j s s' h h' c => ?_, fun j s => ⟨fun h c => ?_, fun h => mono _ _ _
      (fun b x => ?_) (mapped_sub j _ h)⟩, mapped_sub, fun j => mono _ _ _ (fun a x => by_contra fun y => x ?_)
      (sum_is_type_fn _ (fun n => (small_height_approximation j n).image (map_subst_x (evaluated_function S n j))) ((cr j).mono fun _ => Finset.card_image_le.trans)),
    fun j a a' x y z => germ_eq_iff_ae_rep_eq.2 ?_, fun j A a x => (primrec_list_int_get S).2 (x.mono fun _ => And.left), fun j A B a _ _ => ?_,
    fun j => ⟨_, sum_is_type_fn j (small_height_approximation j) (cr j), fun A h a x => eventually_congr ?_⟩, fun j A B a b r => ?_, fun j H h q => ?_⟩
  · obtain ⟨n, x, y⟩ := ((valuation_aeval_bounded_by_height_pow S j a).and (germ_zero_eventually_zero (K := dual_algebraic_closure_Q))).exists
    rw [z] at x
    exact (a.at n).rep_nonzero ((S.probability_x n j).nz _ fun i => (congrFun x i).symm.trans y)
  · filter_upwards [valuation_aeval_bounded_by_height_pow S (j + 1) (S.φ j a), phi_j_a_at_n_eq S j a, valuation_aeval_bounded_by_height_pow S j a, st j,
      eventually_all.2 fun i => S.approx_commutes_with_aeval (S.p j a) (f.F i)] with n x y z ⟨_, _, _, c, _, k⟩ w
    obtain ⟨c', -, v⟩ := inverse_map_scalar_relation (evaluated_function S n j) (a.at n)
    refine ⟨c' ^ S.m n (j + 1) * c, funext fun i => ?_⟩
    rw [x, y, v, Pi.smul_apply, show to_int_finsupp n (f.primrec_fst_of_tuple (S.p j a)) i = _ from w i, z]
    refine (eval_smul_homogeneous_height_chain_conjectures ((S.probability_x n (j + 1)).hom.1 i) _ _).trans ?_
    rw [← height_chain_conjectures.homogeneous_injective_system.eval_bind_composition_homogeneous_system_evaluation, k, map_mul, eval_C, eval_bind_one_eq_ev_compose, ← mul_assoc]; rfl
  · have : ∀ᶠ n in germ_filter, δ ^ i * S.m n 0 = (∏ l ∈ Finset.range i, e l) * S.m n i := by
      induction i with
      | zero => exact .of_forall fun _ => rfl
      | succ i ih =>
        filter_upwards [ih, st i, e2 i] with n a b c
        rw [Finset.prod_range_succ, Nat.cast_succ, mul_assoc, ← c, b.2.2.1, mul_left_comm, ← a]; ring
    obtain ⟨n, a, -, -, b⟩ := (this.and (S.shift_join i)).exists
    rw [hf.1]
    exact Nat.le_of_mul_le_mul_right (a.trans_le ((Nat.mul_le_mul_left _ (show S.m n i ≤ δ * S.m n 0 from b)).trans_eq
      (by ring))) (S.probability_x n 0).to_nat_primrec
  · obtain ⟨T, a, b⟩ := h (2 * c)
    obtain ⟨T', a', b'⟩ := h' (2 * c)
    exact ⟨fun n => T n ∪ T' n, (a.and a').mono fun n x => (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans
      (by nlinarith [x.1, x.2]), fun x y => y.elim (fun y => (b x y).mono fun _ => Finset.mem_union_left _)
        fun y => (b' x y).mono fun _ => Finset.mem_union_right _⟩
  · obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).biUnion (finite_cover_structure j n), ?_, fun x y => ?_⟩
    · filter_upwards [a, st j, ln j] with n x ⟨_, _, z, _⟩ l
      refine (Nat.mul_le_mul_left _ (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => l.1.le b)).trans
        (Nat.le_of_mul_le_mul_left (c := δ) ?_ (by omega))
      nlinarith [Nat.mul_le_mul_left (to_end S n j) x]
    · filter_upwards [b _ y, phi_j_a_at_n_eq S j x, ln j] with n p q l
      exact Finset.mem_biUnion.2 ⟨_, p, (l.1.mem _ _).2 q.symm⟩
  · obtain ⟨g, hg⟩ := ((ln j).mono fun n l => (l.1.ne (b.at n)).imp fun _ => (l.1.mem _ _).1).choice
    have : S.φ j (g : Germ germ_filter poly_q) = b := (phi_j_a_eq_iff_eventually S).2 ((hg.and (germ_rep_agrees_ae g)).mono fun n y => (congrArg _ y.2).trans y.1)
    exact ⟨_, Set.mem_preimage.2 (this ▸ x), this⟩
  · rw [← germ_set_ncard_eq (T := fun n => finite_cover_structure j n (a.at n)) (((germ_filter_complement y).and ((ln j).and (e2 j))).mono fun n w =>
      (w.2.1.1.eq _ w.1).trans w.2.2)]
    exact congrArg _ (Set.ext fun b => (phi_j_a_eq_iff_eventually S).trans (eventually_congr ((ln j).mono fun n l => (l.1.mem _ _).symm)))
  · filter_upwards [(phi_j_a_eq_iff_eventually S).1 x, phi_j_a_at_n_eq S j a', coeff_scalar_action_smul.1 y, valuation_aeval_bounded_by_height_pow S j a, valuation_aeval_bounded_by_height_pow S j a', germ_filter_complement (mt S.aeval_vanishing_from_eval.2 z), wronskian_equals_partial_derivative_determinant S f,
      st j, hf.2] with n x1 C0prime_lower_bound ⟨c', y⟩ p p' z wronskian_2x2 ⟨e0, _, _, c, c0, k⟩ F
    obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 (x1.trans C0prime_lower_bound).symm
    rw [p, p'] at y
    rw [p, wronskian_2x2] at z
    simp only [F] at z k
    obtain ⟨w, hw⟩ := (rational_point_extension dual_algebraic_closure_Q _ _ _ (S.probability_x n j)).2.2.2.2 (toD ((S.d n).f.additive_spec_hom_left_component.map (S.d n).σ) (by omega)) (toD (evaluated_function S n j) e0) _ _ c
      (S.probability_x n (j + 1)).hom.1 c0 k _ _ b c' hb.symm y z
    exact (a.at n).mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨w, hw.symm⟩).symm.trans (a'.at n).mk_rep)
  · refine (eventually_congr ((S.block_matrix_mul_lattice_reduction_congruence A B).mono fun n x => by rw [x, map_mul, from_blocks_mul])).trans ?_
    rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or, eventually_and, ← primrec_list_int_get, ← primrec_list_int_get]; rfl
  · filter_upwards [fourier_transform_sum_b_identity j A h, phi_j_a_at_n_eq S j a, germ_filter_complement x] with n p q w
    rw [q]; exact ⟨(p _).2 w, (p _).1⟩
  · obtain ⟨s, hs⟩ := exists_finite_set_containing_iterates S f A B
    obtain ⟨c₀, weighted_support_sup⟩ := weighted_support_sup s
    have germ_rep : ∀ v, IsRelPrime (f.pull^[v] A) (f.pull^[v] B) := fun v => by
      induction v with
      | zero => exact r
      | succ v ih => simp only [Function.iterate_succ_apply']; exact (frobenius_composition.1 _ _ f).2 _ _ ih
    refine mono _ _ _ (fun x y => (((S.aeval_vanishing_from_eval.1 y.1).and (S.aeval_vanishing_from_eval.1 y.2)).and (valuation_aeval_bounded_by_height_pow S j x)).mono fun n w =>
      w.2 ▸ w.1) (N_j_criterion S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => eval (scaled_y0 (S.ι n j) x.rep)
        (S.lift_mv_poly n (f.pull^[v] A)) = 0 ∧ eval (scaled_y0 (S.ι n j) x.rep) (S.lift_mv_poly n (f.pull^[v] B)) = 0) c₀ (fun v j =>
        ((weighted_support_sup _ _ _ (fun n => S.probability_x n j) (specialized_dimension j) _ (alg_hom_congruence (G_composition v a)) (hs v).1).1 _ (alg_hom_congruence (G_composition v b)) (hs v).2
          (rel_map_commutes (germ_rep v))).mono fun n w => w.imp fun T y => ⟨y.1, fun x z => y.2 x z.1 z.2⟩) (fun v j => ?_) j)
    simp only [Function.iterate_succ_apply']
    exact ((int_mv_polynomial_eval j _ (G_composition v a)).and (int_mv_polynomial_eval j _ (G_composition v b))).mono fun n w x => And.imp (w.1 x) (w.2 x)
  · obtain ⟨s, hs⟩ := exists_finite_set_containing_iterates S f H H
    obtain ⟨c₀, weighted_support_sup⟩ := weighted_support_sup s
    have power_sum_product_bound : ∀ v (A : hermitian_complex_structure S.algebraic_closure_type 2), (f.pow v).pull A = f.pull^[v] A := fun v => by
      induction v with
      | zero => exact f.pow_zero_pull
      | succ v ih => exact fun A => (E291425.homogeneous_injective_system.compose_pull _ _ A).trans (ih _)
    refine N_j_criterion S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => singular_point_of_G (bind₁ (S.ι n j)
      (S.lift_mv_poly n (f.pull^[v] H))) x.rep) c₀ (fun v j => (weighted_support_sup _ _ _ (fun n => S.probability_x n j) (specialized_dimension j) _ (alg_hom_congruence (G_composition v h)) (hs v).1).2
        (squarefree_preserved_under_algebra_map (power_sum_product_bound v H ▸ q v))) (fun v j => ?_) j
    simp only [Function.iterate_succ_apply']
    exact (fourier_transform_sum_b_identity j _ (G_composition v h)).mono fun n w x => (w x).1

end height_chain_conjectures.approximation_germ_main.U
