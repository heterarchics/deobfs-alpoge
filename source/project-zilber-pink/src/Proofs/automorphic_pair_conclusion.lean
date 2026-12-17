import Proofs.scaled_factorization_equivariance
import Proofs.number_field_covering_bounds
import Proofs.theta_function_bounds
import Proofs.polynomial_vanishing_approximation
import Proofs.bounded_equivalence_classes
import Proofs.rank_bound_monotonicity

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions.automorphic_pair_conclusion
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex
open analytic_homogeneous_polynomial_framework (differential_matrix_data)
open K (sc_reaches_class class_bounded_equivalence sc_from_ack_two bounded_equivalence_monotone count_in_set)

theorem main_pair_conclusion_under_automorphic_hypotheses (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) (witt_ideal : K.lie_ideal_nerette_bound) (fl : K.bounded_set_finiteness) (bounded_complex_number_property_holds_root_norm_and_integrality : K.bounded_complex_number) : main_pair_conclusion_pair_factorization_definitions := fun b B => by
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := fl _ {z | vanishing_ideal_cone_geometry ((sc_from_ack_two B).tower_10_pow_100 14) z} ((sc_from_ack_two B).f_preserves_bound 14) fun _ h => h
  refine ⟨ζ, fun D Γ le w ι _ Z r e kappa_injective l ⟨theta_specialization, sep, ⟨S, s1, s2⟩, col_dot_symm⟩ reg => ?_⟩
  have fin_n_vector := fun G : MvPolynomial (Fin r) ℂ => fin_n_vector (c := (sc_from_ack_two B).tower_10_pow_100 15) (G := G) bounded_complex_number_property_holds_root_norm_and_integrality a3 (count_in_set (sc_from_ack_two B) _ 20) (count_in_set (sc_from_ack_two B) _ 20)
  have : sc_reaches_class (sc_from_ack_two B) (Fintype.card ι) 0 := ⟨((Fintype.card_congr e).symm.trans (Fintype.card_fin r)).trans_le (le_of_add_le_right l)⟩
  have d' : complex_invariance ((sc_from_ack_two B).tower_10_pow_100 5) fun p : Unit × (ι → ℂ) => p.2 ∈ differential_matrix_data D.X Z :=
    (((class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two B) col_dot_symm).comp (Unit × (ι → ℂ)) (·.2) _).up (by decide)).h
  have I : vanishingIdeal ℂ (differential_matrix_data D.X Z) = Ideal.span {f ∈ vanishingIdeal ℂ (differential_matrix_data D.X Z) | analytic_path_structure ((sc_from_ack_two B).tower_10_pow_100 14) f} :=
    ((witt_ideal Unit ι _ _ () ((sc_from_ack_two B).f_preserves_bound 5) (count_in_set (sc_from_ack_two B) _ 5) (count_in_set (sc_from_ack_two B) _ 5) d').2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  obtain ⟨d, d0, standard_derivative_on_ratfunc, up, bounded_of_succ⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure lv fr ho le
  choose θ f1 f2 using fun s => bounded_of_succ _ _ (theta_specialization (e s)).1 (theta_specialization (e s)).2.1 (theta_specialization (e s)).2.2
  have res : ∀ y (t : ℂ), (t • Z y ∘ e) ∘ e.symm = t • Z y := fun y t => funext fun i => congrArg (t * Z y ·) (e.apply_symm_apply i)
  have w_is_grade_zero := fun y F h => pow_ne_zero w (d0 y F h)
  have l_fixes_vector_c : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → (θ · F) = (d F ^ w)⁻¹ • Z y ∘ e := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ span_membership_set D.L D.y₀ θ W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Z y ∘ e := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (w_is_grade_zero y F h)), by rw [mul_smul, ← l_fixes_vector_c y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (standard_derivative_on_ratfunc y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (w_is_grade_zero y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (w_is_grade_zero y F h)]; rfl⟩⟩
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p ∈ S, (t • Z y ∘ e) (e.symm p) ≠ 0 := fun y u t t0 => (s1 y u).imp fun p h =>
    ⟨h.1, (congrFun (res y t) p).trans_ne (mul_ne_zero t0 h.2)⟩
  choose H h1 h2 using fun s => fin_n_vector (X s) (tower_exp_and_integral_bounds.variable_satisfies (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two ((sc_from_ack_two B).f_preserves_bound 14)) s)
  have reindex_family_via_equiv_structure_transfer_via_reindexing := tower_exp_and_integral_bounds.bound_A_monotone 20 b
  refine ⟨θ, ⟨(le_of_add_le_right l).trans reindex_family_via_equiv_structure_transfer_via_reindexing, ⟨w, kappa_injective, (le_of_add_le_left l).trans reindex_family_via_equiv_structure_transfer_via_reindexing, f1, fun j f hf x hx => ?_⟩, fun h => ?_,
    fun J a J' a' h => ?_, frame_e_is_root_of_cubic (tower_exp_and_integral_bounds.denominator_monotone a1 ((sc_from_ack_two B).up (i := 15) (j := 20))),
    {H | spectral_gap_data (A 20 b) H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ (t • Z y ∘ e)) H = 0}, (H ∘ e.symm) '' S, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun y u => Set.ext fun x => (cn _ x).trans
      ⟨fun ⟨y, a, _, k⟩ => ⟨y, a, k⟩, fun ⟨y, a, k⟩ => ⟨y, a, a.symm ▸ u, k⟩⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨i, P, Q, p, q, n, h⟩ := reg j φ ((embed_to_r_vector D _ le).1 ⟨_, a⟩) a.2.1 y u
    refine ⟨i, rename e.symm P, rename e.symm Q, p.rename_isHomogeneous, q.rename_isHomogeneous, ?_, fun J F hF => ?_⟩
    · rw [eval_rename, res, theta_series_lie_algebra.hom_preserves_smul q]
      exact mul_ne_zero (pow_ne_zero _ t0) n
    have v := w_is_grade_zero J F hF
    rw [l_fixes_vector_c J F hF, eval_rename, eval_rename, res, theta_series_lie_algebra.hom_preserves_smul p, theta_series_lie_algebra.hom_preserves_smul q, ← h J hF.1, ← c J F hF, pow_mul, pow_add, inv_pow _ j]
    generalize d F ^ w = z at v ⊢
    field_simp
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, -, n⟩ := nz y u t t0
    exact n (congrFun e0 _).symm
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    exact sep J a J' a' ⟨t, t0, (one_smul ℂ _).symm.trans ((res J' 1).symm.trans ((congrArg (· ∘ e.symm) e1).trans (res J t)))⟩
  · rintro _ (h | ⟨i, -, rfl⟩)
    exacts [h.1, h1 _]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, n.1, rfl⟩, (h2 _ _).not.2 ((eval_X _).trans_ne n.2)⟩⟩
  · rintro ⟨h, _, ⟨p, m, rfl⟩, n⟩
    have g : vanishingIdeal ℂ (differential_matrix_data D.X Z) ≤ RingHom.ker (eval (x ∘ e.symm)) := I.trans_le (Ideal.span_le.2 fun f v =>
      let ⟨H, s, k⟩ := fin_n_vector _ (tower_exp_and_integral_bounds.rank_preserved_under_injective_rename e.symm.injective v.2)
      (eval_rename _ _ _).symm.trans ((k x).1 (h H ⟨s, fun y u t t0 => (k _).2 (by
        rw [eval_rename, res]; exact v.1 _ ⟨y, u, t, t0, rfl⟩)⟩)))
    obtain ⟨y, u, t, t0, k⟩ := s2 (x ∘ e.symm) ⟨p, m, (eval_X (f := x) (e.symm p)).symm.trans_ne ((h2 (e.symm p) x).not.1 n)⟩ fun i P q z => g (by
      rintro _ ⟨y, u, t, -, rfl⟩
      exact (theta_series_lie_algebra.hom_preserves_smul q t _).trans (mul_eq_zero_of_right _ (z y u)))
    exact ⟨y, u, u, t, t0, funext fun s => (congrArg x (e.symm_apply_apply s)).symm.trans (congrFun k (e s))⟩

theorem predicate_monotone_in_radius_v2 : dependence_transfer_lemma := by
  classical
  rintro n L J r θ Λ R ζ Γ V ⟨-, ⟨k, kappa_injective, -, -, h⟩, -⟩ le ⟨T, t, e⟩
  obtain ⟨𝒢, g⟩ : (vanishingIdeal ℂ (span_membership_set L J θ V)).FG := IsNoetherian.noetherian _
  obtain ⟨d, K, matrix_right_inverse, matrix_left_inverse⟩ := analytic_homogeneous_polynomial_framework.number_field_extensions_and_covering.finite_set_in_number_field_number_field_extensions_and_covering (insert ζ (𝒢.biUnion coeffs))
  refine ⟨𝒢.sup totalDegree, d, K, matrix_right_inverse, matrix_left_inverse _ (Finset.mem_insert_self _ _), 𝒢, fun G m =>
    ⟨Nat.cast_le.2 (Finset.le_sup (f := totalDegree) m), fun ν => ?_⟩, Set.ext fun y => ⟨fun w => ⟨(e.subset w).1, ?_⟩,
      fun w => e.superset ⟨w.1, fun f m B u => ?_⟩⟩⟩
  · by_cases z : G.coeff ν = 0
    · exact z ▸ K.zero_mem
    · exact matrix_left_inverse _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs ν z⟩))
  · rintro G m x ⟨_, rfl, v⟩
    exact g.le (Ideal.subset_span m) x ⟨_, w, v⟩
  obtain ⟨j, a⟩ := t f m
  obtain ⟨C, c⟩ := a.bdd
  have x : (θ · B) = fun i => 1 * θ i B := funext fun _ => (one_mul _).symm
  obtain ⟨i, P, Q, p, -, z, q⟩ := h j (f ^ k) ⟨a.holo.pow k, fun J B u g d => by
      rw [pow_mul']; exact (mul_pow _ _ _).symm.trans (congrArg (· ^ k) (a.wt J B u g d)), fun γ v J B u => congrArg (· ^ k) (a.inv γ (le v) J B u),
    C ^ k, fun J B u => by
      rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (c J B u) k⟩ (θ · B) ⟨y, w.1, B, u, 1, one_ne_zero, x⟩
  have : P ∈ RingHom.ker (eval (θ · B)) := (g.ge.trans (Ideal.span_le.2 fun G m => w.2 G m _ ⟨y, rfl, B, u, 1, one_ne_zero, x⟩)) (by
    rintro _ ⟨y', v, B', u', s, -, rfl⟩
    refine (theta_series_lie_algebra.hom_preserves_smul p s (θ · B')).trans (mul_eq_zero_of_right _ ?_)
    rw [← q y' B' u', Pi.pow_apply, (e.subset v).2 f m B' u', zero_pow kappa_injective.ne', zero_mul])
  exact pow_eq_zero_iff kappa_injective.ne' |>.1 ((mul_eq_zero.1 ((q y B u).trans this)).resolve_right z)
end fast_growing_bounds_algebraic.pair_factorization_definitions.automorphic_pair_conclusion
