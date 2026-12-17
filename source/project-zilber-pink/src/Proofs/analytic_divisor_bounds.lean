import Proofs.lie_algebra_weight_support
import Proofs.eigenvalue_ideal_matrix
import Proofs.projector_transform_id

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.M
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.L Matrix Topology Filter MvPolynomial
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)

variable {D : data_bundle_almost_complex_lattice_automorphic} {differential_matrix_data : D.galois_descent_data_approximation_admissibility} {s : approx_condition_A} {M k κ : ℕ} {f f' : vec_2 D.n ℝ → ℂ} {w : ℂ → vec_2 D.n ℝ} {ε : ℝ}
theorem bounded_fn_mul (a : D.symplectic_change_of_basis M k f) (b : D.symplectic_change_of_basis M κ f') : D.symplectic_change_of_basis M (k + κ) fun x => f x * f' x :=
  ⟨(symplectic_family_condition D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem power_of_bounded_function_q_submodule_and_formal_series (a : D.symplectic_change_of_basis M k f) (n : ℕ) : D.symplectic_change_of_basis M (k * n) fun x => f x ^ n :=
  ⟨(symplectic_family_condition D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem coordinate_projection_preserves_bound {ι : Type} {θ : vec_2 D.n ℝ → ι → ℂ} (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k) (i : ι) : D.symplectic_change_of_basis M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
theorem set_antitone_in_M (h : k ∣ M) : D.tag_of M ≤ D.tag_of k :=
  Subgroup.closure_mono fun _ c => ⟨c.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (c.2 i j)⟩
theorem analytic_at_ev {ι : Type} [Fintype ι] {F : ℂ → ι → ℂ} {U} (h : ∀ j, AnalyticOnNhd ℂ (F · j) U) (A : Matrix ι ι ℂ)
    (Q : MvPolynomial ι ℂ) : AnalyticOnNhd ℂ (fun z => eval (A *ᵥ F z) Q) U := by
  simpa only [aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (f := fun z => A *ᵥ F z) (fun i =>
    Finset.analyticOnNhd_fun_sum (f := fun j z => A i j * F z j) Finset.univ fun j _ => analyticOnNhd_const.mul (h j)) Q
theorem homogeneous_eval_ring_hom {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (σ : ℂ →+* ℂ) (c : ℂ) (z : ι → ℂ) :
    eval (c • fun i => σ (z i)) (map σ P) = c ^ k * σ (eval z P) := by
  rw [eval_map, eval₂_eq', eval_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [← h.degree_eq_sum_deg_support m |>.symm, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]
theorem analytic_composition_ball (b : ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z) (h : f ∈ D.tempered_analytic_functions) :
    AnalyticOnNhd ℂ (fun z => f (w z)) (Metric.ball 0 ε) := by
  obtain ⟨φ, d, e⟩ := h.1
  exact ((d.comp (fun z m => (b z m).2.differentiableAt.differentiableWithinAt) fun z m => ⟨_, (b z m).1, rfl⟩).congr
    fun z m => e _ (b z m).1).analyticOnNhd Metric.isOpen_ball
theorem local_analytic_chart_existence_adic_lift_augmentation_ideal (from_conditions_q_submodule_and_formal_series : exponential_map_uniqueness_condition) {E : period_domain_seminorm_axiom_bundle s D} {y Z} (h : analytic_path_structure s E 0 y) (l : structure_factorization_bound s E Z w) : w 0 = y ∧ ∃ ε > 0,
    ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z :=
  ⟨(from_conditions_q_submodule_and_formal_series D s E y h).1 _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :), Metric.eventually_nhds_iff_ball.1
    ((l.2.mono fun _ => And.left).and (((from_conditions_q_submodule_and_formal_series D s E y h).2.2.2.2 Z l.1).2 w l).1.eventually_analyticAt)⟩
theorem map_composition_matrix {m : ℕ} {R : Type} [CommRing R] {t : Fin m → R} {B} {ψ : R →+* PowerSeries ℂ} {Z} (h : sub_equiv_inductive s t B ψ Z)
    (σ : ℂ →+* ℂ) : sub_equiv_inductive s t B ((PowerSeries.map σ).comp ψ) (σ ∘ Z) := by
  obtain ⟨Y, y, a, e⟩ := h
  have d : ∀ F, PowerSeries.derivative (PowerSeries.map σ F) = PowerSeries.map σ (PowerSeries.derivative F) := fun F =>
    PowerSeries.ext fun n => by simp [PowerSeries.coeff_derivative]
  refine ⟨Y.map (PowerSeries.map σ), (congrArg σ.mapMatrix y).trans (map_one _), ?_, (Matrix.ext fun i j => d _).trans
    ((congrArg (PowerSeries.map σ).mapMatrix e).trans ((Matrix.map_mul (f := PowerSeries.map σ)).trans ?_))⟩
  · have := quotient_ker_map_first a (PowerSeries.map σ)
    rw [Matrix.map_mul, (h_mu_property (s := s) PowerSeries.C).ex_base_change] at this
    simpa [Function.comp_def] using this
  · rw [← map_ad_map]; congr 2; funext c
    simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (d _).symm
theorem factorization_exponent_stability_result {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)} {σ : ℂ →+* ℂ} {r r' : ι → matrix_entrywise_analytic_complex_structure_analytic_matrices} {a a' : matrix_entrywise_analytic_complex_structure_analytic_matrices}
    (e : ∀ j, T (r' j) = PowerSeries.map σ (T (r j))) (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun j => ev z (r j)) (ev z a) = 0)
    (h' : ∀ᶠ z in 𝓝 0, ∃ v c, (∀ j, ev z (r' j) = σ (v j)) ∧ ev z a' = σ c ∧ P.eval₂ (eval v) c = 0) (o : ev 0 a' = σ (ev 0 a))
    (n : P.derivative.eval₂ (eval fun j => ev 0 (r j)) (ev 0 a) ≠ 0) : PowerSeries.map σ (T a) = T a' := by
  have c : ∀ z, (ev z).comp (eval₂Hom cons_bit r) = eval fun j => ev z (r j) := fun z => ringHom_ext (fun c => by simp; rfl) (by simp)
  have t : ∀ Q : Polynomial _, (Q.map (T.comp (eval₂Hom (cons_bit.comp σ) r'))).eval (PowerSeries.map σ (T a)) =
      PowerSeries.map σ (T (Q.eval₂ (eval₂Hom cons_bit r) a)) := fun Q => by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1; exact ringHom_ext (by simp [T_const_eq_power_series_const]) (by simp [e])
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (T.comp (eval₂Hom (cons_bit.comp σ) r'))) ?_ ?_
    (fun u => (PowerSeries.isUnit_constantCoeff _ u).ne_zero ((map_sub _ _ _).trans (sub_eq_zero.2
      ((congrArg σ (constant_coeff_is_evaluation a)).trans (o.symm.trans (constant_coeff_is_evaluation a').symm))))) ?_
  · rw [t, (T_injective_iff_agree_near_zero (b := 0)).2 (h.mono fun z k => by rwa [Polynomial.hom_eval₂, c]), map_zero, map_zero]
  · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, (T_injective_iff_agree_near_zero (b := 0)).2 (h'.mono fun z ⟨v, c, matrix_right_inverse, matrix_left_inverse, k⟩ => ?_), map_zero]
    rw [Polynomial.hom_eval₂, matrix_left_inverse, show (ev z).comp _ = σ.comp (eval v) from ringHom_ext (fun c => by simp; rfl) (by simp [matrix_right_inverse]),
      ← Polynomial.hom_eval₂, k, map_zero, map_zero]
  · rw [Polynomial.derivative_map, t]
    refine PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ((congrArg σ (constant_coeff_is_evaluation _)).trans_ne ((map_ne_zero σ).2 ?_)))
    rwa [Polynomial.hom_eval₂, c]

theorem galois_equivariance_from_composite_hypotheses (from_conditions_q_submodule_and_formal_series : exponential_map_uniqueness_condition) (function_splitting_via_height_and_symmetrization : function_splitting_with_polynomial_annihilator) (weight_ker_subgroup : approximate_eigenvector_condition) (m0 : transfer_structure_congruence.galois_analytic_division_framework) : galois_equivariance_condition := by
  intro D differential_matrix_data s K N g x y E σ u M S Z w w' ite_choice M0 block_matrix_type h sum_x_coords sz mk cl l l' hS
  obtain ⟨ψ, a1, a2, a3, t⟩ := exponential_map_implies_power_series_existence from_conditions_q_submodule_and_formal_series D differential_matrix_data s K N g x y E _ w h l
  obtain ⟨ψ', bound_iterated, k_leq_R_bound, card_le_two_pow_T, t'⟩ := exponential_map_implies_power_series_existence from_conditions_q_submodule_and_formal_series D differential_matrix_data s K N g x y E _ w' h l'
  obtain rfl := power_series_uniqueness_instance D differential_matrix_data s K N g _ ψ' _ (fun r => (congrArg σ (a1 r)).trans ((sum_x_coords r).trans (bound_iterated r).symm))
    (fun c => by simp [a2, k_leq_R_bound, sum_x_coords]) (map_composition_matrix a3 σ) card_le_two_pow_T
  obtain ⟨w_is_grade_zero, ε, e0, b⟩ := local_analytic_chart_existence_adic_lift_augmentation_ideal from_conditions_q_submodule_and_formal_series (implies_frame_at_zero h) l
  obtain ⟨period_matrix_prop, ε', h_nsmul_succ, b'⟩ := local_analytic_chart_existence_adic_lift_augmentation_ideal from_conditions_q_submodule_and_formal_series (implies_frame_at_zero h) l'
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) e0
  have h_z'_nonzero := Metric.mem_ball_self (x := (0 : ℂ)) h_nsmul_succ
  have B := (differential_matrix_data.base M M0 block_matrix_type).1
  obtain ⟨k, wt⟩ : ∃ k, good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (differential_matrix_data.θ 3) k := (differential_matrix_data.base 3 three_pos dvd_rfl).1.full
  obtain ⟨_ | e, ⟨kappa_injective, full⟩⟩ := B.full
  · exact absurd kappa_injective (lt_irrefl 0)
  have θ : D.symplectic_change_of_basis M k fun x => differential_matrix_data.θ 3 x g.i := ⟨(coordinate_projection_preserves_bound wt _).1, fun γ c => (coordinate_projection_preserves_bound wt _).2 γ (set_antitone_in_M block_matrix_type c)⟩
  obtain ⟨A, -, li⟩ := differential_matrix_data.lin M σ y y u M0 block_matrix_type mk
  have iterated_power_tower_bounded_height_finiteness : ∀ x x', differential_matrix_data.transfer_relation_at_N σ u M x x' → x ∈ D.X ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ n, ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous n →
      eval (A *ᵥ differential_matrix_data.θ M x') (map σ Q) = c ^ n * σ (eval (differential_matrix_data.θ M x) Q)) ∧ (differential_matrix_data.θ 3 x' g.i ≠ 0 → differential_matrix_data.θ 3 x g.i ≠ 0) ∧
      ∀ j, matrix_quadratic_form_bounds.F.proportional_entries_from (differential_matrix_data.θ 3) g.i x' j = σ (matrix_quadratic_form_bounds.F.proportional_entries_from (differential_matrix_data.θ 3) g.i x j) := fun x x' ⟨v, m, c⟩ => by
    obtain ⟨q, -, d, n, e⟩ := (differential_matrix_data.ex 3 σ three_pos dvd_rfl sz).2 x x' v m (differential_matrix_data.wf _ _ _ _ m).2.2.1
    exact ⟨q, ((li x q).2 x' v m c).imp fun c ⟨k, k'⟩ => ⟨k, fun n Q o => by rw [k']; exact homogeneous_eval_ring_hom o σ c _⟩, fun a z => a (by simp [e, z]),
      fun j => by simp [matrix_quadratic_form_bounds.F.proportional_entries_from, e, mul_div_mul_left _ _ n]⟩
  have analytic := analytic_at_ev (F := fun z => differential_matrix_data.θ M (w' z)) (fun j => analytic_composition_ball b' (B.jet_implies j)) A
  obtain ⟨u', -, mk', iff⟩ := (m0 D (transfer_structure_congruence.transfer_from_class differential_matrix_data) σ y y u mk).1
  choose! β hβ using fun x' m => (((differential_matrix_data.lin M _ _ _ _ M0 block_matrix_type mk').choose_spec.2 x' m).1).imp fun x k =>
    ((iff M M0 x x').2 k : differential_matrix_data.transfer_relation_at_N σ u M x x')
  have n := (theta_nonzero_and_deriv h).1
  have v : ∀ᶠ z in 𝓝 0, w z ∈ D.X ∧ differential_matrix_data.θ 3 (w z) g.i ≠ 0 := (l.2.mono fun _ => And.left).and
    ((analytic_composition_ball b θ.1 0 z0).continuousAt.eventually_ne (w_is_grade_zero ▸ n :))
  have v' : ∀ᶠ z in 𝓝 0, differential_matrix_data.transfer_relation_at_N σ u M (β (w' z)) (w' z) ∧ differential_matrix_data.θ 3 (β (w' z)) g.i ≠ 0 := (l'.2.and
    ((analytic_composition_ball b' θ.1 0 h_z'_nonzero).continuousAt.eventually_ne (period_matrix_prop ▸ n :))).mono fun z k => ⟨hβ _ k.1.1, (iterated_power_tower_bounded_height_finiteness _ _ (hβ _ k.1.1)).2.2.1 k.2⟩
  have tail_2 : differential_matrix_data.transfer_relation_at_N σ u M y (w' 0) := ⟨u, period_matrix_prop.symm ▸ mk, fun i j => by simp⟩
  obtain ⟨T', t1, rfl⟩ := (weight_ker_subgroup D M _ _ _ M0 block_matrix_type B S).2 cl
  refine mem_of_superset (Metric.ball_mem_nhds 0 h_nsmul_succ) fun z m => ⟨_, ⟨(iterated_power_tower_bounded_height_finiteness _ _ (hβ _ (b' z m).1)).1, fun f o => ?_⟩, hβ _ (b' z m).1⟩
  obtain ⟨j, P, p, -, rfl⟩ := t1 o
  obtain ⟨n', G, g1, g2⟩ := function_splitting_via_height_and_symmetrization D differential_matrix_data k M ((e + 1) * j) _ g.i ite_choice wt M0 block_matrix_type
    (mul_comm k _ ▸ power_of_bounded_function_q_submodule_and_formal_series ((full j _).2 ⟨P, p, fun _ _ => rfl⟩) k) y (implies_frame_at_zero h).1 n
  generalize (e + 1) * j + n' = m' at g2
  have to_mvpolynomial : ∀ G, D.symplectic_change_of_basis M (k * m') G → ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous (k * m') ∧ ∀ y ∈ D.X,
      G y * differential_matrix_data.θ 3 y g.i ^ (m' * e) = eval (differential_matrix_data.θ M y) Q := fun G a => (full _ _).1 (by
    convert bounded_fn_mul a (power_of_bounded_function_q_submodule_and_formal_series θ (m' * e)) using 1; ring)
  obtain ⟨Q₀, q_bracket_bound, pm_identity⟩ := to_mvpolynomial _ (power_of_bounded_function_q_submodule_and_formal_series θ m')
  have key : ∀ i, ∃ a a' : matrix_entrywise_analytic_complex_structure_analytic_matrices, (∀ z, ev z a = G i (w z) / differential_matrix_data.θ 3 (w z) g.i ^ m') ∧
      (∀ᶠ z in 𝓝 0, ev z a' = σ (G i (β (w' z)) / differential_matrix_data.θ 3 (β (w' z)) g.i ^ m')) ∧ PowerSeries.map σ (T a) = T a' := fun i => by
    obtain ⟨Q, ev_negation_identity, four_arg_typed_product⟩ := to_mvpolynomial _ (g2 i).1
    obtain ⟨R, r1, r2⟩ := (g2 i).2
    have val : ∀ x x', differential_matrix_data.transfer_relation_at_N σ u M x x' → differential_matrix_data.θ 3 x g.i ≠ 0 → eval (A *ᵥ differential_matrix_data.θ M x') (map σ Q₀) ≠ 0 ∧
        eval (A *ᵥ differential_matrix_data.θ M x') (map σ Q) / eval (A *ᵥ differential_matrix_data.θ M x') (map σ Q₀) = σ (G i x / differential_matrix_data.θ 3 x g.i ^ m') := fun x x' a n => by
      obtain ⟨q, ⟨c, c0, d⟩, -⟩ := iterated_power_tower_bounded_height_finiteness x x' a
      rw [d _ _ q_bracket_bound, d _ _ ev_negation_identity, ← pm_identity x q, ← four_arg_typed_product x q, mul_div_mul_left _ _ (pow_ne_zero _ c0), ← map_div₀,
        mul_div_mul_right _ _ (pow_ne_zero _ n)]
      exact ⟨by simp [c0, n], rfl⟩
    have ha := (analytic_composition_ball b (g2 i).1.1 0 z0).fun_div ((analytic_composition_ball b θ.1 0 z0).fun_pow m') (pow_ne_zero _ (w_is_grade_zero ▸ n :))
    have ha' := (analytic (MvPolynomial.map (σ : ℂ →+* ℂ) Q) 0 h_z'_nonzero).fun_div
      (analytic (MvPolynomial.map (σ : ℂ →+* ℂ) Q₀) 0 h_z'_nonzero) (val _ _ tail_2 n).1
    refine ⟨⟨_, ha⟩, ⟨_, ha'⟩, fun _ => rfl, ?_, factorization_exponent_stability_result (P := R) (r := fun j => ⟨_, (t j).1⟩) (r' := fun j => ⟨_, (t' j).1⟩)
      (fun j => (T_germ_eq_power_series (t' j)).trans (congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) (T_germ_eq_power_series (t j)).symm)) ?_ ?_ ?_ ?_⟩
    exacts [v'.mono fun z k => (val _ _ k.1 k.2).2, v.mono fun z k => r1 _ k.1 k.2, v'.mono fun z k =>
      ⟨_, _, (iterated_power_tower_bounded_height_finiteness _ _ k.1).2.2.2, (val _ _ k.1 k.2).2, r1 _ (iterated_power_tower_bounded_height_finiteness _ _ k.1).1 k.2⟩, by subst w_is_grade_zero; exact (val _ _ tail_2 n).2, by subst w_is_grade_zero; exact r2]
  choose a a' matrix_right_inverse matrix_left_inverse unit_shift_lemma using key
  have := T_injective_iff_agree_near_zero.1 ((unit_shift_lemma true).symm.trans ((congrArg _ (T_injective_iff_agree_near_zero.2 (hS.mono fun z c => by
    rw [matrix_right_inverse, matrix_right_inverse, sub_eq_zero.1 ((g1 _ c.1).symm.trans (by rw [c.2 _ o, zero_pow wt.1.ne', zero_mul]))]))).trans (unit_shift_lemma false)))
  obtain ⟨c, c0, d⟩ := (iterated_power_tower_bounded_height_finiteness _ _ (hβ _ (b' z m).1)).2.1
  refine (map_eq_zero σ).1 ((mul_eq_zero.1 ((d _ _ p).symm.trans
    ((analytic (MvPolynomial.map (σ : ℂ →+* ℂ) P)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected h_z'_nonzero ?_ m))).resolve_left (pow_ne_zero _ c0))
  filter_upwards [this, matrix_left_inverse true, matrix_left_inverse false, v'] with z e1 e2 g_inverse_lipschitz ⟨eventually_property_c_at_top, bounded_height_and_index_main_implication⟩
  obtain ⟨q, ⟨c, -, d⟩, -⟩ := iterated_power_tower_bounded_height_finiteness _ _ eventually_property_c_at_top
  rw [e2, g_inverse_lipschitz, σ.injective.eq_iff, div_left_inj' (pow_ne_zero _ bounded_height_and_index_main_implication), ← sub_eq_zero, ← g1 _ q] at e1
  rw [d _ _ p, pow_eq_zero_iff wt.1.ne' |>.1 ((mul_eq_zero.1 e1).resolve_right (pow_ne_zero _ bounded_height_and_index_main_implication)), map_zero, mul_zero]; rfl

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.M
