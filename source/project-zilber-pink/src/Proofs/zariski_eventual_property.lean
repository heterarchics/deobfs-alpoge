import Proofs.lipschitz_bound_lie_element
import Proofs.norm_ratio_exp_decay_bounds
import Proofs.analytic_inverse_branch
import Proofs.homogeneous_poly_inequalities
import Proofs.adjugate_matrix_idempotent

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main.polynomial_analyticity
open Matrix MvPolynomial almost_complex_lattice_automorphic analytic_diophantine_approximation Filter
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up)

section
variable {κ : Type} {r r' : ℕ}
theorem eventually_bounded_coefficients (P : MvPolynomial κ ℤ) : ∀ᶠ b : ℕ in atTop, spectral_gap_data b P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, (eventually_all_finset P.support).2 fun m _ => nz |P.coeff m|] with b l h
  refine ⟨l, fun m => by_cases (h m) fun k => ?_⟩
  rw [notMem_support_iff.1 k, abs_zero]
  exact b.cast_nonneg
theorem eventually_satisfies_property_for_complex_polynomials {s : ℕ} {ζ : V s} {Q : MvPolynomial κ ℂ} (h : ∀ m ∈ Q.support, Q.coeff m ∈ Set.range ζ) : ∀ᶠ b in atTop, is_algebraic_relation ζ b Q := by
  obtain ⟨P, e⟩ : Q ∈ (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).range := by
    rw [Q.as_sum]
    refine sum_mem fun m k => ?_
    obtain ⟨i, e⟩ := h m k
    rw [monomial_eq, ← e, Finsupp.prod]
    exact mul_mem ((AlgHom.mem_range _).2 ⟨X (.inl i), aeval_X _ _⟩)
      (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ((AlgHom.mem_range _).2 ⟨X (Sum.inr j), aeval_X _ _⟩) _)
  exact (eventually_bounded_coefficients P).mono fun b u => ⟨P, u, e.symm⟩
theorem card_zmod_prime {𝒬 : Set (MvPolynomial κ ℂ)} (f : 𝒬.Finite) : ∃ Z : Set ℂ, Z.Finite ∧
    ∀ s (ζ : V s), Z ⊆ Set.range ζ → ∀ᶠ b in atTop, ∀ Q ∈ 𝒬, is_algebraic_relation ζ b Q :=
  ⟨⋃ Q ∈ 𝒬, (fun m => Q.coeff m) '' Q.support, f.biUnion fun Q _ => Q.support.finite_toSet.image _, fun _ _ h =>
    (eventually_all_finite f).2 fun _ k => eventually_satisfies_property_for_complex_polynomials fun m u => h (Set.mem_biUnion k ⟨m, u, rfl⟩)⟩
def involutive_structure (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, (∀ x ∈ S, eval x Q = 0) → eval p' Q = 0) → (∀ i, p i ≠ 0 → p' i ≠ 0) → p' ∈ S
theorem lattice_vector_bound {S : Set (V r)} (h : involutive_structure S) : ∃ Z : Set ℂ, Z.Finite ∧ ∀ s (ζ : V s), Z ⊆ Set.range ζ → ∀ᶠ b in atTop, evaluation_dense_subset ζ b S := by
  obtain ⟨G, e⟩ := IsNoetherian.noetherian (⨅ x ∈ S, RingHom.ker (eval x) : Ideal (MvPolynomial (Fin r) ℂ))
  obtain ⟨Z, f, k⟩ := card_zmod_prime (G.finite_toSet.union (Set.finite_range (X : Fin r → MvPolynomial (Fin r) ℂ)))
  have m : ∀ Q, Q ∈ Submodule.span (MvPolynomial (Fin r) ℂ) (G : Set (MvPolynomial (Fin r) ℂ)) ↔ ∀ x ∈ S, eval x Q = 0 := fun Q => by
    rw [e]
    simp only [Submodule.mem_iInf, RingHom.mem_ker]
  refine ⟨Z, f, fun s ζ u => (k s ζ u).mono fun b v p w p' q => h p w p' (fun Q z => ?_) fun i n z => n ?_⟩
  · exact (Submodule.span_le (p := RingHom.ker (eval p'))).2
      (fun g t => (q g (v g (.inl t))).1 ((m g).1 (Submodule.subset_span t) p w)) ((m Q).2 z)
  · simpa [z] using q _ (v _ (.inr ⟨i, rfl⟩))
theorem has_transition [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  obtain ⟨ι, _, c, a, e⟩ := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.product_sum_eval h
  rw [e, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring
theorem scaled_lambda (v : V r) (v' : V r') (Q : MvPolynomial (Fin r') ℂ) : eval (Fin.append v v') (rename (Fin.natAdd r) Q) = eval v' Q := by
  rw [eval_rename]
  exact congrArg (eval · Q) (funext (Fin.append_right v v'))
theorem predicate_monotone_in_radius_v2 {A : Type} {Y : Set A} {θ : A → V r} {θ' : A → V r'} {𝒯 hl_bound} {k j : ℕ} (m : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) (m' : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting Y θ' hl_bound)
    {P : Fin r → Fin r → MvPolynomial (Fin r') ℂ} (h : ∀ a c, (P a c).IsHomogeneous k)
    (h' : ∀ a c, ∀ y ∈ Y, θ y a ^ j * θ y c = eval (θ' y) (P a c)) : involutive_structure {p | ∃ u u', pair_in_scaled_fiber_product Y θ θ' (u, u') ∧ p = Fin.append u u'} := by
  rintro _ ⟨u, u', ⟨y, hy, s, s', s0, h_coefficient_update, e⟩, rfl⟩ p' z n
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨v, v', rfl⟩ : ∃ v v', p' = Fin.append v v' := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  have coordinate_cell : ∀ i, θ y i ≠ 0 → v i ≠ 0 := fun i h => by simpa using n (Fin.castAdd _ i) (by simpa [s0] using h)
  have fiber_norm_scaling : ∀ i, θ' y i ≠ 0 → v' i ≠ 0 := fun i h => by simpa using n (Fin.natAdd _ i) (by simpa [h_coefficient_update] using h)
  have ev : ∀ x ∈ Y, ∀ (w : V r) (t : ℂ) a c, eval (Fin.append w (t • θ' x)) (rename (Fin.natAdd r) (P a c)) =
      t ^ k * (θ x a ^ j * θ x c) := fun x hx w t a c => by rw [scaled_lambda, has_transition (h a c), h' a c x hx]
  obtain ⟨y', hy', t, t0, rfl⟩ := m'.image v' (Function.ne_iff.2 ((Function.ne_iff.1 (m'.ne y hy)).imp fiber_norm_scaling))
    ((m'.Z_F_family y hy).imp fun T h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun i k => fiber_norm_scaling i (Finset.prod_ne_zero_iff.1 h.2 i k)⟩)
    fun l Q q w => (scaled_lambda v _ _).symm.trans (z _ (by
      rintro _ ⟨_, _, ⟨x, hx, a, a', -, -, e⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [scaled_lambda, has_transition q, w x hx, mul_zero]))
  obtain ⟨a, ha : θ y' a ≠ 0⟩ := Function.ne_iff.1 (m.ne y' hy')
  have q : ∀ c, v c = v a / θ y' a * θ y' c := fun c => by
    have := z (X (Fin.castAdd r' c) * rename (Fin.natAdd r) (P a a) - X (Fin.castAdd r' a) * rename (Fin.natAdd r) (P a c)) (by
      rintro _ ⟨_, _, ⟨x, hx, b, b', -, -, e⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [map_sub, map_mul, eval_X, Fin.append_left, ev x hx, Pi.smul_apply, smul_eq_mul]
      ring)
    simp only [map_sub, map_mul, eval_X, Fin.append_left, ev y' hy'] at this
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k t0) (pow_ne_zero j ha)) (by linear_combination this)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (m.ne y hy)
  exact ⟨v, _, ⟨y', hy', v a / θ y' a, t, fun n0 => coordinate_cell i hi ((q i).trans (by rw [n0, zero_mul])), t0, Prod.ext (funext q) rfl⟩, rfl⟩
end

theorem main_inequality_bound_quadratic_form_packing_bounds {ε η B J g T φ E : ℝ} {k j : ℕ} (ring_int_embedding : 0 < j) (ε0 : 0 < ε) (eta_pos : 0 < η) (eisenstein_lambert_series : 0 ≤ J) (g_at_base : 0 ≤ g) (h1 : ε * J ^ j ≤ φ)
    (h2 : φ ^ k ≤ B * T ^ j) (h3 : η ≤ g * J ^ 2) (A_succ2_E1 : 1 ≤ E) (E2 : B ^ 2 / ((ε ^ k) ^ 2 * η ^ (k * j)) ≤ E) :
    1 ≤ E * (T ^ 2 * g ^ k) := by
  have n0 : 0 ≤ T ^ 2 * g ^ k := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with l | l
  · exact one_le_mul_of_one_le_of_one_le A_succ2_E1 l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right E2 n0)
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  calc _ ≤ (ε ^ k) ^ 2 * (g * J ^ 2) ^ (k * j) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ eta_pos.le h3 _) (sq_nonneg _)
    _ = ((ε * J ^ j) ^ k) ^ 2 * g ^ (k * j) := by ring
    _ ≤ (B * T ^ j) ^ 2 * g ^ (k * j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2) (by positivity)
    _ = B ^ 2 * (T ^ 2 * g ^ k) ^ j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one n0 l ring_int_embedding.ne') (sq_nonneg _)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k r : ℕ} {θ : vec_2 D.n ℝ → V r}
theorem relation_congruence_eq {a a' f} (h : D.symplectic_change_of_basis M a f) (e : a = a') : D.symplectic_change_of_basis M a' f := e ▸ h
theorem constant_function_on_domain (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k) (i) : D.symplectic_change_of_basis M k (θ · i) :=
  relation_congruence_eq ((w.2 1 _).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩) (mul_one k)
theorem bounded_coset_covering (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (M0 : 0 < M) : ∀ᶠ b in atTop, ∀ γ ∈ D.tag_of 3, ∃ t, pure_shimura_bounds_composite_structure b t ∧ t⁻¹ * γ ∈ D.tag_of M := by
  have := ((fintype_index D).1 M M0).2
  filter_upwards [eventually_all.2 fun q : D.tag_of 1 ⧸ (D.tag_of M).subgroupOf (D.tag_of 1) => eventually_all.2 fun i => eventually_all.2 fun j =>
    (nz |q.out.1.1 i j|).and (nz |q.out.1⁻¹.1 i j|)] with b h γ m
  exact ⟨_, h _, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq'
    (QuotientGroup.mk ⟨γ, ((fintype_index D).1 3 three_pos).1 m⟩ : D.tag_of 1 ⧸ (D.tag_of M).subgroupOf (D.tag_of 1))))⟩
variable (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property)
include cn h_algebra_closure_prop
theorem wronskian_growth_bound (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k) (a : D.cone_data_approximation_admissibility) (h : ∃ j f, 0 < j ∧ D.symplectic_change_of_basis M j f ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices.main_arithmetic_geometry_results a j f) :
    ∀ᶠ E : ℝ in atTop, ∀ y ∈ a.set, 1 ≤ E * (‖θ y‖ ^ 2 * inner_product_of_Z_up D y ^ k) := by
  obtain ⟨j, f, ring_int_embedding, theta_specialization, ε, ε0, lo⟩ := h
  obtain ⟨P, p, e⟩ := (w.2 j _).1 (relation_congruence_eq (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.power_of_bounded_function_q_submodule_and_formal_series h_algebra_closure_prop theta_specialization k) (mul_comm j k))
  obtain ⟨B, -, hB⟩ := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.property_C_monotone p
  obtain ⟨R, hR⟩ := a.annihilator_is_zero.1.isBounded.exists_norm_le
  obtain ⟨η, eta_pos, -, hη⟩ := Z.covering_condition_weight_decomposition_proximity.uniform_lower_bound_on_bounded_set cn D R
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B ^ 2 / ((ε ^ k) ^ 2 * η ^ (k * j)))] with E A_succ2_E1 E2
  rintro y ⟨t, t0, x, hx, tr⟩
  have im : ∀ j, 0 ≤ (Complex.I * t j).im := fun j => by simpa using t0 j
  exact main_inequality_bound_quadratic_form_packing_bounds ring_int_embedding ε0 eta_pos (norm_nonneg _) (norm_nonneg _) (lo x hx _ y im tr) (((norm_pow _ _).symm.trans (congrArg _ (e y tr.1))).trans_le (hB _))
    ((hη x (a.annihilator_is_zero.2 hx) (hR x hx)).trans (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.low L.eventual_algebraicity_holds a cn im (a.annihilator_is_zero.2 hx) tr)) A_succ2_E1 E2
theorem lw_from_8 (bp : matrix_entrywise_analytic_complex_structure_analytic_matrices.existence_of_spanning_family_with_growth_bound) (gamma_existence_2 : almost_complex_lattice_automorphic.self_referential_property) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 θ k) : ∃ E : ℝ, ∀ y ∈ D.X, 1 ≤ E * ‖θ y‖ := by
  obtain ⟨c, PP, c0, red⟩ := gamma_existence_2 D
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  choose 𝒞 fin block_to_move_alt lo using fun P => bp D 3 P c ⊤ D.y₀ three_pos c0 ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
  obtain ⟨E, A_succ2_E1, hE⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_all_finset PP).2 fun P _ =>
    (eventually_all_finite (fin P)).2 fun a m => wronskian_growth_bound cn h_algebra_closure_prop w a (lo P a m).2.2)).exists
  refine ⟨E, fun y m => ?_⟩
  obtain ⟨γ, p, P, q, u⟩ := red y m
  obtain ⟨a, v, v'⟩ := block_to_move_alt P _ ⟨u.1, L.mem_real_span_top⟩ u
  have e : ‖θ (multiplicative_action_instance γ y)‖ ^ 2 * inner_product_of_Z_up D (multiplicative_action_instance γ y) ^ k = ‖θ y‖ ^ 2 * inner_product_of_Z_up D y ^ k := by
    rw [show θ (multiplicative_action_instance γ y) = D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ k • θ y from funext fun i => (constant_function_on_domain w i).2 γ p y m, ← (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (Z.covering_condition_weight_decomposition_proximity.gamma_in_level3_implies_L_property p) m).2.2,
      norm_smul, norm_pow]
    ring
  refine le_of_sq_le_sq ((one_pow 2).trans_le ((hE P q a v _ v').trans ?_)) (by positivity)
  rw [e, mul_pow]
  exact mul_le_mul (le_self_pow₀ A_succ2_E1 two_ne_zero) (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1))
    (mul_nonneg (sq_nonneg _) (pow_nonneg (g y m).1.le k)) (sq_nonneg _)

theorem nonvanishing_components (bp : matrix_entrywise_analytic_complex_structure_analytic_matrices.existence_of_spanning_family_with_growth_bound) (gamma_existence_2 : almost_complex_lattice_automorphic.self_referential_property) (wr : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (weight_div_mul_left : H.trivial_function_construction) (ge : eventually_good_tower_exists) : divisibility_existence_statement := fun D C M M0 d => by
  obtain ⟨K, g⟩ := ge D
  have card_le_two_pow_T := (C.base 3 three_pos dvd_rfl).1
  have bM := (C.base M M0 d).1
  have lv : D.tag_of M ≤ D.tag_of 3 := Subgroup.closure_mono fun _ u => ⟨u.1, fun i l => (Int.natCast_dvd_natCast.2 d).trans (u.2 i l)⟩
  obtain ⟨k, w⟩ := card_le_two_pow_T.full
  obtain ⟨k', kappa_injective, w'⟩ := bM.full
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero kappa_injective.ne'
  choose Q hq eq using fun J : Fin (K.N + 1) → Fin (C.r 3) => (w.2 (k * (K.N + 1) + 1) _).1 (relation_congruence_eq (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.power_of_bounded_function_q_submodule_and_formal_series h_algebra_closure_prop
    (wr D K.tochart_data_structure 3 k (fun i x => C.θ 3 x (J i)) fun i => constant_function_on_domain w (J i)) k) (by ring))
  choose P hp term_soudpy using fun a c => (w' k fun y => C.θ 3 y a ^ j * C.θ 3 y c).1 (relation_congruence_eq (M := M) (a := k * (j + 1)) (And.imp_right
    (fun h γ m => h γ (lv m))
      ((w.2 (j + 1) _).2 ⟨X a ^ j * X c, (isHomogeneous_X_pow a j).mul (isHomogeneous_X _ _), fun _ _ => by simp⟩)) (mul_comm _ _))
  obtain ⟨Z, f, z⟩ := card_zmod_prime (Set.finite_range Q)
  obtain ⟨Z', f', z'⟩ := lattice_vector_bound (predicate_monotone_in_radius_v2 card_le_two_pow_T.model bM.model hp term_soudpy)
  obtain ⟨s, ζ, -, e⟩ := (f.union f').fin_param
  obtain ⟨B, n, -, up⟩ := almost_complex_lattice_automorphic.Z.covering_condition_weight_decomposition_proximity.block_matrix_theta_preservation card_le_two_pow_T.jet_implies
  obtain ⟨E, lo⟩ := lw_from_8 cn h_algebra_closure_prop bp gamma_existence_2 w
  obtain ⟨c, hc⟩ := weight_div_mul_left D C
  refine ⟨K, s, ζ, Eventually.exists (f := atTop) ?_⟩
  filter_upwards [g, eventually_ge_atTop M, eventually_ge_atTop (C.r 3), eventually_ge_atTop (C.r M), eventually_ge_atTop k,
    z s ζ (Set.subset_union_left.trans e.ge), z' s ζ (Set.subset_union_right.trans e.ge), ev (n := D.n) B n, ev (n := D.n) E 0, fiber_norm_scaling c,
    bounded_coset_covering (D := D) fintype_index M0] with b g l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound z z' u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero co
  exact ⟨⟨g.1.submatrix_2.1, g.1.submatrix_2.2, ⟨M0, d, l1⟩, choice_q_H_pi_bound, m_divisible_by_three, g.2⟩, ⟨k, choice_cp_log_q_bound, w, 1, Q, by rw [norm_one, mul_one]; exact Nat.one_le_cast.2 (M0.trans_le l1),
    fun J => ⟨hq J, z _ ⟨J, rfl⟩, fun y m => (eq J y m).trans (one_mul _).symm⟩⟩, ⟨fun y m => ⟨(up y m).trans (u1 y), (lo y m).trans
      (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by rw [pow_zero, mul_one]) (double_submodule_via_product y)) (norm_nonneg _))⟩, fun y m Y covering_property_fast_growing_bounds_algebraic h =>
        (hc y m Y covering_property_fast_growing_bounds_algebraic h).imp fun γ v => ⟨v.1, v.2.trans (mul_le_mul_of_nonneg_right triple_product_of_t_minus_one_is_zero (by positivity))⟩⟩, co, z'⟩

end fast_growing_bounds_algebraic.approximation_data_main.polynomial_analyticity
