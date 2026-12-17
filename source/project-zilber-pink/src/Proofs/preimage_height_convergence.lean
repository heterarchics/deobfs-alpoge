import Proofs.sequence_convergence
import Proofs.algebraic_closure_countability_2
import Proofs.vanishing_set_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.spectral_gap_data
open Matrix MvPolynomial Filter Topology almost_complex_lattice_automorphic.H
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open theta_series_lie_algebra (limit_point_condition)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation normalized_log_discriminant_height_bounds_and_theta_series_approximation)
open Module (finrank)
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {𝒰 : Ultrafilter ℕ} {y : ℕ → vec_2 D.n ℝ} {c₁ : Fin (C.r 3)}

theorem exists_preimage_with_prescribed_value_height_bounds_and_convergence_limits (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (hy : ∀ m, y m ∈ D.X) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {ξ : Fin (C.r 3) → ℂ}
    (h : limit_point_condition algebraic_closure_Q_in_C 𝒰 (fun m => proportional_entries_from (C.θ 3) c₁ (y m)) ξ) : ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ proportional_entries_from (C.θ 3) c₁ p = ξ := by
  have B := (C.base 3 three_pos dvd_rfl).1.model
  have one : ξ c₁ = 1 := (limit_coordinate_one h c₁).2 (n.mono fun m a => div_self a)
  have ch : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ T, T ∈ C.𝒯 3 ∧ ∏ i ∈ T, C.θ 3 (y m) i ≠ 0 := .of_forall fun m => B.Z_F_family _ (hy m)
  obtain ⟨T, hT⟩ := Ultrafilter.eventually_exists_iff.1 ch
  have t : ∏ i ∈ T, ξ i ≠ 0 := (bounded_finprod h T id).2 ((hT.and n).mono fun m a => Finset.prod_ne_zero_iff.2 fun i hi =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 a.1.2 i hi) a.2)
  have relation_monotone_zero_level := dq _ _ D.X (C.θ 3) algebraic_closure_Q_in_C algebraic_closure_is_countable fun σ u p v => by
    obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (u _ (OpSubgroupStructure.zeta_M_in_set_for_divisible_M C three_pos dvd_rfl))
    obtain ⟨p', w, a, b⟩ := e1 p v
    exact ⟨p', e2 _ _ _ a b⟩
  obtain ⟨p, a, s, -, e⟩ := B.image ξ (fun z => one_ne_zero (one.symm.trans (congrFun z c₁))) ⟨T, hT.exists.elim fun _ a => a.1, t⟩
    fun k P hP v => by
      refine (Submodule.span_le (p := (RingHom.ker (eval ξ)).restrictScalars ℂ)).2 ?_ (relation_monotone_zero_level k P hP v)
      rintro Q ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩
      refine (h Q pm_identity).2 (.of_forall fun m => ?_)
      show eval (proportional_entries_from (C.θ 3) c₁ (y m)) Q = 0
      rw [OpSubgroupStructure.inverse_smul, OpSubgroupStructure.homogeneous_eval_scalar_mul q_bracket_bound, ev_negation_identity _ (hy m), mul_zero]
  have e1 : s * C.θ 3 p c₁ = 1 := (congrFun e c₁).symm.trans one
  exact ⟨p, a, right_ne_zero_of_mul_eq_one e1, by rw [OpSubgroupStructure.inverse_smul, e, eq_inv_of_mul_eq_one_left e1]⟩

theorem entropy_sqrt_bound {M a : ℕ} {𝒜 : Fin (a + 1) → sq_matrix D.n ℚ} (mem_A_zero_iff : 𝒜 0 = 1) (c₀ : Fin (C.r M)) (x : vec_2 D.n ℝ) (i : Fin (C.r 3)) :
    inv_sq C M 𝒜 c₀ x (.inr (0, c₁, i)) = proportional_entries_from (C.θ 3) c₁ x i := by
  show proportional_entries_from (C.θ 3) c₁ (map_to_real_x (𝒜 0) *ᵥ x) i = _
  rw [mem_A_zero_iff, L.coe_matrix_one, one_mulVec]

theorem lift (lim : theta_series_lie_algebra.parametric_extension_lemma) (tag_of : subring_containment_property) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {p : vec_2 D.n ℝ} (hp : p ∈ D.X)
    (p1 : C.θ 3 p c₁ ≠ 0) (h : limit_point_condition algebraic_closure_Q_in_C 𝒰 (fun m => proportional_entries_from (C.θ 3) c₁ (y m)) (proportional_entries_from (C.θ 3) c₁ p)) {M a : ℕ} {𝒜 : Fin (a + 1) → sq_matrix D.n ℚ}
    (mem_A_zero_iff : 𝒜 0 = 1) (lv : filtration_pair M 𝒜) {c₀ : Fin (C.r M)} (p0 : C.θ M p c₀ ≠ 0) : ∃ x : ℕ → vec_2 D.n ℝ,
      limit_point_condition algebraic_closure_Q_in_C 𝒰 (fun m => inv_sq C M 𝒜 c₀ (x m)) (inv_sq C M 𝒜 c₀ p) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), x m ∈ D.X ∧
        proportional_entries_from (C.θ 3) c₁ (x m) = proportional_entries_from (C.θ 3) c₁ (y m) ∧ matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ 3 (y m)) (C.θ 3 (x m)) := by
  obtain ⟨l1, choice_q_H_pi_bound⟩ := tag_of D C M _ 𝒜 c₀ lv p hp p0
  obtain ⟨z, hz⟩ := ((lim _ algebraic_closure_Q_in_C 𝒰 _ algebraic_closure_is_countable).2 _ h).2 _ (inv_sq C M 𝒜 c₀ p) fun j =>
    is_algebraic_mono (fun t ht => (le_sup_right : _ ≤ algebraic_closure_Q_in_C ⊔ _) (Subfield.subset_closure ht)) (choice_q_H_pi_bound c₁ j p1)
  have h2 : limit_point_condition algebraic_closure_Q_in_C 𝒰 z (inv_sq C M 𝒜 c₀ p) := convergence_compose_index_map hz .inr
  obtain ⟨q, q_bracket_bound, -⟩ := lv.2.1
  obtain ⟨T, T1, iterated_tower_bounds⟩ := (C.base M lv.1 ((dvd_mul_right 3 _).trans q_bracket_bound)).1.model.Z_F_family p hp
  have e1 := (bounded_finprod h2 T .inl).1 (Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 iterated_tower_bounds i hi) p0)
  have e2 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, z m (.inr (0, c₁, i)) = proportional_entries_from (C.θ 3) c₁ (y m) i := eventually_all.2 fun i =>
    (algebraMap_id hz (.inr (.inr (0, c₁, i))) (.inl i)).1 (entropy_sqrt_bound C mem_A_zero_iff c₀ p i)
  have g_inverse_lipschitz : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ inv_sq C M 𝒜 c₀ x = z m := by
    filter_upwards [((lim _ algebraic_closure_Q_in_C 𝒰 _ algebraic_closure_is_countable).2 _ h2).1, e1] with m bound_iterated k_leq_R_bound
    exact l1 _ (zariski_closure_membership_iff.2 fun Q e => (eval_map_eq_ev _ Q).symm.trans (bound_iterated _ (theta_series_lie_algebra.galois_finite_fiber_bound.over_subfield_iff_liftable.2 ⟨Q, rfl⟩) ((eval_map_eq_ev _ Q).trans e))) ⟨T, T1, k_leq_R_bound⟩
  obtain ⟨x, hx⟩ := g_inverse_lipschitz.choice
  refine ⟨x, convergence_eventually_eq h2 (hx.mono fun m b => b.2.2.symm), ?_⟩
  filter_upwards [hx, e2, n] with m bound_iterated k_leq_R_bound card_le_two_pow_T
  have r : ∀ i, C.θ 3 (x m) i / C.θ 3 (x m) c₁ = C.θ 3 (y m) i / C.θ 3 (y m) c₁ := fun i =>
    (entropy_sqrt_bound C mem_A_zero_iff c₀ (x m) i).symm.trans ((congrFun bound_iterated.2.2 _).trans (k_leq_R_bound i))
  have n' : C.θ 3 (x m) c₁ ≠ 0 := fun z => div_ne_zero card_le_two_pow_T card_le_two_pow_T ((r c₁).symm.trans (by rw [z, zero_div]))
  exact ⟨bound_iterated.1, funext r, C.θ 3 (x m) c₁ / C.θ 3 (y m) c₁, div_ne_zero n' card_le_two_pow_T, funext fun i =>
    ((div_eq_iff n').1 (r i)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩

end almost_complex_lattice_automorphic.Z.spectral_gap_data
