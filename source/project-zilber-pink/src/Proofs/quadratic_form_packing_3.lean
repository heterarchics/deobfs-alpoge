import Proofs.schwarz_lemma_monotonicity
import Proofs.graded_analytic_functions
import Proofs.smoothness_elimination_density
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open frobenius_lift_framework (is_clearable_by_scaling)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero structure_ambient_group_axioms bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar Le paired_relation_structure embedding_data_automorphic_transfer_framework definable_by_bounded_degree_polynomials refined_local_solution_data derivation_as_end)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition)
open W.algebraic_closure_elimination (algebraic_closure_main_theorem)
open lie_adjugation_intertwining (compatible_embedding_structure valuation_log_growth)
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

variable (S : zeta_measure_structure) (R : ∀ D : data_bundle_almost_complex_lattice_automorphic, ℕ → (vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ) → MvPolynomial (Fin (derivation_as_end D + 1)) ℂ → Prop)
theorem main_inductive_bound_quadratic_form_packing_bounds (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (epsilon_M : prop_step_bound_20_to_9) (cr : exists_good_decomposition_basis_existence_decomposition D₀) (al : polynomial_data_structure (S.C D₀)) (h : ∀ n, ∃ (c : ℕ) (r : data_bundle_almost_complex_lattice_automorphic → ℕ → ℕ)
    (z : ∀ D M, vec_2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → 3 ≤ X →
    (∃ w, embedding_data_automorphic_transfer_framework D 3 w (z D 3) ((X + 2) ^ c) ∧ definable_by_bounded_degree_polynomials D 3 w ((S.C D).θ 3) (z D 3) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
      ∃ s 𝔇, refined_local_solution_data D (z D 3) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
    ∀ D' ι' M', irreducibility_and_nonzero D' → theta_functoriality D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
      ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((X + Real.log N + 2) ^ c) d ∧ ∀ α, theta_functoriality D' D α N X → (∀ i k, (α i k).den ∣ N) →
        ∃ j, D'.smooth_decay_condition j ∧ paired_relation_structure D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D 3 (integrality_conditions_main α y)) (z D' M')) (n : ℕ) :
    ∃ c : ℕ, ∀ D ι (X : ℕ), irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X →
      ∃ (r w : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ), embedding_data_automorphic_transfer_framework D 3 w z ((X + 2) ^ c) ∧ definable_by_bounded_degree_polynomials D 3 w ((S.C D).θ 3) z ∧
        (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, refined_local_solution_data D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
        ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, theta_functoriality D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
          rho_structure ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c) := by
  obtain ⟨c, r, z, h⟩ := h (n + D₀.n)
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨c₀, -⟩ := matrix_entry_bound_conjTranspose D₀
  have index_three := unit_matrix (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) index_three (by omega)).1
  obtain ⟨ρ, d₀, k, B₀, product_triple_homomorphism, d0, kappa_injective, t0, -⟩ := epsilon_M D₀ _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  generalize (transpose_relation D₀.L ℤ).det.natAbs = a at index_three e0
  have nat_poly_bound_growth_bound_predicates : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (pow_le_pow_bound (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have sum_of_coefficients : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := nat_poly_bound_growth_bound_predicates X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, fun D ι X s l quarter_min => ?_⟩
  obtain ⟨⟨w, e1, integer_matrix_one, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (monotone_pair_relation_in_Y quarter_min (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (monotone_pair_relation_in_Y index_three (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, transfer_monotone e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (sum_of_coefficients X)), integer_matrix_one, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (sum_of_coefficients X)), fun N α h_d_alpha dα triangular_action_conditions => ?_⟩
  · have p_adic_prime_nonzero : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ a => ⟨monotone_in_bound_schwarz_lemma_monotonicity_4 a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (nat_poly_bound_growth_bound_predicates X _ p_adic_prime_nonzero)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N triangular_action_conditions
  obtain ⟨j, hj, t1, t2⟩ := h3 α (monotone_pair_relation_in_Y h_d_alpha le_rfl (by omega)) dα
  have p_adic_prime_nonzero := Real.log_natCast_nonneg N
  refine ⟨⟨h_d_alpha.2.2.1, h_d_alpha.2.2.2.1⟩, mul_pos p1 kappa_injective, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c₀).2 (((((((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d0.ne'))
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ product_triple_homomorphism) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => monotonicity_in_bound (product_of_vanishing_sequences (t1 i) t0 kappa_injective z0.1) (le_trans ?_ (nat_poly_bound_growth_bound_predicates X _ p_adic_prime_nonzero)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (implies_nonvanishing_schwarz_lemma_monotonicity e0 q)
    have := (le_pointwise_from_family (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem conclusion_from_hypotheses_quadratic_form_packing_bounds (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (epsilon_M : prop_step_bound_20_to_9) (h : smoothness_elimination_density.parametric_transfer_property S) : analytic_functions_and_graded_rings.construction_condition S := fun D₀ cr al n =>
  (main_inductive_bound_quadratic_form_packing_bounds S (fun D w s 𝔇 => ∃ β h, analytic_functions_and_graded_rings.special_element_condition_special_element_closure_congruence D 3 w s 𝔇 β h) matrix_entry_bound_conjTranspose epsilon_M cr al (fun n => (h D₀ cr n).imp fun _ => .imp fun _ => .imp
    fun _ h D ι X a b c d => (h D ι X 3 a b c three_pos dvd_rfl d).imp_left (.imp fun _ e => ⟨e.1, e.2.1, fun Ξ q =>
      let ⟨s, 𝔇, β, g, u, v⟩ := e.2.2 Ξ q; ⟨s, 𝔇, u, β, g, v⟩⟩)) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => let ⟨s, 𝔇, u, β, g, v⟩ := g_inverse_lipschitz Ξ q; ⟨s, 𝔇, β, g, u, v⟩, eventually_property_c_at_top⟩

theorem property_holds_quadratic_form_packing_bounds_3 (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : main_conclusion S := fun _ epsilon_M pl h => by
  have holds_quadratic_form_packing_bounds : construction_condition S := fun D₀ cr al n => (main_inductive_bound_quadratic_form_packing_bounds S (fun _ _ _ _ => True) matrix_entry_bound_conjTranspose epsilon_M cr al (fun n => (h D₀ cr n).imp fun _ => .imp
    fun _ => .imp fun _ h D ι X a b c d => let ⟨⟨w, e1, e2⟩, g_inverse_lipschitz, eventually_property_c_at_top⟩ := h D ι X 3 a b c three_pos dvd_rfl d
      ⟨⟨w, e1, e2, fun Ξ q => (g_inverse_lipschitz Ξ q).imp fun _ => .imp fun _ u => ⟨u, trivial⟩⟩, eventually_property_c_at_top⟩) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => (g_inverse_lipschitz Ξ q).imp fun _ => .imp fun _ u => u.1, eventually_property_c_at_top⟩
  refine ⟨holds_quadratic_form_packing_bounds, fun D cr => ?_⟩
  by_cases al : polynomial_data_structure (S.C D)
  swap
  · exact ⟨0, fun y q η _ _ _ p => (al ⟨y, q, η, p⟩).elim⟩
  obtain ⟨c, h⟩ := holds_quadratic_form_packing_bounds D cr al D.n
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨r, w, z, e0, z0, -, w₁, w₂, -, h⟩ := h D 1 _ s0 le_rfl unit_matrix
  obtain ⟨ρ, d, k, B₀, product_triple_homomorphism, d0, kappa_injective, -, t0⟩ := epsilon_M D _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  refine ⟨b + k + k * w₂ + ((transpose_relation D.L ℤ).det.natAbs + 3 + 1) * (c + 1), fun y q η α N eta_pos p hm bounded_of_succ => ?_⟩
  have dα := rat_matrix_smul_denominator_divides bounded_of_succ.1 (membership_char_q_scaled.1 bounded_of_succ).2.2.1
  have m := hm.2 y q
  obtain ⟨-, s, s0, hs⟩ := (pl _ _ _ _ _ _ _ _ _ _ (h N α (denominator_divisibility_gives (homomorphism_yields_map hm bounded_of_succ.2.1) bounded_of_succ.1 dα) dα bounded_of_succ.1)).1 y q η eta_pos (implies_nonvanishing_schwarz_lemma_monotonicity e0 m) p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq ((s / ρ) ^ k * d) z0.1
  have p_adic_prime_nonzero := Real.log_natCast_nonneg N
  refine ⟨(card_le_two_pow_T _).model.ne _ m, t, ne_zero_pow z0.1.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ (div_ne_zero s0 product_triple_homomorphism))
    (Nat.cast_ne_zero.2 d0.ne'))), fun i => root_bound z0.1 (by positivity) ?_⟩
  rw [mul_pow, e, mul_assoc]
  refine W.matrix_determinant_and_nullspace.mono (le_implies_bound_relation (le_pointwise_from_family (t0 i) m) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ product_triple_homomorphism]; exact hs i) (le_trans ?_ (pow_le_pow_bound (by linarith) _ _ _))
  generalize (transpose_relation D.L ℤ).det.natAbs + 3 = a
  have a0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have u1 : 1 ≤ η + Real.log N + 2 + a := by linarith
  have double_submodule_via_product := (pow_le_pow_left₀ (by positivity) (show a + Real.log N + 2 ≤ η + Real.log N + 2 + a by linarith) c).trans
    (pow_le_pow_right₀ u1 c.le_succ)
  have triple_product_of_t_minus_one_is_zero := le_self_pow₀ u1 c.succ_ne_zero
  generalize (η + Real.log N + 2 + a) ^ (c + 1) = T at double_submodule_via_product triple_product_of_t_minus_one_is_zero ⊢
  push_cast
  linarith [mul_le_mul_of_nonneg_left double_submodule_via_product k.cast_nonneg, le_mul_of_one_le_right b.cast_nonneg (u1.trans triple_product_of_t_minus_one_is_zero),
    mul_le_mul_of_nonneg_left (show η ≤ T by linarith) (by positivity : (0 : ℝ) ≤ k * w₂)]

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
