import Proofs.lie_ad_eigenvalue_p_adic
import Proofs.bounded_field_degree_2
import Proofs.factorial_unit_property
import Proofs.hensel_teichmuller_lift_steps
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix Polynomial algebraic_group_decomposition
open diophantine_valuation_approximation (parameter_conditions)
section
variable {n : ℕ} {Lt : structure_alt_jac n} {F : Type} [Field F] [CharZero F]
variable {l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : sq_matrix n F}
end
def tower_approximation_condition : Prop := local_condition_lift (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e _ => ∀ x b j : sq_matrix e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.full_theorem_hypotheses_bundle ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ separable_element x → ∃ h : ℕ → sq_matrix e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.full_theorem_hypotheses_bundle ⊤ e.μ b (h i) ∧ e.equivalence_mod_G (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.equivalence_mod_G (h i) (g * h i')
theorem tower_approximation_condition_holds_p_adic_valuation_galois_2 (leaf_2 : loc_global_hypotheses) : tower_approximation_condition := fun s => by
  obtain ⟨c, c0, parameterized_level_map⟩ := s.hH.1.factorial_unit_implies_H_properties
  refine ⟨c, c0, fun p e twisted_eval_hom hc x b j x1 c0_prime_bound k_leq_R_bound delta_eq_difference card_le_two_pow_T h_main_implication weighted_assignment_eval delta_x_expansion_sum subgroup_finiteness_property_base => ?_⟩
  subst twisted_eval_hom
  have σ := e.hH.1
  have dvd_map := (leaf_2.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := dvd_map.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : sq_matrix e.s.N e.K, y.map e.σ = y → ∃ y₀ : sq_matrix e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : sq_matrix e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.nonunit_iff_valuation_lt_one (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := parameterized_level_map c le_rfl _ (isUnit_of_coprime_p e.W.toSubring c.factorial_ne_zero ((e.valuation_power_set_bound _).2 u))
  obtain ⟨x, rfl⟩ := up x c0_prime_bound
  obtain ⟨k₀, kappa_injective, ν, z, z0, p1, p2, two_pow_le_ack_three⟩ := existence_of_conjugating_element_and_fixed_vector (O := e.W.comap F.subtype) (parameterized_level_map c le_rfl _ (isUnit_of_coprime_p
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.valuation_power_set_bound _).2 u))).2 (lie_condition_preserved_under_map _ ((existence_bound_constant σ _).G_is_in_domain x1)) (mt (separable_element.map _) subgroup_finiteness_property_base)
  have matrix_right_inverse : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := map_preserves_group_membership two_ne_zero.isUnit _ (fun _ h => h) kappa_injective
  have matrix_left_inverse : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have q_bracket_bound : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      strict_weight_vanishing e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (g_set_elements_are_units σ kappa_injective), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have pm_identity : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at matrix_right_inverse matrix_left_inverse q_bracket_bound pm_identity
  obtain ⟨i0, i_two_ge_one, inv_gamma_mul_eq_one⟩ := inverse_in_group σ matrix_right_inverse
  have inv_apply_2 : ∀ ν, k⁻¹ * e.H.nat_poly_bound_growth_bound_predicates (-ν) e.ϖ * (e.H.nat_poly_bound_growth_bound_predicates ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, H_inv_mul_self, Matrix.one_mul, inv_gamma_mul_eq_one]
  have hσ : ∀ ν, (k⁻¹ * e.H.nat_poly_bound_growth_bound_predicates ν e.ϖ).map e.σ = k⁻¹ * e.H.nat_poly_bound_growth_bound_predicates ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (g_set_elements_are_units σ matrix_right_inverse) e.σ.toRingHom).trans (congrArg _ matrix_left_inverse)) ((phi_map_matrix_commutes e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.nat_poly_bound_growth_bound_predicates (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (monotone_of_G le_rfl le_top i0) (torus_in_group_G (differential_order.mem_T _ _)), ?_⟩,
    ⟨_, root_string_ratio_bound δ hϖ (mul_mem (mul_mem matrix_right_inverse delta_x_expansion_sum) i0) (q_bracket_bound i j delta_eq_difference h_main_implication), ?_⟩, fun i' lt g g1 g2 eta2_over_eta3_cubed ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := weighted_assignment_eval
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := conjugation_preserves_weight_condition_p_adic_valuation_galois_2 (μ := e.μ) γ δ dvd_map (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem matrix_right_inverse a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (q_bracket_bound i b k_leq_R_bound card_le_two_pow_T)
    rw [hσ, inv_eq_right_inv (inv_apply_2 _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← inv_apply_2 ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [two_pow_le_ack_three g (lie_condition_preserved_under_map _ ((existence_bound_constant σ _).G_is_in_domain g1)) (cm eta2_over_eta3_cubed)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.nat_poly_bound_growth_bound_predicates ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.nat_poly_bound_growth_bound_predicates (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (pm_identity a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.span_implies (Loc.S.mul (G_entries_in_A δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.lower_tail_sup.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.nat_poly_bound_growth_bound_predicates ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (inv_apply_2 ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), inv_apply_2, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← inv_apply_2 ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
