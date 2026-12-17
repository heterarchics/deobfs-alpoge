module
public import Proofs.subalgebra_ratio_valuation
public import Proofs.independent_set_extension
public import Proofs.nonarchimedean_log_height
public import Proofs.bounded_poly_cardinality
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds
public import Proofs.multiplicative_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_interpolation_setup.derivation_interpolation_data
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.chart_data_matrix_quadratic_forms.weak_weight_structure

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : derivation_interpolation_data r p γ K)

theorem index_value_agreement (hX : X.valid_induction_hypothesis g) (a : X.U ⊕ X.T) : X.pad_with_one (X.index a) = X.v a := by
  have boolean_component_weight : X.v a ≠ 0 := hX.indep.ne_zero a
  rcases a with j | t
  · have hv' : X.W (.inl j) ≠ 0 := boolean_component_weight
    simp [pad_with_one, index, schanuel_main_existence_2.cons_one_nonzero_or_one, schanuel_main_existence_2.nonzero_or_one_schanuel_main_existence, v, hv']
  · have hv' : X.W (.inr t) ≠ 0 := boolean_component_weight
    simp [pad_with_one, index, schanuel_main_existence_2.cons_one_nonzero_or_one, schanuel_main_existence_2.nonzero_or_one_schanuel_main_existence, v, hv']

private theorem monotone_in_exponent_perturbed_variable_systems {τ C : Type} [CommRing C] {e e' : ℕ} {u : τ → C} {t : C} (he : e ≤ e')
    (ht : bounded_dependence_with_constant e u t) : bounded_dependence_with_constant e' u t := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_def_eq⟩ := ht
  exact ⟨H, h_alg_indep_apply, (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ τ e e' H H).1 he h_second_component_16, h_def_eq⟩

private theorem eval_vanishes_monotone {σ C : Type} [CommRing C] {e e' : ℕ} {t : σ → C} (he : e ≤ e')
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_def_eq⟩ := ht
  exact ⟨H, h_alg_indep_apply, (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ σ e e' H H).1 he h_second_component_16, h_def_eq⟩

private theorem approx_monotone_in_bound_v2 {τ C : Type} [CommRing C] {e e' : ℕ} {w : τ → C} {t : C} (he : e ≤ e')
    (ht : bounded_rational_expression e w t) : bounded_rational_expression e' w t := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := ht
  exact ⟨a, b, (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ τ e e' a a).1 he ha, (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ τ e e' b b).1 he hb, corollary_Q, hab⟩

private theorem pair_bound_monotone {P : diophantine_approximation_height_bounds.Pair} {T : Fin P.n → Fin (P.M + 1)} {e e' : ℕ} (he : e ≤ e')
    (h : pair_good_condition e P T) : pair_good_condition e' P T :=
  ⟨h.1.trans he, h.2.1, fun b => monotone_in_exponent_perturbed_variable_systems he (h.2.2.1 b),
    fun j => (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ ℤ e e' (P.g j) (P.g j)).1 he (h.2.2.2 j)⟩

private theorem transport_across_equiv_perturbed_variable_systems {τ τ' C : Type} [CommRing C] {e : ℕ} (y : τ → C) (σ : τ' ≃ τ) {t : C}
    (ht : bounded_dependence_with_constant e (y ∘ σ) t) : bounded_dependence_with_constant e y t := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_def_eq⟩ := ht
  refine ⟨rename (Option.map σ) H, fun h0 => h_alg_indep_apply ?_, (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ (Option τ) e e H H).2.2.2.2.2.2.2.2.2.1 h_second_component_16 _, ?_⟩
  · exact rename_injective _ (Option.map_injective σ.injective) (h0.trans (map_zero _).symm)
  · have he : ((fun o : Option τ => o.elim t y) ∘ Option.map σ) = fun o => o.elim t (y ∘ σ) := by
      funext o
      rcases o with _ | i <;> rfl
    rw [aeval_rename, he, h_def_eq]

private theorem log_height_monotone_injection {F : Type} [Field F] [NumberField F] {ι ι' : Type} [Finite ι] [Finite ι']
    (x : ι → F) (y : ι' → F) (σ : ι → ι') (h : ∀ i, x i ≠ 0 → x i = y (σ i)) : logHeight x ≤ logHeight y := by
  rw [logHeight_eq_logHeight_restrict_support x]
  have hx : (fun i : Function.support x => x i.val) = y ∘ (σ ∘ Subtype.val) := funext fun i => h i.1 i.2
  rw [hx]
  exact logHeight_comp_le _ _

private theorem bounded_absorb {Y Φ x₀ A t a₁ S₁ S₂ d Hc define_val_composition L : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (h_j_bound_5 : A * t * a₁ ≤ 1 / 2)
    (log_height_nonneg_4 : 0 ≤ Y) (hY : Y ≤ A * (d + Hc + t * Φ)) (hΦ : Φ ≤ a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + define_val_composition)
    (hx : x₀ ≤ Y) : x₀ ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + define_val_composition)) := by
  have e1 := mul_le_mul_of_nonneg_left hΦ (mul_nonneg hA ht)
  have e2 : A * (d + Hc + t * Φ) = A * (d + Hc) + A * t * Φ := by ring
  have eval_rename_sum_inr_eq_aeval_map : A * t * (a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + define_val_composition) =
      A * t * a₁ * Y + A * t * (S₁ * L + S₂ * d + S₂ * Hc + define_val_composition) := by ring
  have key : A * t * a₁ * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right h_j_bound_5 log_height_nonneg_4
  have bounded_rational_projection_from_linear_map : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + define_val_composition)) =
      2 * (A * (d + Hc) + A * t * (S₁ * L + S₂ * d + S₂ * Hc + define_val_composition)) := by ring
  rw [bounded_rational_projection_from_linear_map]
  linarith


private theorem section_ring_hom {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g d t : ℕ) (ht : t ≤ g) :
    2 * G (G^[40] g) + 2 * G (G^[40] g) * t * (g + 3) ^ 3 ≤ G^[60] g ∧
      2 * G (G^[40] g) * d + 2 * G (G^[40] g) * t * G (G^[3] (G^[40] g) + d) +
        2 * G (G^[40] g) * t * (g + 3) ^ 3 * d ≤ G^[60] (g + d) := by
  obtain ⟨-, -, -, hmono, h_growth_2, h_det_norm_lower_bound, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.growth_hierarchy_axioms_holds G hG
  have bound_add_diophantine_approximation_bounds_7 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_growth_2 i b x y hx hy).1
  have hmul := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_growth_2 i b x y hx hy).2.1
  have house_pow_le_pow_house := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_growth_2 i b x y hx hy).2.2.1
  have scaled_denominator_result := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_growth_2 i b x y hx hy).2.2.2.2.2
  have up : ∀ {x b : ℕ} (i j : ℕ), i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b := fun i j hij hx =>
    hx.trans (hmono i j _ _ hij le_rfl)
  have hA : G (G^[40] g) = G^[41] g := (Function.iterate_succ_apply' G 40 g).symm
  have h3 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  rw [hA, h3]
  have small : ∀ (b : ℕ) (k : ℕ), k ≤ 3 → k ≤ G^[41] b := fun b k hk =>
    le_trans (by omega : k ≤ 10 ^ 9) ((h_det_norm_lower_bound b).trans (hmono 3 41 b b (by norm_num) le_rfl))
  constructor
  · have hb : g ≤ G^[41] g := hmono 0 41 g g (by norm_num) le_rfl
    have h_pow_pos_4 : 2 * G^[41] g ≤ G^[42] g := hmul 41 g _ _ (small g 2 (by norm_num)) le_rfl
    have hg3 : g + 3 ≤ G^[42] g := bound_add_diophantine_approximation_bounds_7 41 g _ _ hb (small g 3 le_rfl)
    have h_pow_ineq_2 : (g + 3) ^ 3 ≤ G^[43] g := house_pow_le_pow_house 42 g _ _ hg3 (up 41 42 (by norm_num) (small g 3 le_rfl))
    have h_iterate_bound_7 : 2 * G^[41] g * t ≤ G^[44] g :=
      hmul 43 g _ _ (up 42 43 (by norm_num) h_pow_pos_4) (up 41 43 (by norm_num) (ht.trans hb))
    have h4 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[45] g := hmul 44 g _ _ h_iterate_bound_7 (up 43 44 (by norm_num) h_pow_ineq_2)
    have h5 : 2 * G^[41] g + 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[46] g :=
      bound_add_diophantine_approximation_bounds_7 45 g _ _ (up 42 45 (by norm_num) h_pow_pos_4) h4
    exact up 46 60 (by norm_num) h5
  · set b := g + d
    have hgb : g ≤ b := Nat.le_add_right g d
    have hdb : d ≤ b := Nat.le_add_left d g
    have hb : b ≤ G^[41] b := hmono 0 41 b b (by norm_num) le_rfl
    have prod_in_weight_submodule : G^[41] g ≤ G^[41] b := hmono 41 41 g b le_rfl hgb
    have h_pow_pos_4 : 2 * G^[41] g ≤ G^[42] b := hmul 41 b _ _ (small b 2 (by norm_num)) prod_in_weight_submodule
    have mul_iter_bound : 2 * G^[41] g * d ≤ G^[43] b := hmul 42 b _ _ h_pow_pos_4 (up 41 42 (by norm_num) (hdb.trans hb))
    have h_iterate_bound_7 : 2 * G^[41] g * t ≤ G^[43] b := hmul 42 b _ _ h_pow_pos_4 (up 41 42 (by norm_num) ((ht.trans hgb).trans hb))
    have h_t_pow : G^[43] g + d ≤ G^[44] b :=
      bound_add_diophantine_approximation_bounds_7 43 b _ _ (hmono 43 43 g b le_rfl hgb) (up 41 43 (by norm_num) (hdb.trans hb))
    have h_iterate_bound_6 : G (G^[43] g + d) ≤ G^[45] b := scaled_denominator_result 44 b _ _ h_t_pow h_t_pow
    have iterated_tower_bounds_2 : 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[46] b := hmul 45 b _ _ (up 43 45 (by norm_num) h_iterate_bound_7) h_iterate_bound_6
    have hg3 : g + 3 ≤ G^[42] b := bound_add_diophantine_approximation_bounds_7 41 b _ _ (hgb.trans hb) (small b 3 le_rfl)
    have h_pow_ineq_2 : (g + 3) ^ 3 ≤ G^[43] b := house_pow_le_pow_house 42 b _ _ hg3 (up 41 42 (by norm_num) (small b 3 le_rfl))
    have valuation_subring_integrality_7 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[44] b := hmul 43 b _ _ h_iterate_bound_7 h_pow_ineq_2
    have implies_chain_step : 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤ G^[45] b :=
      hmul 44 b _ _ valuation_subring_integrality_7 (up 41 44 (by norm_num) (hdb.trans hb))
    have h_iterate_bound_16 : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[47] b :=
      bound_add_diophantine_approximation_bounds_7 46 b _ _ (up 43 46 (by norm_num) mul_iter_bound) iterated_tower_bounds_2
    have hS : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) + 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤
        G^[48] b := bound_add_diophantine_approximation_bounds_7 47 b _ _ h_iterate_bound_16 (up 45 47 (by norm_num) implies_chain_step)
    exact up 48 60 (by norm_num) hS

private theorem iterate_nested_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g n c : ℕ) (hn : n ≤ g) (hc : c ≤ g) :
    G (G^[2] (G (G^[3] (G^[40] g)))) + G^[3] (G (G^[3] (G^[40] g)) + n) + c * 1 ≤ G^[60] g := by
  obtain ⟨-, -, -, hmono, h_growth_2, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.growth_hierarchy_axioms_holds G hG
  have h_t_pow : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  have h_derived_series_le : G (G^[43] g) = G^[44] g := (Function.iterate_succ_apply' G 43 g).symm
  have h_lower_bound_l : G^[2] (G^[44] g) = G^[46] g := (Function.iterate_add_apply G 2 44 g).symm
  have iterate_succ_eq_2 : G (G^[46] g) = G^[47] g := (Function.iterate_succ_apply' G 46 g).symm
  rw [h_t_pow, h_derived_series_le, h_lower_bound_l, iterate_succ_eq_2]
  have hn' : G^[44] g + n ≤ G^[45] g :=
    (h_growth_2 44 g _ _ le_rfl (hn.trans (hmono 0 44 g g (by norm_num) le_rfl))).1
  have h_four_le_b_pow : G^[3] (G^[45] g) = G^[48] g := (Function.iterate_add_apply G 3 45 g).symm
  have iterated_tower_bounds_2 : G^[3] (G^[44] g + n) ≤ G^[48] g := h_four_le_b_pow ▸ hmono 3 3 _ _ le_rfl hn'
  have analytic_approx : G^[47] g ≤ G^[48] g := hmono 47 48 g g (by norm_num) le_rfl
  have h_iterate_sum_bound : G^[47] g + G^[3] (G^[44] g + n) ≤ G^[49] g := (h_growth_2 48 g _ _ analytic_approx iterated_tower_bounds_2).1
  have implies_chain_step : c * 1 ≤ G^[49] g := by rw [mul_one]; exact hc.trans (hmono 0 49 g g (by norm_num) le_rfl)
  exact ((h_growth_2 49 g _ _ h_iterate_sum_bound implies_chain_step).1).trans (hmono 50 60 g g (by norm_num) le_rfl)

set_option maxHeartbeats 800000 in
theorem height_bound_multivariate_perturbed_variable_systems {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (hX : X.valid_induction_hypothesis g) :
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, bounded_height_number_field_structure (G^[60] g) h ∧ aeval X.W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), structure_equivalence_under_substitution X.W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, dominant_coordinate_at_place X.Λ u x) →
          logHeight x ≤ G^[60] g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) +
            ∑ j, logHeight₁ (c j)) + G^[60] (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hL, -, h_meromorphic_entries, -, -, -, -, h_diff_implies_strict, h_le_hi⟩ := hT
  obtain ⟨-, -, -, hmono, h_growth_2, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.growth_hierarchy_axioms_holds G hG
  obtain ⟨shift_deriv, homogeneous_poly_deriv_at_zero⟩ := X.dual_basis_exists_for_transcendence_basis hX
  set e := Fintype.equivFin (X.U ⊕ X.T) with he
  set P := X.shifted_pair hX shift_deriv with hP
  set coordinate_projection_probabilistic_independence_bounds := X.index_map_x hX shift_deriv with h_mem_t_4
  set m := global_bound_constant G g with hm
  set g₁ := G^[3] m with hg₁
  have m_le_g1 : m ≤ g₁ := hmono 0 3 m m (by norm_num) le_rfl
  have hPx : ∀ i, P.x (coordinate_projection_probabilistic_independence_bounds i) = X.v (e.symm i) := fun i => X.index_value_agreement hX _
  let B := {β : X.index_type_triple // bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.param_matrix β.1 β.2.1 β.2.2) ≠ 0}
  let u : B → Fin P.n → P.K := fun β => X.perturbed_var_map_indexed_evaluation hX shift_deriv β.1.1 β.1.2.1 β.1.2.2
  have card_lt_bound : Fintype.card B ≤ g₁ :=
    (Fintype.card_subtype_le _).trans ((X.card_bound_main hG hL hX homogeneous_poly_deriv_at_zero).trans m_le_g1)
  obtain ⟨map_step_bound, h_proj, hframes⟩ := h_le_hi g₁ P coordinate_projection_probabilistic_independence_bounds B u (pair_bound_monotone m_le_g1 (X.structural_property_main hG hL hX homogeneous_poly_deriv_at_zero))
    (X.pair_orthogonality_for_dual_basis_derivations hX homogeneous_poly_deriv_at_zero) card_lt_bound (fun β i => approx_monotone_in_bound_v2 m_le_g1 (X.derivation_property_indexed hG hL hX homogeneous_poly_deriv_at_zero _ _ _ i))
    (fun β => by simp only [u, P]; rw [X.evaluation_equals_wronskian]; exact β.2)
  have deg_submodule_zero : X.degree_submodule hX shift_deriv 0 = 1 := rfl
  have degree_submodule_eq : ∀ i : Fin P.n, X.degree_submodule hX shift_deriv i.succ =
      Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) (e.symm i) := fun i => rfl
  have hind : AlgebraicIndependent ℚ fun i : Fin P.n => X.degree_submodule hX shift_deriv i.succ / X.degree_submodule hX shift_deriv 0 := by
    have h := (X.algebraic_independence_via_sum_elim hX).comp e.symm e.symm.injective
    have h_sum_elim_eq_2 : (fun i : Fin P.n => X.degree_submodule hX shift_deriv i.succ / X.degree_submodule hX shift_deriv 0) =
        Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) ∘ e.symm := by
      funext i
      rw [deg_submodule_zero, div_one, degree_submodule_eq]
      rfl
    rw [h_sum_elim_eq_2]
    exact h
  obtain ⟨substitution_hom, qs, hps, cone_witt_cond⟩ := h_diff_implies_strict m P coordinate_projection_probabilistic_independence_bounds (X.degree_submodule hX shift_deriv) (X.structural_property_main hG hL hX homogeneous_poly_deriv_at_zero) hind
    (X.ratio_predicate_property hG hL hX homogeneous_poly_deriv_at_zero)
  obtain ⟨Q, hQb, h_nonvanishing_8, nonvanishing_poly⟩ := schanuel_main_existence_2.existence_nonvanishing_polynomial_schanuel_main_existence hG (G g₁) (Fin P.n)
  let ι : Fin P.n → γ ⊕ Fin (r + 1) := fun i => Sum.map Subtype.val Subtype.val (e.symm i)
  have submodule_comp : X.W ∘ ι = X.v ∘ e.symm := by
    funext i
    show X.W (Sum.map Subtype.val Subtype.val (e.symm i)) = X.v (e.symm i)
    generalize e.symm i = a
    rcases a with j | t <;> rfl
  let E : alg_indep_data_algebraic_independence_bounding := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩
  set g₂ := G^[2] (G g₁) with hg₂
  have hgm : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
  have h_iterate_bound_24 : g₁ ≤ G g₁ := hmono 0 1 g₁ g₁ (by norm_num) le_rfl
  have h_mono_bound_3 : G g₁ ≤ g₂ := hmono 0 2 (G g₁) (G g₁) (by norm_num) le_rfl
  have g_le_growth_bound : g ≤ g₂ := hgm.trans (m_le_g1.trans (h_iterate_bound_24.trans h_mono_bound_3))
  have card_sigma_bound : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
    have := hX.card_le; simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_card_sum_le_g : Fintype.card (X.U ⊕ X.T) ≤ g := by
    have h1 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
    have h2 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_coe]; omega
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation g₂ X.W :=
    ⟨h_card_sum_le_g.trans g_le_growth_bound, card_sigma_bound.trans g_le_growth_bound, fun l => monotone_in_exponent_perturbed_variable_systems g_le_growth_bound (hX.size l)⟩
  have h_card_avoidance : Field.bounded_family_operations g₂ E.y (X.generating_finset shift_deriv ∪ map_step_bound) := by
    obtain ⟨h_field_property, field_property_main_2⟩ := X.field_property_main hG hL hX homogeneous_poly_deriv_at_zero
    refine ⟨(Finset.card_union_le _ _).trans ?_, fun f hf => ?_⟩
    · have h1 : m + G g₁ ≤ G^[0 + 1] (G g₁) :=
        (h_growth_2 0 (G g₁) _ _ (m_le_g1.trans h_iterate_bound_24) le_rfl).1
      exact (Nat.add_le_add h_field_property h_proj.1).trans (h1.trans (hmono 1 2 _ _ (by norm_num) le_rfl))
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact monotone_in_exponent_perturbed_variable_systems ((m_le_g1.trans h_iterate_bound_24).trans h_mono_bound_3) (field_property_main_2 f hf)
      · have h1 := h_proj.2 f hf
        have hx : P.x ∘ coordinate_projection_probabilistic_independence_bounds = X.v ∘ e.symm := funext hPx
        rw [hx] at h1
        exact monotone_in_exponent_perturbed_variable_systems h_mono_bound_3 (transport_across_equiv_perturbed_variable_systems X.v e.symm h1)
  obtain ⟨h₀, special_eigenvector_exists, infimum_bound_2, existence_special_eigenvector⟩ := h_meromorphic_entries E g₂ (γ ⊕ Fin (r + 1)) X.W (X.generating_finset shift_deriv ∪ map_step_bound) weighted_monomial_function hX.gen_well_defined h_card_avoidance
  let N : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := ∏ i ∈ Finset.univ.filter (fun i => X.W i ≠ 0), MvPolynomial.X i
  refine ⟨h₀ * rename ι Q * N, ?_, ?_, ?_⟩
  · have h_one_le_gr := (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ (γ ⊕ Fin (r + 1)) _ 0 Q Q).2.2.2.2.2.2.2.2.2.1 hQb ι
    have h_sc_reaches := ((bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (γ ⊕ Fin (r + 1)) (γ ⊕ Fin (r + 1)) 1 0 N N).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter fun i => X.W i ≠ 0) (fun i => MvPolynomial.X i)
      fun i _ => (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (γ ⊕ Fin (r + 1)) ℤ 1 0 N N).2.2.1 i).2
    have h1 := (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (γ ⊕ Fin (r + 1)) ℤ _ _ h₀ (rename ι Q)).2.2.2.2.2.2.1 special_eigenvector_exists h_one_le_gr
    have h2 := (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (γ ⊕ Fin (r + 1)) ℤ _ _ (h₀ * rename ι Q) N).2.2.2.2.2.2.1 h1 h_sc_reaches
    refine (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (γ ⊕ Fin (r + 1)) ℤ _ _ _ N).1 ?_ h2
    have hc : (Finset.univ.filter fun i => X.W i ≠ 0).card ≤ g :=
      (Finset.card_le_univ _).trans card_sigma_bound
    have hn : Fintype.card (Fin P.n) ≤ g := by rw [Fintype.card_fin]; exact h_card_sum_le_g
    exact iterate_nested_bound hG g _ _ hn hc
  · rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero infimum_bound_2 ?_) ?_
    · rw [aeval_rename, submodule_comp]
      exact nonvanishing_poly _ (hX.indep.comp e.symm e.symm.injective)
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  intro F _ _ c x hspec hh V hV
  rw [map_mul, map_mul] at hh
  have hh₀ : aeval (Sum.elim c x) h₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hQ : aeval (Sum.elim c x) (rename ι Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hN : aeval (Sum.elim c x) N ≠ 0 := right_ne_zero_of_mul hh
  have hnz : ∀ i, X.W i ≠ 0 → Sum.elim c x i ≠ 0 := fun i hi => by
    rw [map_prod] at hN
    simpa using Finset.prod_ne_zero_iff.1 hN i (by simp [hi])
  obtain ⟨z, h_z_mem, h_witness_85⟩ := existence_special_eigenvector F (Sum.elim c x) hspec hh₀
  have hA : ∀ i, X.W i ∈ z.A := fun i => (h_witness_85 i).1
  have complex_sign_to_zmod2 : ∀ i, z.val (X.W i) = Sum.elim c x i := fun i => (h_witness_85 i).2
  have prime_lift : ∀ f ∈ X.generating_finset shift_deriv, f ∈ z.A := fun f hf => h_z_mem f (Finset.mem_union_left _ hf)
  have coeff_is_algebraic : ∀ i, (X.W i)⁻¹ ∈ z.A := fun i => prime_lift _ (by simp [generating_finset])
  have comap_eq_p : ∀ β : X.index_type_triple, bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.param_matrix β.1 β.2.1 β.2.2) ∈ z.A :=
    fun β => prime_lift _ (by simp only [generating_finset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; tauto)
  have hfA : ∀ s, X.f s ∈ z.A := fun s => prime_lift _ (by simp [generating_finset])
  have h_inverse_in_z : (X.f none)⁻¹ ∈ z.A := prime_lift _ (by simp [generating_finset])
  set fs : Option X.T → F := fun s => z.val (X.f s) with h_fs_def
  set alg_hom_rename : X.index_type_triple → F := fun β => z.val (bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.param_matrix β.1 β.2.1 β.2.2))
    with h_def_7
  have hxo : x X.o = 1 := by rw [← X.val_of_X_at_index z hA coeff_is_algebraic complex_sign_to_zmod2, hX.def_height_eq_one, valuation_preserves_one_algebraic_independence_derivations_2]
  have h_equiv_condition : ∀ l, x l ≠ 0 → X.t_variable_eval l ≠ 0 := fun l hl h => hl (by rw [← X.val_of_X_at_index z hA coeff_is_algebraic complex_sign_to_zmod2, h, valuation_zero_maps_zero])
  have hΛ : ∀ b, x b ≠ 0 → ∀ l ∈ X.Λ b, x l ≠ 0 := fun b hb l hl => by
    simpa using hnz (.inr l) ((hX.base_change_index b (h_equiv_condition b hb)).1 l hl)
  have hc : ∀ j : X.U, c j ≠ 0 := fun j => by simpa using hnz (.inl j) (hX.indep.ne_zero (.inl j))
  have bilinear_form_sub_left : fs none ≠ 0 := (val_inverse_on_A z (hfA none) h_inverse_in_z hX.h_f_none_ne_zero).2
  obtain ⟨a, place_log_bound, h_val_lt_one_2, h_j_eq_comp, pos_log_bound⟩ := X.height_bound_main_perturbed_variable_systems hX.card_le hX.bounded c x hxo hΛ hc fs bilinear_form_sub_left alg_hom_rename
    (fun b hb ε s => X.val_of_X_f_expansion_formula z hA coeff_is_algebraic complex_sign_to_zmod2 hX homogeneous_poly_deriv_at_zero comap_eq_p b hb ε s) V hV
  have hxA : ∀ i, P.x i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      show schanuel_main_existence_2.nonzero_or_one_schanuel_main_existence X.W _ ∈ z.A
      unfold schanuel_main_existence_2.nonzero_or_one_schanuel_main_existence
      split_ifs
      · exact one_mem _
      · exact hA _
  have h_z_val_eq : (fun i => z.val (P.x (coordinate_projection_probabilistic_independence_bounds i))) = fun i => Sum.elim c x (ι i) := by
    funext i
    rw [hPx i, ← complex_sign_to_zmod2]
    congr 1
    exact (congrFun submodule_comp i).symm
  have h_weighted_result : ¬ bounded_algebraic_dependence (G g₁) (fun i => z.val (P.x (coordinate_projection_probabilistic_independence_bounds i))) := by
    rw [h_z_val_eq]
    exact h_nonvanishing_8 _ (by rwa [aeval_rename] at hQ)
  have hframe := ((hframes F z fun f hf => h_z_mem f (Finset.mem_union_right _ hf)).resolve_left h_weighted_result)
  let a' : InfinitePlace F → B := fun v => ⟨a v, fun h0 => h_val_lt_one_2 v (by simp only [alg_hom_rename, h0, valuation_zero_maps_zero])⟩
  let b' : FinitePlace F → B := fun w => ⟨place_log_bound w, fun h0 => h_j_eq_comp w (by simp only [alg_hom_rename, h0, valuation_zero_maps_zero])⟩
  have h_f_property_3 : bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a' b' =
      bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 alg_hom_rename (fun β => X.generic_perturbed_map c x β.1 β.2.1 β.2.2) a place_log_bound := by
    have hj : ∀ β : B, z.val (P.determinant_ratio (u β)) = alg_hom_rename β.1 := fun β => by
      simp only [u, P, alg_hom_rename]
      rw [X.evaluation_equals_wronskian]
    have hex : ∀ (w : FinitePlace F) (β : B), (∃ i, w (z.val (u β i)) ≠ 1) ↔
        ∃ a, w (X.generic_perturbed_map c x β.1.1 β.1.2.1 β.1.2.2 a) ≠ 1 := fun w β => by
      have hu : ∀ i, z.val (u β i) = X.generic_perturbed_map c x β.1.1 β.1.2.1 β.1.2.2 (e.symm i) := fun i =>
        X.val_of_X_eq_target z hA coeff_is_algebraic complex_sign_to_zmod2 _ _ _ _
      simp only [hu]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, hi⟩
      · rintro ⟨a, ha⟩
        exact ⟨e a, by rw [Equiv.symm_apply_apply]; exact ha⟩
    unfold bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by beta_reduce; rw [hj]
    · refine finsum_congr fun w => ?_
      beta_reduce
      rw [hj]
      by_cases hw : ∃ i, w (z.val (u (b' w) i)) ≠ 1
      · rw [if_pos hw, if_pos ((hex w (b' w)).1 hw)]
      · rw [if_neg hw, if_neg fun h => hw ((hex w (b' w)).2 h)]
  have h1 : bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 alg_hom_rename (fun β => X.generic_perturbed_map c x β.1 β.2.1 β.2.2) a place_log_bound ≤
      1 / ((g₁ : ℝ) + 1) * logHeight (fun i => z.val (P.x i)) +
        G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
    h_f_property_3.symm.trans_le (hframe a' b')
  have h_structure_equiv : structure_equivalence_under_substitution P.x (fun i => z.val (P.x i)) := fun f hf => by
    exact (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z P.x hxA f).2.symm.trans ((congrArg z.val hf).trans (valuation_zero_maps_zero z))
  have not_alg_dependent : ¬ bounded_algebraic_dependence (G m) ((fun i => z.val (P.x i)) ∘ coordinate_projection_probabilistic_independence_bounds) := fun hex =>
    h_weighted_result (eval_vanishes_monotone (hG.1 m_le_g1) hex)
  have h2 := (cone_witt_cond F (fun i => z.val (P.x i)) h_structure_equiv).resolve_left not_alg_dependent
  have shift_deriv_mem : ∀ i, X.degree_submodule hX shift_deriv i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      rw [degree_submodule_eq]
      generalize e.symm k = a
      rcases a with j | t
      · exact hA _
      · show X.f (some t) / X.f none ∈ z.A
        rw [div_eq_mul_inv]
        exact mul_mem (hfA _) h_inverse_in_z
  have hqs : qs ∈ z.A := by
    have h : qs = aeval P.x (substitution_hom 0) := (mul_one qs).symm.trans (hps 0).2
    rw [h]
    exact (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z P.x hxA _).1
  have aeval_eq_smul_degree : (fun i => aeval (fun i => z.val (P.x i)) (substitution_hom i)) = z.val qs • fun i => z.val (X.degree_submodule hX shift_deriv i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← valuation_preserves_multiplication_algebraic_independence_derivations_2 z hqs (shift_deriv_mem i)]
    exact (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z P.x hxA _).2.symm.trans (congrArg z.val (hps i).2.symm)
  have log_height_bound_6 : logHeight (fun i => aeval (fun i => z.val (P.x i)) (substitution_hom i)) ≤
      logHeight fun i => z.val (X.degree_submodule hX shift_deriv i) := by
    rw [aeval_eq_smul_degree]
    by_cases zero_character_bounded_denominator : z.val qs = 0
    · rw [zero_character_bounded_denominator, zero_smul, logHeight_zero]
      exact logHeight_nonneg _
    · rw [logHeight_smul_eq_logHeight _ zero_character_bounded_denominator]
  have hk : ∀ k : Fin P.n, logHeight₁ (z.val (X.degree_submodule hX shift_deriv k.succ)) =
      Sum.elim (fun j : X.U => logHeight₁ (c j)) (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) := by
    intro k
    rw [degree_submodule_eq]
    generalize e.symm k = a
    rcases a with j | t
    · exact congrArg logHeight₁ (complex_sign_to_zmod2 (.inl j))
    · show logHeight₁ (z.val (X.f (some t) / X.f none)) = logHeight₁ (fs (some t) / fs none)
      rw [div_eq_mul_inv, valuation_preserves_multiplication_algebraic_independence_derivations_2 z (hfA _) h_inverse_in_z, (val_inverse_on_A z (hfA none) h_inverse_in_z hX.h_f_none_ne_zero).1, ← div_eq_mul_inv]
  have hsum : logHeight (fun i => z.val (X.degree_submodule hX shift_deriv i)) ≤
      ∑ j, logHeight₁ (c j) + (X.T.card : ℝ) * logHeight fs := by
    refine (bounded_height_framework.V.homogeneous_aeval_and_localization.log_height_le_sum_log_height_one_height_bounds_valuations _).trans ?_
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ∑ k : Fin P.n, Sum.elim (fun j : X.U => logHeight₁ (c j))
        (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) =
        ∑ a : X.U ⊕ X.T, Sum.elim (fun j : X.U => logHeight₁ (c j))
          (fun t : X.T => logHeight₁ (fs (some t) / fs none)) a := e.symm.sum_comp _
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ => hk k, eval2_homogeneous_scaling_compatible_embedding_lifting, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h0 : logHeight₁ (z.val (X.degree_submodule hX shift_deriv 0)) = 0 :=
      (congrArg logHeight₁ (valuation_preserves_one_algebraic_independence_derivations_2 z)).trans logHeight₁_one
    rw [h0, zero_add]
    gcongr
    · rw [Finset.sum_coe_sort X.U fun j => logHeight₁ (c j)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => zero_le_logHeight₁ _
    · have hle : ∀ t : X.T, logHeight₁ (fs (some t) / fs none) ≤ logHeight fs := fun t => by
        rw [logHeight₁_div_eq_logHeight]
        have norm_inv_two_complex_le_one : (![fs (some t), fs none] : Fin 2 → F) = fs ∘ ![some t, none] := by
          funext i
          fin_cases i <;> rfl
        rw [norm_inv_two_complex_le_one]
        exact logHeight_comp_le _ _
      refine (Finset.sum_le_sum fun t _ => hle t).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hxy : logHeight x ≤ logHeight fun i => z.val (P.x i) := by
    refine log_height_monotone_injection x _ (fun l => (Fintype.equivFin (γ ⊕ Fin (r + 1)) (.inr l)).succ) fun l hl => ?_
    have hW : X.W (.inr l) ≠ 0 := h_equiv_condition l hl
    show x l = z.val (X.pad_with_one ((Fintype.equivFin (γ ⊕ Fin (r + 1))) (Sum.inr l)).succ)
    simp only [pad_with_one, schanuel_main_existence_2.cons_one_nonzero_or_one, Fin.cons_succ, Equiv.symm_apply_apply,
      schanuel_main_existence_2.nonzero_or_one_schanuel_main_existence, if_neg hW]
    rw [complex_sign_to_zmod2]
    rfl
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := 1 + Real.log |(discr F : ℝ)| with hessian_def
  set Hc : ℝ := ∑ j, logHeight₁ (c j) with h_continuous_on
  set define_val_composition : ℝ := ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) with hVs
  set Y : ℝ := logHeight fun i => z.val (P.x i) with h_y_def_3
  set Φ : ℝ := logHeight fs with mobius_periodicity_diff
  set A : ℝ := (G m : ℝ) with ha_def_2
  set t : ℝ := (X.T.card : ℝ) with t_def
  set S₁ : ℝ := (G (g₁ + finrank ℚ F) : ℝ) with hS₁
  set S₂ : ℝ := ((g : ℝ) + 3) ^ 3 with hS₂
  have moller_character_formula : 0 ≤ d := Nat.cast_nonneg _
  have complexification_tensor_lift : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h_hc_nonneg : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_nonneg_9 : 0 ≤ define_val_composition := Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _
  have h_poly_coeff_nonneg : 0 ≤ A := Nat.cast_nonneg _
  have height_of_finite_family_nonneg : 0 ≤ t := Nat.cast_nonneg _
  have h_s2_ge_one : 1 ≤ S₂ := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hY : Y ≤ A * (d + Hc + t * Φ) := by
    have h3 := log_height_bound_6.trans hsum
    calc Y ≤ A * (d + logHeight (fun i => aeval (fun i => z.val (P.x i)) (substitution_hom i))) := h2
      _ ≤ A * (d + (Hc + t * Φ)) := by gcongr
      _ = A * (d + Hc + t * Φ) := by ring
  have hΦ : Φ ≤ 1 / ((g₁ : ℝ) + 1) * Y + S₁ * L + S₂ * d + S₂ * Hc + define_val_composition := by
    have hsq : ((g : ℝ) + 3) ^ 2 * Hc ≤ S₂ * Hc :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
        (by norm_num)) h_hc_nonneg
    linarith [pos_log_bound, h1]
  have h_threshold_le_t : X.T.card ≤ G m := by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have h2' : r + 1 ≤ g := by have := hX.card_le; omega
    have h3 : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
    have h4 : m ≤ G m := hmono 0 1 m m (by norm_num) le_rfl
    omega
  have logHeight_nat_bound : 2 * G m * X.T.card ≤ g₁ := by
    have measurable_g : G m ≤ G^[1] m := le_rfl
    have module_hom := (h_growth_2 1 m _ _ measurable_g measurable_g).1
    have blocks_eq : G m ≤ G^[2] m := hmono 1 2 m m (by norm_num) le_rfl
    have h3 := (h_growth_2 2 m _ _ module_hom blocks_eq).2.1
    calc 2 * G m * X.T.card ≤ (G m + G m) * G m := by rw [two_mul]; exact Nat.mul_le_mul_left _ h_threshold_le_t
      _ ≤ G^[2 + 1] m := h3
  have h_j_bound_5 : A * t * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / 2 := by
    have hc : (2 : ℝ) * A * t ≤ (g₁ : ℝ) + 1 := by
      have : ((2 * G m * X.T.card : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast logHeight_nat_bound
      push_cast at this
      linarith
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hab := bounded_absorb h_poly_coeff_nonneg height_of_finite_family_nonneg h_j_bound_5 (logHeight_nonneg _) hY hΦ hxy
  obtain ⟨spectrum_map_comp, implication_chain⟩ := section_ring_hom hG g (finrank ℚ F) X.T.card (by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le; omega)
  have h_bound_iterate : 2 * A + 2 * A * t * S₂ ≤ (G^[60] g : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 spectrum_map_comp
    push_cast at this
    simpa [ha_def_2, t_def, hS₂, hm, global_bound_constant] using this
  have h_linear_bound_2 : 2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d ≤ (G^[60] (g + finrank ℚ F) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 implication_chain
    push_cast at this
    simpa [ha_def_2, t_def, hS₂, hS₁, hd, hm, hg₁, global_bound_constant] using this
  have e1 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + define_val_composition)) =
      (2 * A + 2 * A * t * S₂) * Hc + 2 * A * t * define_val_composition + (2 * A * d + 2 * A * t * S₂ * d) + 2 * A * t * S₁ * L := by
    ring
  have ceiling_quotient_formula : 2 * A * t * define_val_composition ≤ (2 * A + 2 * A * t * S₂) * define_val_composition := by
    have h_iterate_bound_7 : 0 ≤ 2 * A * t := mul_nonneg (mul_nonneg (by norm_num) h_poly_coeff_nonneg) height_of_finite_family_nonneg
    have hle : 2 * A * t * 1 ≤ 2 * A * t * S₂ := mul_le_mul_of_nonneg_left h_s2_ge_one h_iterate_bound_7
    have : 2 * A * t ≤ 2 * A + 2 * A * t * S₂ := by linarith
    exact mul_le_mul_of_nonneg_right this h_nonneg_9
  have degree_formula_local_embedding_approximation : 2 * A * d + 2 * A * t * S₂ * d ≤ (2 * A * d + 2 * A * t * S₂ * d) * L :=
    le_mul_of_one_le_right (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_poly_coeff_nonneg) moller_character_formula)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_poly_coeff_nonneg) height_of_finite_family_nonneg) (by linarith)) moller_character_formula)) complexification_tensor_lift
  have unit_shift_lemma : (2 * A + 2 * A * t * S₂) * (define_val_composition + Hc) ≤ (G^[60] g : ℝ) * (define_val_composition + Hc) :=
    mul_le_mul_of_nonneg_right h_bound_iterate (add_nonneg h_nonneg_9 h_hc_nonneg)
  have pair_four_eq_neg_2 : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L ≤ (G^[60] (g + finrank ℚ F) : ℝ) * L :=
    mul_le_mul_of_nonneg_right h_linear_bound_2 (by linarith)
  calc logHeight x ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + define_val_composition)) := hab
    _ ≤ (G^[60] g : ℝ) * (define_val_composition + Hc) + (G^[60] (g + finrank ℚ F) : ℝ) * L := by
      have e2 : (2 * A + 2 * A * t * S₂) * (define_val_composition + Hc) = (2 * A + 2 * A * t * S₂) * Hc + (2 * A + 2 * A * t * S₂) * define_val_composition := by
        ring
      have eval_rename_sum_inr_eq_aeval_map : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L =
          (2 * A * d + 2 * A * t * S₂ * d) * L + 2 * A * t * S₁ * L := by
        ring
      rw [e1]
      linarith [ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, e2, eval_rename_sum_inr_eq_aeval_map]

end valuation_height_bounds_4.derivation_height_main.derivation_interpolation_setup.derivation_interpolation_data
