module
public import Proofs.modular_unit_closure

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace modular_forms_core.A
noncomputable section

theorem weighted_by_measure {p : ℕ} [Fact p.Prime] (M : mat2_zmod_p p) (h : ∀ a, a ≠ 0 → M *ᵥ a = a ∨ M *ᵥ a = -a) : M = 1 ∨ M = -1 := by
  have a := h ![1, 0] (by simp)
  have b := h ![0, 1] (by simp)
  have c := h ![1, 1] (by simp)
  simp only [← Matrix.ext_iff, funext_iff, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two] at a b c ⊢
  simp at a b c ⊢
  grind

theorem implies_loc : Loc := by
  intro O p A _ f _ reduction_coordinate_height_dichotomy hf P s m δ μ ρ local_invariant_smooth Ps cm inj hs lim
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  obtain ⟨choice_alpha_exponential_bound, choice_lower_bound, -⟩ := inverse_decomposition reduction_coordinate_height_dichotomy
  have galois_topology_filter : ∀ Q ∈ insert P s, witt_congruence_pair O p Q P := Finset.forall_mem_insert .. |>.2
    ⟨⟨by simp, by simp, by simp⟩, fun Q q => (hs Q q).1⟩
  have bound_g_by_beta_J : ∀ Q ∈ insert P s, Q.c₄ ∈ O := fun Q q => unit_shift_by_nonunit_stays_in_O local_invariant_smooth (galois_topology_filter Q q).1
  have v6 : ∀ Q ∈ insert P s, Q.c₆ ∈ O := fun Q q => eval_in_ring_of_domain (θ := 0) c6_in_subring (bound_g_by_beta_J Q q) (zero_mem _)
  have PT := Finset.mem_insert_self P s
  obtain ⟨u, u0, hu⟩ := lifted_polynomial (O := O) (κ := {a : Fin 2 → ZMod p // a ≠ 0})
    (ι := {e : (Fin 2 → ZMod p) → Fin 2 → ZMod p // (∀ a, a ≠ 0 → e a ≠ 0) ∧ ∃ a, a ≠ 0 ∧ e a ≠ a ∧ e a ≠ -a})
    (fun e a => P.x p (e.1 a) - P.x p a) (fun e a => sub_mem (x_function_in_ring reduction_coordinate_height_dichotomy local_invariant_smooth (e.2.1 a a.2)) (x_function_in_ring reduction_coordinate_height_dichotomy local_invariant_smooth a.2))
    fun e => let ⟨a, h, k⟩ := e.2.2; ⟨⟨a, h⟩, x_difference_not_unit reduction_coordinate_height_dichotomy local_invariant_smooth (e.2.1 a h) h k.1 k.2⟩
  let Φ : SL(2, ℤ) → (dual_pair_separation → ℂ) × (dual_pair_separation → ℂ) := fun g => (fun R => ∑ a, u a * R.x p (modular_action_on_zmodn_vectors g a.1), fun R => f (g • R.τ))
  have hΦ : ∀ g g', modular_action_on_zmodn_vectors (N := p) g = modular_action_on_zmodn_vectors g' → Φ g = Φ g' := fun g g' e => by
    refine Prod.ext (by simp only [Φ, e]) (funext fun R => ?_)
    have := (hf (g' * g⁻¹)⁻¹).1 (Matrix.ext_iff_mulVec.2 fun a => by
      rw [one_mulVec]
      exact (modular_action_composition g' g⁻¹ a).trans (by rw [← e, ← modular_action_composition, mul_inv_cancel, modular_action_identity])) (g' • R.τ)
    simpa [smul_smul, Φ] using this
  have ac : ∀ g k, (Φ g).map (· ∘ base_tag_true k) (· ∘ base_tag_true k) = Φ (g * k) := fun g k =>
    Prod.ext (funext fun R => by simp only [Φ, Prod.map, Function.comp, sl2z_action_compatible_with_x_evaluation, modular_action_composition])
      (funext fun R => congrArg f (smul_smul g k R.τ))
  obtain ⟨S, s1, s2⟩ := small_truncation_span Φ hΦ (fun k x => x.map (· ∘ base_tag_true k) (· ∘ base_tag_true k)) ac
  have neg : Φ (-1) = Φ 1 := by
    have : base_tag_true (-1) = id := funext fun R => by
      cases R
      simp only [base_tag_true, ModularGroup.SL_neg_smul, one_smul]
      simp [iterate_bound_arithmetic.sigma_denominator]
    simpa [this] using (ac 1 (-1)).symm
  have hom : ∀ g, Hom O p 1 (Φ g).1 := fun g => by
    convert Hom.eval_finset_sum_valuation_height_bounds_5 (s := Finset.univ) fun a _ =>
      Hom.mul (k := 0) ⟨_, constant_modular_form (u0 a), (mul_one _).symm⟩ (homomorphism_construction reduction_coordinate_height_dichotomy (modular_action_preserves_nonzero g a.2)) using 1
    funext R; simp [Φ]
  obtain ⟨⟨n, R, r1, r2⟩, pr⟩ := product_expansion_and_difference_formula (O := O) (N := p) s2 Prod.fst
    (fun x h => let ⟨g, e⟩ := (s1 x).1 h; e ▸ hom g) (fun _ _ _ => rfl) ((s1 _).2 ⟨1, rfl⟩)
  obtain ⟨F, f1, f2⟩ := pr Prod.snd (fun x h => by
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    obtain ⟨β, a, b⟩ := (hf g).2
    exact modular_form_composition b a) fun _ _ _ => rfl
  obtain ⟨D, d1, d2⟩ := pr (fun _ => 1) (fun _ _ => one_mem _) fun _ _ _ => rfl
  have sup_valuation_of_finite_family : ∀ Q ∈ insert P s, ∀ g, (Φ g).1 Q ∈ O := fun Q q g =>
    sum_mem fun a _ => mul_mem (u0 a) (x_function_in_ring reduction_coordinate_height_dichotomy (bound_g_by_beta_J Q q) (modular_action_preserves_nonzero g a.2))
  have un : ∀ Q ∈ insert P s, ∏ x ∈ S.erase (Φ 1), (-(Φ 1).1 P + x.1 Q) ∉ O.nonunits := fun Q q => by
    refine Finset.prod_induction _ (· ∉ O.nonunits) (fun _ _ => units_closed_under_mul) one_is_unit_modular_units_actions fun x h => ?_
    obtain ⟨ne, h⟩ := Finset.mem_erase.1 h
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    refine nonunit_shift_preserves_nonunit (hu ⟨modular_action_on_zmodn_vectors g, fun a => modular_action_preserves_nonzero g, not_not.1 fun k => ne ?_⟩) ?_
    · rcases weighted_by_measure (subgroup_map p (g⁻¹).1) fun a h => not_not.1 fun e => k ⟨a, h, not_or.1 e⟩ with e | e
      · exact hΦ _ _ (funext fun a => by rw [modular_action_identity, modular_action_on_zmodn_vectors, e, one_mulVec])
      · refine (hΦ _ _ (funext fun a => ?_)).trans neg
        rw [modular_action_on_zmodn_vectors, modular_action_on_zmodn_vectors, e]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [subgroup_map]
    · convert sum_mem fun a (_ : a ∈ Finset.univ) => index_shift_fn (u0 a) ((galois_topology_filter Q q).2.2 _ (modular_action_preserves_nonzero g a.2)) using 1
      simp only [Φ, modular_action_identity, mul_sub, Finset.sum_sub_distrib]; ring
  have norm_ratio_bound_special := fun F h Q => tendsto_modular_transform_ring (F := F) (hom 1) h Q
  have witt_vector_iterated_verschiebung := fun Q q => sup_valuation_of_finite_family Q q 1
  have weighted_derivative_combination : ∀ R, nonzero_c4_c6 R → F R = f R.τ * D R := fun R r => by rw [f2 R r, d2 R r]; simp [Φ]
  have kernel_induced_distance := fun Q q => regular_of_cuspidal (cm Q q)
  have dual_basis_pair_for_submodule : D P ∉ O.nonunits := by rw [d2 P (kernel_induced_distance P PT), Pi.one_apply, one_mul]; exact un P PT
  set θ := (Φ 1).1
  let pair_four_eq_neg_2 : dual_pair_separation → dual_pair_separation → ℂ := fun Q => dual_pair_separation.c₄ ^ 2 + dual_pair_separation.c₄ * (fun _ => Q.c₄) + fun _ => Q.c₄ ^ 2
  let bounded_isotropic_set_cardinality : dual_pair_separation → dual_pair_separation → ℂ := fun Q => dual_pair_separation.c₆ + fun _ => Q.c₆
  have galois_division_valuation : ∀ Q ∈ insert P s, pair_four_eq_neg_2 Q ∈ band_bounded_set O θ := fun Q q =>
    add_mem (add_mem (pow_mem c4_in_subring_modular_units_actions 2) (mul_mem c4_in_subring_modular_units_actions (constant_function_in_subring_modular_units_actions (bound_g_by_beta_J Q q)))) (constant_function_in_subring_modular_units_actions (pow_mem (bound_g_by_beta_J Q q) 2))
  have galois_analytic_div : ∀ Q ∈ insert P s, bounded_isotropic_set_cardinality Q ∈ band_bounded_set O θ := fun Q q => add_mem c6_in_subring (constant_function_in_subring_modular_units_actions (v6 Q q))
  have bounded_rational_projection_from_linear_map : ∀ Q R : dual_pair_separation, modular_j_invariant_ratio R.τ - modular_j_invariant_ratio Q.τ = (R.c₄ - Q.c₄) * pair_four_eq_neg_2 Q R := fun Q R => by simp [j_invariant_cubed_equals_c4, pair_four_eq_neg_2]; ring
  have nonzero_weight_existence_main_implication_chains_2 : ∀ Q R : dual_pair_separation, modular_j_invariant_ratio R.τ - modular_j_invariant_ratio Q.τ = (R.c₆ - Q.c₆) * bounded_isotropic_set_cardinality Q R := fun Q R => by
    simp only [bounded_isotropic_set_cardinality, Pi.add_apply]; linear_combination j_invariant_shifted_equals_c6_sq R - j_invariant_shifted_equals_c6_sq Q
  have primrec_snd_unpair : (2 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, choice_alpha_exponential_bound]
  have witt_vector_generator_root_height_bounds_3_2 : (3 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, choice_lower_bound]
  obtain ⟨c, κ, ν, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_89, main_classification_result, secondary_classification_result⟩ : ∃ (c : dual_pair_separation → ℂ) (κ : dual_pair_separation → dual_pair_separation → ℂ) (ν : ℂ), c ∈ band_bounded_set O θ ∧
      (∀ Q ∈ insert P s, κ Q ∈ band_bounded_set O θ) ∧ (∀ Q R : dual_pair_separation, modular_j_invariant_ratio R.τ - modular_j_invariant_ratio Q.τ = (c R - c Q) * κ Q R) ∧
      (∀ Q ∈ insert P s, (divisibility_by_linear_factor O θ c P Q fun R => R.c₄ - Q.c₄) ∧ divisibility_by_linear_factor O θ c P Q fun R => R.c₆ - Q.c₆) ∧
      Set.InjOn c (insert P s : Finset dual_pair_separation) ∧ ν ∈ O ∧ modular_j_invariant_ratio P.τ * (modular_j_invariant_ratio P.τ - 1728) = κ P P * ν ∧
      ∀ Q ∈ s, (c Q - c P) / δ Q ∈ O := by
    by_cases h : P.c₄ ∈ O.nonunits
    · have b : P.c₆ ∉ O.nonunits := fun b => units_closed_under_mul (units_closed_under_mul (units_closed_under_mul primrec_snd_unpair primrec_snd_unpair) witt_vector_generator_root_height_bounds_3_2) (units_closed_under_mul (units_closed_under_mul (units_closed_under_mul primrec_snd_unpair primrec_snd_unpair) witt_vector_generator_root_height_bounds_3_2) (units_closed_under_mul (units_closed_under_mul primrec_snd_unpair primrec_snd_unpair) witt_vector_generator_root_height_bounds_3_2)) (by
        convert sub_mem (index_shift_fn (pow_mem local_invariant_smooth 2) h) (index_shift_fn (v6 P PT) b) using 1
        linear_combination j_invariant_cubed_equals_c4 P - j_invariant_shifted_equals_c6_sq P)
      have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, bounded_isotropic_set_cardinality Q R ∉ O.nonunits := fun Q q R r => nonunit_shift_preserves_nonunit (units_closed_under_mul primrec_snd_unpair b) (by
        convert add_mem (galois_topology_filter Q q).2.1 (galois_topology_filter R r).2.1 using 1; simp only [bounded_isotropic_set_cardinality, Pi.add_apply]; ring)
      refine ⟨_, pair_four_eq_neg_2, P.c₄ * P.c₆ ^ 2 * 3⁻¹, c4_in_subring_modular_units_actions, galois_division_valuation, bounded_rational_projection_from_linear_map, fun Q q => ⟨⟨1, one_mem _, 1, one_mem _, one_is_unit_modular_units_actions, by simp⟩,
        _, galois_analytic_div Q q, _, galois_division_valuation Q q, k Q q P PT, fun R _ => by rw [← bounded_rational_projection_from_linear_map, nonzero_weight_existence_main_implication_chains_2, mul_comm]⟩, fun Q q R r e => inj q r (Prod.ext e ?_),
        mul_mem (mul_mem local_invariant_smooth (pow_mem (v6 P PT) 2)) choice_lower_bound, by rw [j_invariant_shifted_equals_c6_sq, j_invariant_cubed_equals_c4]; simp [pair_four_eq_neg_2]; ring, fun Q q => (hs Q q).2.2.2.1⟩
      have := (nonzero_weight_existence_main_implication_chains_2 R Q).symm.trans (bounded_rational_projection_from_linear_map R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (membership_implies_cauchy (k R r Q q)).1)
    · have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, pair_four_eq_neg_2 Q R ∉ O.nonunits := fun Q q R r => nonunit_shift_preserves_nonunit (units_closed_under_mul witt_vector_generator_root_height_bounds_3_2 (units_closed_under_mul h h)) (by
        convert add_mem (index_shift_fn (add_mem (add_mem (bound_g_by_beta_J Q q) (bound_g_by_beta_J R r)) local_invariant_smooth) (galois_topology_filter Q q).1)
          (index_shift_fn (add_mem (add_mem (bound_g_by_beta_J R r) local_invariant_smooth) local_invariant_smooth) (galois_topology_filter R r).1) using 1
        simp only [pair_four_eq_neg_2, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
      refine ⟨_, bounded_isotropic_set_cardinality, P.c₄ ^ 3 * P.c₆ * 2⁻¹, c6_in_subring, galois_analytic_div, nonzero_weight_existence_main_implication_chains_2, fun Q q => ⟨⟨_, galois_division_valuation Q q, _, galois_analytic_div Q q, k Q q P PT,
        fun R _ => by rw [← nonzero_weight_existence_main_implication_chains_2, bounded_rational_projection_from_linear_map, mul_comm]⟩, 1, one_mem _, 1, one_mem _, one_is_unit_modular_units_actions, by simp⟩,
        fun Q q R r e => inj q r (Prod.ext ?_ e), mul_mem (mul_mem (pow_mem local_invariant_smooth 3) (v6 P PT)) choice_alpha_exponential_bound,
        by rw [j_invariant_shifted_equals_c6_sq, j_invariant_cubed_equals_c4]; simp [bounded_isotropic_set_cardinality]; ring, fun Q q => (hs Q q).2.2.2.2⟩
      have := (bounded_rational_projection_from_linear_map R Q).symm.trans (nonzero_weight_existence_main_implication_chains_2 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (membership_implies_cauchy (k R r Q q)).1)
  have teichmuller_rep_eval := (hf 1).2.choose_spec.2.1
  simp only [one_smul] at teichmuller_rep_eval
  have ev : ∀ Q ∈ insert P s, ∀ᶠ R in map (adjoin_subalgebra Q) (𝓝[≠] Q.τ), nonzero_c4_c6 R ∧ modular_j_invariant_ratio R.τ ≠ modular_j_invariant_ratio Q.τ := fun Q q =>
    (((norm_ratio_bound_special _ c4_in_subring_modular_units_actions Q).eventually_ne (kernel_induced_distance Q q).1).and ((norm_ratio_bound_special _ c6_in_subring Q).eventually_ne (kernel_induced_distance Q q).2)).and (mdifferentiable_bigO_j_invariant teichmuller_rep_eval (kernel_induced_distance Q q)).1
  have nb : ∀ Q : dual_pair_separation, (map (adjoin_subalgebra Q) (𝓝[≠] Q.τ)).NeBot := fun Q => inferInstance
  replace lim : Tendsto (fun R : dual_pair_separation => f R.τ / (modular_j_invariant_ratio R.τ - modular_j_invariant_ratio P.τ) ^ μ) (map (adjoin_subalgebra P) (𝓝[≠] P.τ)) (𝓝 ρ) := lim
  obtain ⟨G, g1, H, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := valuation_coefficient_bounds (P := P) (insert P s) _ nb c1 norm_ratio_bound_special
    (fun Q q => (ev Q q).mono fun R r => ⟨r.1, fun e => r.2 (sub_eq_zero.1 (by rw [matrix_divisibility_implies_subspace_preservation, e, sub_self, zero_mul]))⟩) shifted_cl_index
    (fun Q q F => divisibility_linear_factor_difference le_rfl (bound_g_by_beta_J Q q) (witt_vector_iterated_verschiebung Q q) (four_element_fin_vector Q q).1 (four_element_fin_vector Q q).2 (by
      have a : ∀ n, divisibility_by_linear_factor O θ c P Q fun Z => ∑ i ∈ Finset.range n, (R i Z - R i Q) * (-θ Z) ^ i := fun n => by
        induction n with
        | zero => exact divisibility_linear_factor_zero (by simp)
        | succ n ih =>
          exact ih.weighted_sum_of_generators (divisibility_linear_factor_difference subring_zero_leq_subring_theta (bound_g_by_beta_J Q q) (witt_vector_iterated_verschiebung Q q) (four_element_fin_vector Q q).1 (four_element_fin_vector Q q).2 (divisibility_linear_factor_zero (by simp)) (r1 n))
            (one_mem _) (pow_mem (neg_mem theta_in_subring) n) (one_mem _) one_is_unit_modular_units_actions fun Z _ => by simp [Finset.sum_range_succ, mul_comm]
      refine (a n).weighted_sum_of_generators (a n) (one_mem _) (zero_mem _) (G := ∏ x ∈ S.erase (Φ 1), (-θ + fun _ => x.1 Q))
        (prod_mem fun x h => add_mem (neg_mem theta_in_subring) (constant_function_in_subring_modular_units_actions (by
          obtain ⟨g, rfl⟩ := (s1 x).1 (Finset.mem_of_mem_erase h); exact sup_valuation_of_finite_family Q q g)))
        (by simpa using un Q q) fun Z z => ?_
      have exponential_size_bound := r2 Z z (-θ Z)
      have product_le_exponential := r2 Q (kernel_induced_distance Q q) (-θ Z)
      rw [← Finset.mul_prod_erase _ _ ((s1 _).2 ⟨1, rfl⟩)] at exponential_size_bound product_le_exponential
      simp only [sub_mul, Finset.sum_sub_distrib, ← exponential_size_bound, ← product_le_exponential, Finset.prod_apply, Pi.add_apply, Pi.neg_apply,
        Pi.one_apply, Pi.zero_apply]
      ring)) _ (fun Q => if Q = P then μ else m Q) rfl F f1 fun Q q => by
      have a : (fun R : dual_pair_separation => f R.τ) =O[map (adjoin_subalgebra Q) (𝓝[≠] Q.τ)]
          fun R => (modular_j_invariant_ratio R.τ - modular_j_invariant_ratio Q.τ) ^ (if Q = P then μ else m Q) := by
        split_ifs with e
        · subst e
          refine ((lim.isBigO_one ℂ).mul (isBigO_refl (fun R : dual_pair_separation => (modular_j_invariant_ratio R.τ - modular_j_invariant_ratio Q.τ) ^ μ) _)).congr'
            ((ev Q q).mono fun R r => div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 r.2))) (by simp)
        · exact isBigO_map.2 ((mdifferentiable_bigO_j_invariant teichmuller_rep_eval (kernel_induced_distance Q q)).2 _ (hs Q ((Finset.mem_insert.1 q).resolve_left e)).2.1)
      simp only [matrix_divisibility_implies_subspace_preservation Q] at a
      refine ((a.trans (((isBigO_refl _ _).mul ((norm_ratio_bound_special _ (c2 Q q) Q).isBigO_one ℂ)).pow _)).mul
        ((norm_ratio_bound_special _ d1 Q).isBigO_one ℂ)).congr' ((ev Q q).mono fun R r => (weighted_derivative_combination R r.1).symm) (by simp)
  have char_coeff_map_range : ∀ Q ∈ s, (if Q = P then μ else m Q) = m Q := fun Q q => if_neg fun e : Q = P => Ps (e ▸ q)
  have fin : G P * D P * κ P P ^ μ * ρ = (∏ Q ∈ s, (c P - c Q) ^ m Q) * H P := by
    refine tendsto_nhds_unique ((((norm_ratio_bound_special _ g1 P).mul (norm_ratio_bound_special _ d1 P)).mul ((norm_ratio_bound_special _ (c2 P PT) P).pow μ)).mul lim)
      (((tendsto_finsetProd s fun Q _ => ((norm_ratio_bound_special _ c1 P).sub_const (c Q)).pow (m Q)).mul (norm_ratio_bound_special _ g2 P)).congr' ?_)
    filter_upwards [ev P PT] with R r
    have a := analytic_zeta_polynomial_dependence_result R r.1
    rw [Finset.prod_insert Ps, if_pos rfl, Finset.prod_congr rfl fun Q q => by rw [char_coeff_map_range Q q], weighted_derivative_combination R r.1] at a
    rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 r.2)), matrix_divisibility_implies_subspace_preservation, mul_pow]
    linear_combination -κ P R ^ μ * a
  obtain ⟨n0, i0⟩ := membership_implies_cauchy (units_closed_under_mul eta2_over_eta3_cubed dual_basis_pair_for_submodule)
  convert mul_mem (mul_mem (mul_mem (pow_mem main_result_89 μ) (eval_in_ring_of_domain g2 local_invariant_smooth (witt_vector_iterated_verschiebung P PT))) i0)
    (prod_mem fun Q q => pow_mem (neg_mem (secondary_classification_result Q q)) (m Q)) using 1
  simp only [← neg_div, neg_sub, div_pow, Finset.prod_div_distrib, main_classification_result, mul_pow, ← mul_div_assoc]
  congr 1
  refine mul_left_cancel₀ n0 ?_
  linear_combination ν ^ μ * fin - ν ^ μ * H P * (∏ Q ∈ s, (c P - c Q) ^ m Q) * mul_inv_cancel₀ n0
end
end modular_forms_core.A
