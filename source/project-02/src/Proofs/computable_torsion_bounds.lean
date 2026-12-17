import Proofs.effective_height_bound
import Proofs.modular_form_convolution
import Proofs.matrix_quadratic_forms_2
import Proofs.block_diagonal_decomposition
import Proofs.theta_function_lattice

section

open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open Finset multivariable_power_series_bounds

private theorem computable_double_sum_over_range {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g =>
    ((List.range (t + 1)).map (f g)).sum).sum from
    computable_function_closure_alt.computable_list_sum_computable_function_closure_alt (computable_function_closure_alt.computable_list_map_computable_function_closure_alt (by
      fun_prop) (computable_function_closure_alt.computable_list_sum_computable_function_closure_alt (computable_function_closure_alt.computable_list_map_computable_function_closure_alt (by
        fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computable_e_and_C_implies_two_properties (he : Computable e) (hC : Computable₂ C) :
    Computable (auxiliary_double_sum_factorial_def e) ∧ Computable (double_sum_exponential_bound e C) := by
  obtain ⟨N, hN, denominator_bound_bound_expression_positivity⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * def_factorial_power_bound x.1 :=
    ⟨_, by unfold def_factorial_power_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, finset_product_norm_ratio⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = factorial_bound_gkn x.1 x.2 (N x) :=
    ⟨_, by unfold factorial_bound_gkn; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = degree_bound_formula_matrix_quadratic_forms_4 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold degree_bound_formula_matrix_quadratic_forms_4 tower_exponent_bound_matrix_quadratic_forms; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, e_image_finset⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = polynomial_n_r_bound (n x) :=
    ⟨_, by unfold polynomial_n_r_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, matrix_dim⟩ :
    ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = effective_bound_composition e (n x) (s x * d x + 1) :=
    ⟨_, (schmidt_evertse_ferretti_toolkit.computable_bound_preservation he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, exists_derivative_operator⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      computable_function_closure_alt.computable_list_sum_computable_function_closure_alt (computable_function_closure_alt.computable_list_map_computable_function_closure_alt
        (computable_function_closure_alt.computable_list_range_computable_function_closure_alt hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, embed_torsion⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = auxiliary_nat_function_g_N_def x.1 (N x) :=
    ⟨_, Computable₂.comp (f := auxiliary_nat_function_g_N_def) (auxiliary_height_coefficient_computable.comp computable_bound_preservation) .fst hN,
      fun _ => rfl⟩
  refine ⟨computable_function_closure_alt.computable_mul_computable_function_closure_alt (.const 2) (computable_function_closure_alt.computable_factorial_computable_function_closure_alt
    (computable_double_sum_over_range ?_)), computable_double_sum_over_range ?_⟩
  · simp only [← denominator_bound_bound_expression_positivity, ← finset_product_norm_ratio, ← en, scaled_degree_expression, ← e_image_finset, ← matrix_dim]
    fun_prop
  · simp only [← denominator_bound_bound_expression_positivity, ← finset_product_norm_ratio, ← en, composite_degree_bound_matrix_quadratic_forms, degree_bound_formula_matrix_quadratic_forms_2, ← e_image_finset, ← matrix_dim, ← exists_derivative_operator, ← embed_torsion]
    fun_prop

attribute [local irreducible] Computable auxiliary_double_sum_factorial_def double_sum_exponential_bound in
theorem computable2_of_e_and_C (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (iterated_pair_second_component e C) := by
  obtain ⟨hr, hB⟩ := computable_e_and_C_implies_two_properties he hC
  have hz : Computable auxiliary_nat_function_t_def := by
    unfold auxiliary_nat_function_t_def tower_exponent_bound_matrix_quadratic_forms
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := computable_function_closure_alt.computable_fst_computable_function_closure_alt .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := computable_function_closure_alt.computable_add_computable_function_closure_alt .fst k
  have a := computable_function_closure_alt.computable_factorial_computable_function_closure_alt (hz.comp (computable_function_closure_alt.computable_add_computable_function_closure_alt t
    (hr.comp t)))
  have p := computable_function_closure_alt.computable_pow_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt a k) .fst
  have step : Computable fun G => ((blowup_square_main_step e C G)^[G + 1] (1, 1)).2 :=
    computable_function_closure_alt.computable_snd_computable_function_closure_alt (computable_function_closure_alt.computable_iterate_computable_function_closure_alt (h := blowup_square_main_step e C)
    ((computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt k k) a).pair
      (computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_snd_computable_function_closure_alt .snd)
      (computable_function_closure_alt.computable_add_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt (hB.comp t)
      (computable_function_closure_alt.computable_mul_computable_function_closure_alt p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * auxiliary_factorial_power (x.1 + x.2)) (by
    unfold auxiliary_factorial_power; fun_prop)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module

theorem bounded_torsion_points_existence {t : ℕ} {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] (A : proper_integral_group_obj K)
    (ht : topological_krull_dim A + finrank ℚ K ≤ t) :
      ∃ (Γ : _) (X : abelian_scheme_data (8 * topological_krull_dim A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ auxiliary_factorial_power t ∧
        {P : admissible_prime_spectrum A | IsOfFinAddOrder P ∧ ∀ s : intermediate_field_degree_as_set_function K,
          s • P = P}.encard ≤ X.greedy_fix.encard := by
  have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : alg_closure_Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨_, _, X, π, k⟩ :=
    hensel_lift_transcendence.existence_of_shimura_datum (g := topological_krull_dim A) (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := existence_of_matrix_and_maps_matrix_quadratic_forms (n := Fin (8 * topological_krull_dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, -⟩ :=
    discriminant_bound_number_field.root_of_unity_field_extension (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, complex_exponential_factor, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have z_sub_x_ne_zero : (8 : ℕ) ≠ 0 := by norm_num
  have fin := torsion_kernel_finite torsion_surjective_and_cardinality
    (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) z_sub_x_ne_zero
  obtain ⟨L, _, le₂, neg_log_V2_weight, fix⟩ := discriminant_bound_number_field.galois_fixed_field_existence_discriminant_bound_number_field
    ((DistribMulAction.toAddMonoidEnd (field_fixing_subgroup K) (height_one_spectrum_adic (hensel_lift_transcendence.extract_abelian_variety_from_morphism A))).comp
      (restrict_embedding_to_smaller_subalgebra le₁)) fin
    ((torsion_surjective_and_cardinality _ (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) _ z_sub_x_ne_zero).2.le.trans
      (Nat.pow_le_pow_right z_sub_x_ne_zero.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((finite_set_stabilizer fin).imp fun S k γ => k (restrict_embedding_to_smaller_subalgebra le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.make_instance (le₁.trans le₂) fun γ => lift _ ⟨(fix (restrict_embedding_to_smaller_subalgebra le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, energy_vector, morphism_evaluation_at_points⟩ := lattice_existence_matrix_quadratic_forms Y
  choose! a ha using k.surjective_cover
  refine ⟨_, Z, index_bounds.1, index_bounds.2.trans (neg_log_V2_weight.trans (Nat.mul_le_mul_left _ (neg_log_V1_weight.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => morphism_evaluation_at_points _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, energy_vector, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Finset multivariable_power_series_bounds

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def main_growth_claim_statement : Prop :=
  ∀ e C, elimination_height_bounds.growth_valuation_discriminant_bounds e C → ∀ g d, bounded_torsion_points_matrix_quadratic_forms_3 g d (iterated_pair_second_component e C g d)

end matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

theorem abelian_scheme_data.factorial_torsion_annihilation {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)}
    (X : abelian_scheme_data g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.denominator_clearing_pair_valuation_construction r) :
    ∃ p, X.special_projection_data p (auxiliary_nat_function_t_def t).factorial ∧
      ∀ y ∈ X.greedy_fix, ∃ a, (auxiliary_nat_function_t_def t).factorial • y = (p a : rational_pair_type (Fin g)) := by
  unfold auxiliary_nat_function_t_def
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.complex_modular_form_annihilator (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.complex_modular_form_annihilator (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.complex_modular_form_annihilator (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := final_conclusion_matrix_quadratic_forms_3 g (2 * (r * k)) X.Ω H
    {G | periodic_function_structure _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.symmetric_implies
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y =>
      ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ :=
          ((X.lattice_function_even_multiple hF).loc_scale r₀).exists_spectral_decomp X.symmetric_implies (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha =>
          mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show tower_exponent_bound_matrix_quadratic_forms g (2 * (r * k)) ^ 2 ≤
      tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold tower_exponent_bound_matrix_quadratic_forms
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (tower_exponent_bound_matrix_quadratic_forms t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.kernel_subgroup_of_action) : a ∈ X.modular_form_annihilator_subgroup (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.modular_form_annihilator_subgroup (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.modular_form_annihilator_subgroup (r ^ 2)) :
    ∃ l, (c : ℝ) • (cast_rat_to_real_pair a - e (cast_rat_to_real_pair a)) = (k : ℝ) • cast_integer_to_real_pair l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.embedding_mem_annihilator_iff.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, lattice_map_smul_gaussian_sum_identities, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := rational_lift_of_real_linear_map (e := e) fun l => by
    obtain ⟨a, ha⟩ := surjectivity_onto_positive_definite (embedding_satisfies_condition l)
    obtain ⟨l', hl'⟩ :=
      index (period (X.exponent a (lattice_membership_via_embedding.2 ⟨l, ha⟩)))
    rw [show cast_rat_to_real_pair (k • a) = k • cast_rat_to_real_pair a from map_nsmul rational_to_complex_embedding_matrix_quadratic_forms k a, ha,
      ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities,
      ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.modular_form_annihilator_subgroup (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := surjectivity_onto_positive_definite (embedding_satisfies_condition l)
    convert X.exponent b (lattice_membership_via_embedding.2 ⟨l, hb⟩) using 1
    refine embedding_injective_gaussian_sum_identities_2 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul rational_to_complex_embedding_matrix_quadratic_forms c _).trans (((congrArg _ (map_sub rational_to_complex_embedding_matrix_quadratic_forms _ _)).trans hl).trans
      (map_nsmul rational_to_complex_embedding_matrix_quadratic_forms k b).symm)
  replace range (a) : p a ∈ X.modular_form_annihilator_subgroup (r ^ 2) := by
    rw [← X.embedding_mem_annihilator_iff, ← mem, hp, ← map_smul]
    exact range _
  have sym_via_eval (a b : rational_pair_type (Fin g)) :
    symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair a) (cast_rat_to_real_pair b) = rational_symplectic_form a b := by
      simp [symplectic_form_gaussian_sum_identities, rational_symplectic_form, cast_rat_to_real_pair, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by
    rw [hp, hA], fun a b => ?_, fun a => embedding_injective_gaussian_sum_identities_2 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← sym_via_eval, ← sym_via_eval, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => analytic_vanishing_implies_zero X.symmetric_implies hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b,
      .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2
      (index (X.action_preserves_annihilator r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end matrix_quadratic_forms

end
