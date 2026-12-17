module
public import Proofs.gauss_sum_digit_lifting
public import Proofs.product_approximation_density
public import Proofs.entropy_distance_bounds
public import Proofs.entropy_distance_bounds_3
public import Proofs.zmod_lift_injective

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime]

theorem nonempty_under_inj_on (W : alg_closure_zmod_p_probabilistic_independence_bounds p) {n : ℕ} {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)}
    (h_box_reduction : uniform_random_variable (shifted_pair convolution_arg_2 convolution_arg)) {ρ' : Type} [Fintype ρ'] [Nonempty ρ'] [DecidableEq ρ']
    (φ : ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ')
    {quadruple_with_auxiliary_type : Set ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant)))} (hφ : Set.InjOn φ quadruple_with_auxiliary_type)
    (hc : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))))
    (ℓ mirror_pair_fn : ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) → ℤ) (dec : ZMod (p ^ (n + 1)) × ρ' → ℤ)
    (h_frobenius_defect_eq : Function.Injective dec) (hℓ : ∀ x ∈ quadruple_with_auxiliary_type, ℓ x = dec ((φ x).1, (φ x).2.2.1))
    (h_mem_prime_factors : ∀ x ∈ quadruple_with_auxiliary_type, mirror_pair_fn x = dec ((φ x).1 + (p : ZMod (p ^ (n + 1))) * (((φ x).2.1.val : ℕ) : ZMod (p ^ (n + 1))),
      (φ x).2.2.2))
    (v : ℤ) {τ₀ : ℝ} (h_tau0_nonneg : 0 ≤ τ₀)
    (apply_extension : probability_x (fun o => (convolution_arg_2 o, convolution_arg o) ≠ ((((φ (coordinate_projection_probabilistic_independence_bounds I₀ o)).1.val : ℕ) : ZMod (p ^ n)) -
      (v : ZMod (p ^ n)) * (φ (coordinate_projection_probabilistic_independence_bounds I₀ o)).2.1, (φ (coordinate_projection_probabilistic_independence_bounds I₀ o)).2.1)) ≤ 2 * τ₀)
    (hτ : 4 * τ₀ + 2 * probability_x (fun o => coordinate_projection_probabilistic_independence_bounds I₀ o ∉ quadruple_with_auxiliary_type) ≤ 1) :
    Nonempty (lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ (fun o => ℓ (coordinate_projection_probabilistic_independence_bounds I₀ o)) (fun o => mirror_pair_fn (coordinate_projection_probabilistic_independence_bounds I₀ o))
      (2 * sqrt_three_tau_power_plus_tau_h (4 * τ₀ + 2 * probability_x (fun o => coordinate_projection_probabilistic_independence_bounds I₀ o ∉ quadruple_with_auxiliary_type))
        (Real.log (Fintype.card ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant)))) + 2))) := by
  classical
  have hpp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  haveI : Nonempty ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) := by
    refine Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hc)
  let G : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ') → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ' :=
    fun t => (lift_zmod_succ p n t.1.1 t.2.1, t.1.2, t.2.2.1, t.2.2.2)
  have hG : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, d, r, r'⟩ ⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩ h
      simp only [G, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have k := lift_zmod_succ_injective (p := p) (n := n)
        (show (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (x, d) =
          (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (x₂, d₂) from h1)
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      subst h2 h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  let gb_result := Equiv.ofBijective G hG
  obtain ⟨V, h_eval_2⟩ : ∃ V : product_finite_type → (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ'),
      V = fun o => gb_result.symm (φ (coordinate_projection_probabilistic_independence_bounds I₀ o)) := ⟨_, rfl⟩
  have g_not_in_ideal : ∀ o, G (V o) = φ (coordinate_projection_probabilistic_independence_bounds I₀ o) := by
    intro o
    rw [h_eval_2]
    exact Equiv.ofBijective_apply_symm_apply G hG _
  have hc' : Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) ≤
      Fintype.card ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) := by
    rw [Fintype.card_congr gb_result]
    exact hc
  have analyticity_hyp : ∀ A : Finset ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')),
      probability_x (fun o => V o ∈ A) ≤ A.card / Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) +
        probability_x (fun o => coordinate_projection_probabilistic_independence_bounds I₀ o ∉ quadruple_with_auxiliary_type) := by
    intro A
    rw [h_eval_2]
    exact injection_density_bound (indep_finset_family I₀) (fun x => gb_result.symm (φ x)) (gb_result.symm.injective.comp_injOn hφ) hc' A
  have loc_instance_2 : Loc V := by
    rw [h_eval_2]
    exact (independent_family_measure.reindex_is_local I₀).comp fun x => gb_result.symm (φ x)
  have proper_action : uniform_random_variable fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) :=
    independent_family_measure.indep_equiv_map h_box_reduction
      ⟨fun index_map_fin2_to_fin7 => (index_map_fin2_to_fin7.1 + (v : ZMod (p ^ n)) * index_map_fin2_to_fin7.2, index_map_fin2_to_fin7.2), fun index_map_fin2_to_fin7 => (index_map_fin2_to_fin7.1 - (v : ZMod (p ^ n)) * index_map_fin2_to_fin7.2, index_map_fin2_to_fin7.2),
        fun index_map_fin2_to_fin7 => by simp, fun index_map_fin2_to_fin7 => by simp⟩
  have h0 : probability_x (fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) ≠ (V o).1) ≤ 2 * τ₀ := by
    refine le_trans (modular_update_probability.entropy_monotone_in_event ?_) apply_extension
    intro o kernel_nonzero_2 heq
    apply kernel_nonzero_2
    rw [Prod.mk.injEq] at heq
    obtain ⟨ha, hb⟩ := heq
    have g1 : (φ (coordinate_projection_probabilistic_independence_bounds I₀ o)).1 = lift_zmod_succ p n (V o).1.1 (V o).2.1 := (congrArg Prod.fst (g_not_in_ideal o)).symm
    have g2 : (φ (coordinate_projection_probabilistic_independence_bounds I₀ o)).2.1 = (V o).1.2 := (congrArg (fun t => t.2.1) (g_not_in_ideal o)).symm
    refine Prod.ext ?_ ?_
    · show convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o = (V o).1.1
      rw [ha, hb, g1, lift_zmod_succ_reduce]
      ring
    · show convolution_arg o = (V o).1.2
      rw [hb, g2]
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, h_proper_analytic_11⟩ := product_approximation_split loc_instance_2 analyticity_hyp proper_action h0
  obtain ⟨e, he, h_level_bound_2⟩ := exists_independent_rename (ZMod p) one_point_weighted_sum_probabilistic_independence_bounds.1
  have l_pos_pow5 : uniform_random_variable (shifted_pair (shifted_pair (fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o)) Z) e) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨one_point_weighted_sum_probabilistic_independence_bounds, he, h_level_bound_2.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ' × ρ' :=
    fun t => (lift_zmod_succ p n t.1.1.1 t.1.2.1, lift_zmod_succ p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, r, r'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have ceiling_quotient_formula := lift_zmod_succ_injective (p := p) (n := n)
        (show (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (x, d) =
          (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (x₂, d₂) from h1)
      have degree_formula_local_embedding_approximation := lift_zmod_succ_injective (p := p) (n := n)
        (show (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (y, d') =
          (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at ceiling_quotient_formula degree_formula_local_embedding_approximation
      obtain ⟨rfl, rfl⟩ := ceiling_quotient_formula
      obtain ⟨rfl, rfl⟩ := degree_formula_local_embedding_approximation
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  have h_pow_le_pow_29 := independent_family_measure.indep_equiv_map l_pos_pow5 (Equiv.ofBijective F hF)
  have key : ∀ A : product_finite_type → Prop, (∀ o, (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) = (V o).1 → Z o = (V o).2 →
      coordinate_projection_probabilistic_independence_bounds I₀ o ∈ quadruple_with_auxiliary_type → ¬ A o) → probability_x A ≤ 4 * τ₀ + 2 * probability_x (fun o => coordinate_projection_probabilistic_independence_bounds I₀ o ∉ quadruple_with_auxiliary_type) := by
    intro A hA
    have s1 : probability_x A ≤ probability_x (fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) ≠ (V o).1) +
        probability_x (fun o => Z o ≠ (V o).2 ∨ coordinate_projection_probabilistic_independence_bounds I₀ o ∉ quadruple_with_auxiliary_type) := by
      refine modular_update_probability.measure_subadditivity_union ?_
      intro o h1 h2 h_is_open_2
      push_neg at h1 h2
      exact hA o h1 h2.1 h2.2 h_is_open_2
    have s2 : probability_x (fun o => Z o ≠ (V o).2 ∨ coordinate_projection_probabilistic_independence_bounds I₀ o ∉ quadruple_with_auxiliary_type) ≤
        probability_x (fun o => Z o ≠ (V o).2) + probability_x (fun o => coordinate_projection_probabilistic_independence_bounds I₀ o ∉ quadruple_with_auxiliary_type) := by
      refine modular_update_probability.measure_subadditivity_union ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    linarith
  have tuple_encode_imp : ∀ o, (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) = (V o).1 → Z o = (V o).2 →
      (lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1, convolution_arg o, (Z o).2.1, (Z o).2.2) =
        φ (coordinate_projection_probabilistic_independence_bounds I₀ o) := by
    intro o hA hB
    have hA1 : convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o = (V o).1.1 := congrArg Prod.fst hA
    have hA2 : convolution_arg o = (V o).1.2 := congrArg Prod.snd hA
    rw [hA1, hA2, hB]
    exact g_not_in_ideal o
  have hτ' : 0 ≤ 4 * τ₀ + 2 * probability_x (fun o => coordinate_projection_probabilistic_independence_bounds I₀ o ∉ quadruple_with_auxiliary_type) := by
    have := modular_update_probability.nonneg_modular_update_probability (fun o => coordinate_projection_probabilistic_independence_bounds I₀ o ∉ quadruple_with_auxiliary_type)
    linarith
  have nonvanishing_log_representation : ∀ k : ℕ, k ≤ Fintype.card ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) →
      Real.log k ≤ Real.log (Fintype.card ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant)))) + 2 := by
    intro k hk
    have k_nonneg : 0 ≤ Real.log (Fintype.card ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant)))) :=
      Real.log_natCast_nonneg _
    rcases Nat.eq_zero_or_pos k with rfl | transition_matrix_existence
    · simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have := Real.log_le_log (by exact_mod_cast transition_matrix_existence) (Nat.cast_le.mpr hk)
      linarith
  have r₀ : ρ' := Classical.arbitrary ρ'
  have card_ge_two : Fintype.card (ZMod (p ^ (n + 1)) × ρ') ≤
      Fintype.card ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) := by
    refine le_trans (Fintype.card_le_of_injective (fun a : ZMod (p ^ (n + 1)) × ρ' => (a.1, (0 : ZMod (p ^ n)),
      a.2, r₀)) ?_) hc
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.1
  have h_inv_mul : ∀ f : ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) → ℤ,
      Real.log (Finset.univ.image f).card ≤
        Real.log (Fintype.card ((m : I₀) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant)))) + 2 :=
    fun f => nonvanishing_log_representation _ (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  refine ⟨{
    ρ := ρ'
    E₁ := fun o => lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1
    E₂ := fun o => lift_zmod_succ p n (convolution_arg o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    unit_interval_measure := h_pow_le_pow_29
    lift_congruence := fun o => lift_zmod_succ_reduce _ _
    val_eq_mod := fun o => lift_zmod_succ_reduce _ _
    h_measurable_26 := fun o o' h => congrArg ℓ h
    coord_proj_measurable := fun o o' h => congrArg mirror_pair_fn h
    Z_satisfies_relation := ?_
    valuation_inequality_via_constant_substitution := ?_
    dist_bound_4 := ?_ }⟩
  · refine distance_bound_via_mutual_maps W (show Loc fun o => ℓ (coordinate_projection_probabilistic_independence_bounds I₀ o) from (independent_family_measure.reindex_is_local I₀).comp ℓ)
      (show Loc (shifted_pair (fun o => lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1) fun o => (Z o).2.1) from modular_update_probability.loc_pair_fst_snd l_pos_pow5.1 (modular_update_probability.loc_const ()) fun t _ => (lift_zmod_succ p n t.1.1.1 t.1.2.1, t.1.2.2.1))
      dec (Function.invFun dec) (Finset.univ.image ℓ) Finset.univ
      (fun o => Finset.mem_image_of_mem ℓ (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (h_inv_mul ℓ) (nonvanishing_log_representation _ (by rw [Finset.card_univ]; exact card_ge_two))
    · intro o hA hB hG kernel_nonzero_2
      apply kernel_nonzero_2
      rw [hℓ _ hG, ← tuple_encode_imp o hA hB]
    · intro o hA hB hG kernel_nonzero_2
      apply kernel_nonzero_2
      have h1 : ℓ (coordinate_projection_probabilistic_independence_bounds I₀ o) = dec (lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1, (Z o).2.1) := by
        rw [hℓ _ hG, ← tuple_encode_imp o hA hB]
      show _ = Function.invFun dec (ℓ (coordinate_projection_probabilistic_independence_bounds I₀ o))
      rw [h1, Function.leftInverse_invFun h_frobenius_defect_eq]
  · refine distance_bound_via_mutual_maps W (show Loc fun o => mirror_pair_fn (coordinate_projection_probabilistic_independence_bounds I₀ o) from (independent_family_measure.reindex_is_local I₀).comp mirror_pair_fn)
      (show Loc (shifted_pair (fun o => lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * lift_zmod_succ p n (convolution_arg o) (e o)) fun o => (Z o).2.2) from modular_update_probability.loc_pair_fst_snd l_pos_pow5.1 (modular_update_probability.loc_const ()) fun t _ => (lift_zmod_succ p n t.1.1.1 t.1.2.1 +
        (p : ZMod (p ^ (n + 1))) * lift_zmod_succ p n t.1.1.2 t.2, t.1.2.2.2))
      dec (Function.invFun dec) (Finset.univ.image mirror_pair_fn) Finset.univ
      (fun o => Finset.mem_image_of_mem mirror_pair_fn (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (h_inv_mul mirror_pair_fn) (nonvanishing_log_representation _ (by rw [Finset.card_univ]; exact card_ge_two))
    all_goals
      intro o hA hB hG
      have hm : (p : ZMod (p ^ (n + 1))) * lift_zmod_succ p n (convolution_arg o) (e o) =
          (p : ZMod (p ^ (n + 1))) * (((convolution_arg o).val : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [mul_lift_eq_cast (Y := ((convolution_arg o).val : ℤ)) (by simp)]
        push_cast
        ring
      have h1 : mirror_pair_fn (coordinate_projection_probabilistic_independence_bounds I₀ o) = dec (lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1 +
          (p : ZMod (p ^ (n + 1))) * lift_zmod_succ p n (convolution_arg o) (e o), (Z o).2.2) := by
        rw [h_mem_prime_factors _ hG, ← tuple_encode_imp o hA hB, hm]
      intro kernel_nonzero_2
      apply kernel_nonzero_2
    · exact h1
    · show _ = Function.invFun dec (mirror_pair_fn (coordinate_projection_probabilistic_independence_bounds I₀ o))
      rw [h1, Function.leftInverse_invFun h_frobenius_defect_eq]
  · refine distance_bound_via_mutual_maps W (independent_family_measure.reindex_is_local I₀)
      (show Loc fun o => (lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1, convolution_arg o, (Z o).2.1, (Z o).2.2) from
        modular_update_probability.loc_pair_fst_snd l_pos_pow5.1 h_box_reduction.1 fun t e' => (lift_zmod_succ p n t.1.1.1 t.1.2.1, e'.2, t.1.2.2.1, t.1.2.2.2))
      (Function.invFunOn φ quadruple_with_auxiliary_type) φ Finset.univ Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (nonvanishing_log_representation _ (by rw [Finset.card_univ])) (nonvanishing_log_representation _ (by rw [Finset.card_univ]; exact hc))
    · intro o hA hB hG kernel_nonzero_2
      apply kernel_nonzero_2
      have hx := tuple_encode_imp o hA hB
      show _ = Function.invFunOn φ quadruple_with_auxiliary_type
        (lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1, convolution_arg o, (Z o).2.1, (Z o).2.2)
      rw [hx]
      exact (hφ.leftInvOn_invFunOn hG).symm
    · intro o hA hB hG kernel_nonzero_2
      exact kernel_nonzero_2 (tuple_encode_imp o hA hB)

end additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition
