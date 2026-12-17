import Proofs.integer_matrix_mod_equivalence

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace poly_q

theorem lie_subalgebra_equal_if_same_rank {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : 𝔩 = 𝔪 :=
  LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le (S₁ := 𝔩.toSubmodule) (S₂ := 𝔪.toSubmodule) h r)
theorem lie_subalgebra_rank_monotone {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ 𝔪 :=
  Submodule.finrank_mono (s := 𝔩.toSubmodule) (t := 𝔪.toSubmodule) h
theorem lie_ideal_kernel_subset {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (τ : triplet_structure g) : shifted_set 𝔩 τ ⊆ shifted_set 𝔪 τ :=
  fun _ a => ⟨a.1, Submodule.span_mono (Set.image_mono h) a.2⟩
theorem exists_scalar_multiple_condition (c0 : eigenvalue_bound_set) {ρ : ℂ ≃+* ℂ} {a b : triplet_structure g} {u : ℕ → matrix_over g ℤ} (m : is_Galois_equivariant_pair ρ a b u) :
    ∀ N, 0 < N → ∃ v, approx_mod_integer N (u N * v) 1 :=
  let ⟨u', _, h⟩ := (c0 g ρ a b u m).1
  fun N hN => ⟨u' N, (h N hN).2.1⟩
theorem lie_algebra_finrank_le (c0 : eigenvalue_bound_set) (abs_le_one_cases : ring_hom_commutes) {ρ : ℂ ≃+* ℂ} {a b : triplet_structure g} {u : ℕ → matrix_over g ℤ} (m : is_Galois_equivariant_pair ρ a b u)
    {𝔩 coset_elem : Lie g} (c : perm_agreeing_below u coset_elem 𝔩) : Module.finrank ℚ coset_elem ≤ Module.finrank ℚ 𝔩 :=
  (abs_le_one_cases g u m.galois_equivariant_pair_implies_approx_sequence (exists_scalar_multiple_condition c0 m) coset_elem.toSubmodule 𝔩.toSubmodule c).1
theorem divisibility_transfer_along_sequence {ρ : ℂ ≃+* ℂ} {a b x y : triplet_structure g} {u v : ℕ → matrix_over g ℤ} (m : is_Galois_equivariant_pair ρ a b u) (mv : is_Galois_equivariant_pair ρ x y v)
    {N N' : ℕ} (h0 : 0 < N') (d : N ∣ N') (c : approx_mod_integer N' (v N') (u N')) : approx_mod_integer N (v N) (u N) :=
  mod_equiv_trans (mv.galois_equivariant_pair_implies_approx_sequence N N' h0 d) (mod_equiv_trans (rel_dvd_of_dvd d c) (mod_equiv_symm (m.galois_equivariant_pair_implies_approx_sequence N N' h0 d)))

theorem joint_condition_transfer (h2 : symplectic_action_axiom) (h_sub_ne_zero : galois_gl_finite_fiber) (eval_sum_result : field_descent_valuation) (h12 : axiom_equivariance) (derive_transcendence_axioms_from_chain : axiom_compact_finiteness) {𝔩 𝔪 : Lie g} {τ x : triplet_structure g}
    {Γ : Subgroup (multiplicative_submultiplicative g)} (ht : stewart_theorem_identity 𝔩 τ) (hm : compatible_tau_lie 𝔪 x) (s : shifted_set 𝔩 τ ⊆ jet_universe_contains_special_set Γ (shifted_set 𝔪 x))
    (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : ∃ γ ∈ Γ, compatible_data (omega_is_good γ.1) 𝔪 𝔩 ∧
      multiplicative_action_instance γ.1 '' shifted_set 𝔪 x = shifted_set 𝔩 τ ∧ Module.finrank ℚ 𝔩 = Module.finrank ℚ 𝔪 := by
  obtain ⟨γ, hγ, h⟩ := ((derive_transcendence_axioms_from_chain g 𝔪 x hm).2 Γ).2 𝔩 τ ht.1 s
  obtain ⟨h_move_result, c, r', h'⟩ := move h2 h12 γ 𝔪
  obtain ⟨n, -, e, -⟩ := h' x hm.1
  rw [e] at h
  have : 𝔩 = h_move_result := lie_subalgebra_equal_if_same_rank (((eval_sum_result g 𝔩 τ).2 ht).2.2 h_move_result _ (n hm) h) (r'.le.trans r)
  subst this
  exact ⟨γ, hγ, c, e.trans ((h_sub_ne_zero g 𝔩 _ (n hm)).2.1 τ (h (h_sub_ne_zero g 𝔩 τ ht.1).1)).2.1.symm, r'⟩

theorem main_classification_result (h2 : symplectic_action_axiom) (h_sub_ne_zero : galois_gl_finite_fiber) (eval_sum_result : field_descent_valuation) (h12 : axiom_equivariance) (derive_transcendence_axioms_from_chain : axiom_compact_finiteness) (alg : primality_on_support) (c0 : eigenvalue_bound_set) (c1 : zero_sum_existence) (abs_le_one_cases : ring_hom_commutes)
    (main_result_step_three : m_def_11) (main_result_final : functor_preserves_tg) (tr : F.lie_algebra_padic_definitions) : monomial_decomposition := by
  intro g M σ τ τ' u 𝔩 iterated_power_tower_bounded_height_finiteness partial_sum_mul_element mk ht
  obtain ⟨𝒯, l⟩ := iterated_power_tower_bounded_height_finiteness.2 M iterated_power_tower_bounded_height_finiteness.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := iterated_power_tower_bounded_height_finiteness.1; positivity
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have fl : flip (transfer_relation_at_N σ.symm u' (2 * M ^ 2)) = transfer_relation_at_N σ u (2 * M ^ 2) := by
    funext a b; exact propext ((hu' _ p0).2.2 a b).symm
  obtain ⟨subalgebra_normalizer, x₁, y₁, u₁, t₁, -, m₁, k₁, s₁⟩ := main_result_final g M σ.symm τ' τ u' 𝔩 τ iterated_power_tower_bounded_height_finiteness partial_sum_mul_element mk' ht
  obtain ⟨h_main_5, x₂, y₂, sum_problem_instance_parameters, t₂, -, m₂, k₂, s₂⟩ := main_result_final g M σ τ τ' u subalgebra_normalizer x₁ iterated_power_tower_bounded_height_finiteness partial_sum_mul_element mk t₁
  rw [fl] at s₁
  have co := tr _ _ _ _ (c1 g σ τ τ' u M _ mk p0 dvd_rfl)
  have one_point_weighted_sum_probabilistic_independence_bounds := (alg g M 𝒯 l).1 𝔩 τ ht.1
  have finite_reindex_prop := (alg g M 𝒯 l).1 subalgebra_normalizer x₁ t₁.1
  have s₀ : jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set 𝔩 τ) ⊆ F.g_S_bound (flip (transfer_relation_at_N σ u (2 * M ^ 2))) (jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set subalgebra_normalizer x₁)) := by
    intro p hp
    rw [← (co.2 _ one_point_weighted_sum_probabilistic_independence_bounds.1.1).2.2.1] at hp
    obtain ⟨q, hq, r⟩ := hp
    exact ⟨q, s₁ hq, r⟩
  have r₁ := lie_algebra_finrank_le c0 abs_le_one_cases m₁ k₁
  have r₂ := lie_algebra_finrank_le c0 abs_le_one_cases m₂ k₂
  obtain ⟨γ, hγ, -, e, r⟩ := joint_condition_transfer h2 h_sub_ne_zero eval_sum_result h12 derive_transcendence_axioms_from_chain ht t₂.1 (((subset_of_saturation h2 _ _).trans s₀).trans s₂) (r₂.trans r₁)
  rw [← orbit_closure_translation_invariant h2 hγ (cone_in_domain h_main_5 x₂), e] at s₂
  have ch := ((tr _ _ _ _ co.1).2 _ finite_reindex_prop.1.1).2.2.2.2
  rw [← Set.Subset.antisymm s₀ s₂] at ch
  have em : product_height subalgebra_normalizer x₁ = product_height 𝔩 τ := by
    rw [← one_point_weighted_sum_probabilistic_independence_bounds.2, ← finite_reindex_prop.2]; exact congrArg sSup ch.symm
  obtain ⟨δ, -, hδ, exists_subalgebra_with_measure_equality⟩ := main_result_step_three g M σ τ τ' u subalgebra_normalizer x₁ (shifted_set 𝔩 τ) iterated_power_tower_bounded_height_finiteness mk t₁.1 (h_sub_ne_zero g 𝔩 τ ht.1).1
    (fun M' a b => let ⟨hl_bound, l'⟩ := iterated_power_tower_bounded_height_finiteness.2 M' a b; (alg g M' hl_bound l').2 𝔩 τ ht.1)
    fun p hp => s₀ (subset_of_saturation h2 _ _ hp)
  obtain ⟨coset_elem, -, r', h'⟩ := move h2 h12 δ subalgebra_normalizer
  obtain ⟨-, t, e', d⟩ := h' x₁ t₁.1.1
  rw [e'] at hδ exists_subalgebra_with_measure_equality
  obtain ⟨-, e₂, d₂⟩ := (h_sub_ne_zero g coset_elem _ (t t₁).1).2.1 τ' hδ
  exact ⟨coset_elem, ((eval_sum_result g coset_elem _).2 (t t₁)).1 τ' hδ, by omega, by omega, e₂ ▸ exists_subalgebra_with_measure_equality⟩

theorem secondary_classification_result (h2 : symplectic_action_axiom) (h_sub_ne_zero : galois_gl_finite_fiber) (eval_sum_result : field_descent_valuation) (h12 : axiom_equivariance) (derive_transcendence_axioms_from_chain : axiom_compact_finiteness) (c0 : eigenvalue_bound_set) (c2 : main_rank_bound) (abs_le_one_cases : ring_hom_commutes) (main_result_final : functor_preserves_tg) :
    mv_poly_subst_adjoin := by
  intro g M σ τ τ' u 𝔩 coset_elem iterated_power_tower_bounded_height_finiteness partial_sum_mul_element mk ht ht' rk exists_subalgebra_with_measure_equality
  have p0 : 0 < 2 * M ^ 2 := by have := iterated_power_tower_bounded_height_finiteness.1; positivity
  have hX' := cone_in_domain coset_elem τ'
  constructor
  · obtain ⟨𝔪, x'', x, sum_problem_instance_parameters, t₂, gen, m₂, k₂, s₂⟩ := main_result_final g M σ τ τ' u coset_elem τ' iterated_power_tower_bounded_height_finiteness partial_sum_mul_element mk ht'
    obtain ⟨γ, -, matrix_conjugate, e, -⟩ := joint_condition_transfer h2 h_sub_ne_zero eval_sum_result h12 derive_transcendence_axioms_from_chain ht t₂.1 (Γ := lift_matrix_invariance g M)
      (fun p hp => let ⟨q, hq, r⟩ := exists_subalgebra_with_measure_equality _ p0 p hp; s₂ ⟨q, subset_of_saturation h2 _ _ hq, r⟩)
      ((lie_algebra_finrank_le c0 abs_le_one_cases m₂ k₂).trans rk.le)
    intro N hN A hA
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := exists_subalgebra_with_measure_equality N hN (multiplicative_action_instance γ.1 x'') (e ▸ ⟨x'', (h_sub_ne_zero g 𝔪 x'' t₂.1).1, rfl⟩)
    obtain ⟨β, rfl, cβ⟩ := (c0 g σ x'' x sum_problem_instance_parameters m₂).2 γ q u₁ m₁
    have tuple_x := (c2 g coset_elem τ' β ht' (gen.2 β hq)).1
    have eA : γ.1 * ((γ⁻¹).1 * A * γ.1) * (γ⁻¹).1 = A := by
      rw [← mul_assoc, ← mul_assoc, unit_mul_inv, one_mul, mul_assoc, unit_mul_inv, mul_one]
    obtain ⟨B, hB, inverse_jacobian_column⟩ := k₂ N hN ((γ⁻¹).1 * A * γ.1) ((matrix_conjugate _).2 (by
      rw [norm_inv_unit, ← int_to_rat_mul, ← int_to_rat_mul, eA]; exact hA))
    refine ⟨β.1 * B * (β⁻¹).1, ?_, ?_⟩
    · have := (tuple_x _).1 hB
      rwa [norm_inv_unit, ← int_to_rat_mul, ← int_to_rat_mul] at this
    · have e1 := equiv_mod_iff_map_eq.1 c₁
      have e2 := equiv_mod_iff_map_eq.1 (cβ N hN)
      have g_inverse_lipschitz := equiv_mod_iff_map_eq.1 inverse_jacobian_column
      have eventually_property_c_at_top := congrArg (gamma_existence_2 N) (unit_mul_inv γ)
      have bounded_height_and_index_main_implication := congrArg (gamma_existence_2 N) (unit_inv_mul β)
      have nonzero_weight_existence_main_implication_chains_2 := congrArg (gamma_existence_2 N) eA
      rw [equiv_mod_iff_map_eq]
      simp only [map_mul, map_one] at *
      rw [e1] at e2
      generalize gamma_existence_2 N (γ⁻¹).1 * gamma_existence_2 N A * gamma_existence_2 N γ.1 = A' at *
      calc gamma_existence_2 N (u N) * gamma_existence_2 N A = gamma_existence_2 N (u N) * gamma_existence_2 N γ.1 * A' * gamma_existence_2 N (γ⁻¹).1 := by
            rw [← nonzero_weight_existence_main_implication_chains_2]; simp only [mul_assoc]
        _ = gamma_existence_2 N β.1 * (gamma_existence_2 N (sum_problem_instance_parameters N) * A') * gamma_existence_2 N (γ⁻¹).1 := by rw [e2]; simp only [mul_assoc]
        _ = gamma_existence_2 N β.1 * gamma_existence_2 N B * (gamma_existence_2 N (β⁻¹).1 * gamma_existence_2 N β.1) * gamma_existence_2 N (sum_problem_instance_parameters N) * gamma_existence_2 N (γ⁻¹).1 := by
            rw [g_inverse_lipschitz, bounded_height_and_index_main_implication]; simp only [mul_assoc, one_mul, mul_one]
        _ = gamma_existence_2 N β.1 * gamma_existence_2 N B * gamma_existence_2 N (β⁻¹).1 * (gamma_existence_2 N β.1 * gamma_existence_2 N (sum_problem_instance_parameters N)) * gamma_existence_2 N (γ⁻¹).1 := by
            simp only [mul_assoc]
        _ = _ := by rw [← e2]; simp only [mul_assoc, eventually_property_c_at_top, mul_one]
  · intro τ₁ h₁
    obtain ⟨q₀, -, u₀, m₀, -⟩ := exists_subalgebra_with_measure_equality 1 one_pos τ₁ h₁
    obtain ⟨Y, -, h⟩ := integer_weight_existence ((derive_transcendence_axioms_from_chain g coset_elem τ' ht'.1).1 {q₀} (Set.singleton_subset_iff.2 m₀.tgt) isCompact_singleton)
      (fun Y n => ∃ β : multiplicative_submultiplicative g, multiplicative_action_instance (β⁻¹).1 '' shifted_set coset_elem τ' = Y ∧ ∃ q ∈ shifted_set coset_elem τ', ∃ v, is_Galois_equivariant_pair σ τ₁ q v ∧
        (∀ K, 0 < K → approx_mod_integer K (v K) (β.1 * u₀ K)) ∧ approx_mod_integer n (v n) (u n))
      (fun Y n n' a b ⟨β, e, q, hq, v, mv, c, d⟩ => ⟨β, e, q, hq, v, mv, c, divisibility_transfer_along_sequence mk mv a b d⟩)
      (fun n hn => by
        obtain ⟨q, hq, v, mv, c⟩ := exists_subalgebra_with_measure_equality n hn τ₁ h₁
        obtain ⟨β, e, cβ⟩ := (c0 g σ τ₁ q₀ u₀ m₀).2 1 q v (by rwa [gl_rep_one h2])
        refine ⟨_, ⟨⟨β⁻¹, rfl⟩, q₀, ⟨q, hq, by rw [e, action_inv_left h2 _ m₀.tgt]⟩, rfl⟩, β, rfl, q, hq, v, mv,
          fun K hK => ?_, c⟩
        have := cβ K hK
        rwa [show v K * (1 : multiplicative_submultiplicative g).1 = v K from mul_one _] at this)
    obtain ⟨β, e, q, hq, v, mv, c, d⟩ := h 4 (by norm_num)
    refine ⟨q, hq, v, mv, fun N hN => ?_⟩
    have pow_four_le_two_pow : 0 < 4 * N := by omega
    obtain ⟨β', e', q', -, v', h_exists_32, c', d'⟩ := h (4 * N) pow_four_le_two_pow
    have key : ∀ K, 0 < K → K ∣ 4 * N → approx_mod_integer K (v K) ((β * β'⁻¹).1 * u K) := fun K hK hd => by
      refine mod_equiv_trans (c K hK) ?_
      have := matrix_congruence_mul_transitivity (mod_equiv_refl K (β * β'⁻¹).1) (mod_equiv_trans (mod_equiv_symm (c' K hK)) (divisibility_transfer_along_sequence mk h_exists_32 pow_four_le_two_pow hd d'))
      rwa [← mul_assoc, show (β * β'⁻¹).1 * β'.1 = β.1 from congrArg Subtype.val (inv_mul_cancel_right β β')] at this
    refine ⟨β * β'⁻¹, ?_, ?_, key N hN (Dvd.intro_left 4 rfl)⟩
    · obtain ⟨w, hw⟩ := exists_scalar_multiple_condition c0 mk 4 (by norm_num)
      have a := matrix_congruence_mul_transitivity (mod_equiv_trans (mod_equiv_symm d) (key 4 (by norm_num) (Dvd.intro N rfl))) (mod_equiv_refl 4 w)
      have b := matrix_congruence_mul_transitivity (mod_equiv_refl 4 (β * β'⁻¹).1) hw
      rw [mul_one, ← mul_assoc] at b
      exact mod_equiv_trans (mod_equiv_symm b) (mod_equiv_trans (mod_equiv_symm a) hw)
    · have := inverse_image_symmetry h2 hX' e
      rw [inv_inv] at this
      rw [action_image_mul h2 _ _ hX', e', this]

theorem conj : main_theorem_chain_matrix_quadratic_form_bounds := by
  intro lv partial_sum_mul_element h4 h_sub_ne_zero eval_sum_result hd_one_one h_pow_le_4 pow_k_eq_16 c0 abs_le_one_cases main_classification_result secondary_classification_result combined_symplectic_specialization_result g
  obtain ⟨M₀, p₀, l₀⟩ := lv g
  obtain ⟨M₁, p₁, l₁⟩ := partial_sum_mul_element g
  have iterated_power_tower_bounded_height_finiteness : filtration_factorization_data g (M₀ * M₁) := ⟨Nat.mul_pos p₀ p₁, fun M' a b => l₀ M' a ((Dvd.intro M₁ rfl).trans b)⟩
  have h_nonvanish_subset : nonvanishing_function_on_subset g (M₀ * M₁) := l₁ _ iterated_power_tower_bounded_height_finiteness.1 (Dvd.intro_left M₀ rfl)
  have adm : ∀ τ ∈ symm_implies g, good_sequence_properties (minimal_sub_object τ) τ := fun τ h => ((h4 g).2.2.2.2 τ h).1
  have unit_factor_two : ∀ σ (τ τ' : triplet_structure g) u, is_Galois_equivariant_pair σ τ τ' u → ∃ w_lie_elem lie_coset_exist 𝔥 : Lie g, compatible_tau_lie w_lie_elem τ ∧ shifted_set w_lie_elem τ = shifted_set (minimal_sub_object τ) τ ∧
      stewart_theorem_identity lie_coset_exist τ' ∧ perm_agreeing_below u w_lie_elem lie_coset_exist ∧ good_sequence_properties 𝔥 τ' ∧ shifted_set lie_coset_exist τ' ⊆ shifted_set 𝔥 τ' ∧ product_height 𝔥 τ' ≤ sd τ := by
    intro σ τ τ' u mk
    obtain ⟨n, good_dim, -⟩ := (hd_one_one g τ).2.1 _ (adm τ mk.src)
    obtain ⟨w_lie_elem, -, t, e, -⟩ := (eval_sum_result g _ τ).1 n
    obtain ⟨lie_coset_exist, t', r, d, exists_subalgebra_with_measure_equality⟩ := main_classification_result g _ σ τ τ' u w_lie_elem iterated_power_tower_bounded_height_finiteness h_nonvanish_subset mk t
    obtain ⟨x, hx, cm⟩ := Set.Nonempty.of_closure ⟨τ, h_pow_le_4 g _ τ (adm τ mk.src)⟩
    obtain ⟨x', hx', v, mv, -⟩ := exists_subalgebra_with_measure_equality 1 one_pos x (by rw [e, ← good_dim]; exact hx)
    obtain ⟨n', e', d'⟩ := (h_sub_ne_zero g lie_coset_exist τ' t'.1).2.1 x' hx'
    obtain ⟨𝔥, a, s, -, d''⟩ := (hd_one_one g x').2.2.1 lie_coset_exist n'
    obtain ⟨lie_subalgebra_construction, exists_valuation_ratio_hom, -, recursive_sequence_def, -⟩ := (hd_one_one g x').2.1 𝔥 a
    rw [e'] at s
    have mem := s (h_sub_ne_zero g lie_coset_exist τ' t'.1).1
    obtain ⟨-, e₂, d₂⟩ := (h_sub_ne_zero g 𝔥 x' lie_subalgebra_construction).2.1 τ' (exists_valuation_ratio_hom ▸ mem)
    have z := (pow_k_eq_16 g).2 x' (combined_symplectic_specialization_result g σ x x' v mv cm)
    have le : product_height w_lie_elem τ ≤ sd τ := (((h_sub_ne_zero g w_lie_elem τ t.1).2.2.2.1 _ n).2 e.subset).1
    exact ⟨w_lie_elem, lie_coset_exist, 𝔥, t.1, e, t', (secondary_classification_result g _ σ τ τ' u w_lie_elem lie_coset_exist iterated_power_tower_bounded_height_finiteness h_nonvanish_subset mk t t' r exists_subalgebra_with_measure_equality).1, (recursive_sequence_def τ').1 mem,
      by rw [e₂, ← exists_valuation_ratio_hom]; exact s, by omega⟩
  have le : ∀ σ (τ τ' : triplet_structure g) u, is_Galois_equivariant_pair σ τ τ' u → sd τ' ≤ sd τ := fun σ τ τ' u mk =>
    let ⟨_, _, 𝔥, _, _, _, _, a, _, d⟩ := unit_factor_two σ τ τ' u mk
    ((hd_one_one g τ').2.1 𝔥 a).2.2.2.2.1.trans d
  intro σ τ τ' u mk
  obtain ⟨u', mk', -⟩ := (c0 g σ τ τ' u mk).1
  have twisted_eval_hom : sd τ' = sd τ := le_antisymm (le _ _ _ _ mk) (le _ _ _ _ mk')
  refine ⟨twisted_eval_hom, fun 𝔩 t => ?_⟩
  obtain ⟨coset_elem, t', r, d, exists_subalgebra_with_measure_equality⟩ := main_classification_result g _ σ τ τ' u 𝔩 iterated_power_tower_bounded_height_finiteness h_nonvanish_subset mk t
  obtain ⟨k, last⟩ := secondary_classification_result g _ σ τ τ' u 𝔩 coset_elem iterated_power_tower_bounded_height_finiteness h_nonvanish_subset mk t t' r exists_subalgebra_with_measure_equality
  refine ⟨coset_elem, t', k, r, d, fun hl => ?_, last⟩
  obtain ⟨w_lie_elem, lie_coset_exist, 𝔥, n₀, e₀, t₀, k₀, a, s, exists_valuation_ratio_hom⟩ := unit_factor_two σ τ τ' u mk
  have n' := ((hd_one_one g τ').2.1 _ (adm τ' mk.tgt)).1
  have e₁ : shifted_set (minimal_sub_object τ') τ' = shifted_set 𝔥 τ' :=
    (((h_sub_ne_zero g _ τ' n').2.2.2.1 𝔥 ((hd_one_one g τ').2.1 𝔥 a).1).2
      (lie_ideal_kernel_subset (((h4 g).2.2.2.2 τ' mk.tgt).2 𝔥 a.2.2) τ')).2 (exists_valuation_ratio_hom.trans twisted_eval_hom.ge)
  have l1 : lie_coset_exist ≤ minimal_sub_object τ' := ((eval_sum_result g lie_coset_exist τ').2 t₀).2.2 _ τ' n' (e₁ ▸ s)
  have choice_q_H_pi_bound : 𝔩 ≤ w_lie_elem := ((eval_sum_result g 𝔩 τ).2 t).2.2 _ τ n₀ (e₀ ▸ lie_ideal_kernel_subset hl τ)
  have k₁ : perm_agreeing_below u 𝔩 (coset_elem ⊓ lie_coset_exist : Lie g) :=
    (abs_le_one_cases g u mk.galois_equivariant_pair_implies_approx_sequence (exists_scalar_multiple_condition c0 mk) 𝔩.toSubmodule coset_elem.toSubmodule k).2.1 lie_coset_exist.toSubmodule
      fun N hN A hA => k₀ N hN A (choice_q_H_pi_bound hA)
  have := lie_subalgebra_equal_if_same_rank (inf_le_left : coset_elem ⊓ lie_coset_exist ≤ coset_elem) (r.le.trans (lie_algebra_finrank_le c0 abs_le_one_cases mk k₁))
  exact this ▸ inf_le_right.trans l1

end poly_q
end matrix_quadratic_form_bounds
