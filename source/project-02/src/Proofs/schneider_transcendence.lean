import Proofs.schneider_transcendence_height
import Proofs.wronskian_valuation_divisibility
import Proofs.valuation_adjoin_membership
import Proofs.integral_via_valuation_subrings

namespace bounded_height_framework.schneider_transcendence_height.derivation_adjoin_transcendence

open bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties integral_element_derivations

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem derivation_agrees_on_adjoin {p : ℕ} (τ : Fin p → K) (D D' : Derivation k K K)
    (h : ∀ i, D (τ i) = D' (τ i)) {y : K} (hy : y ∈ IntermediateField.adjoin k (Set.range τ)) : D y = D' y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]

theorem algebraically_independent_adjoin_is_transcendence_basis {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent k τ) :
    IsTranscendenceBasis k fun i =>
      (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := by
  set E := IntermediateField.adjoin k (Set.range τ)
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have ind : AlgebraicIndependent k τ' := AlgebraicIndependent.of_comp E.val hτ
  refine ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun y => ?_⟩
  obtain ⟨y, hy⟩ := y
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact isAlgebraic_algebraMap (⟨τ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range τ'))
  | algebraMap x => exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (Set.range τ')) x)
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ h => exact h.inv
  | mul x y _ _ hx hy => exact hx.mul hy

theorem derivation_on_transcendence_basis_gives_independence (h_val_bound_23 : ax_schneider_transcendence) (h_eval_eq_15 : weight_bounded_pointwise_existence) [CharZero k] {Y : auxiliary_polynomial_system_height_bound_transcendence k K}
    (Δ : delta_structure Y) {p m : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (hF : Δ.delta_solution_property m τ f) :
    AlgebraicIndependent k τ ∧ ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := by
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : omega_tprod k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, omega_tprod k m τ (f i.succ) = g i • omega_tprod k m τ (f 0) := hgf
  set W : tensor_exterior_power k K p m := PiTensorProduct.tprod K fun _ => kaehler_differential_wedge k p τ with hW
  have house_pow_le_pow_house : ∀ y, omega_tprod k m τ y = y • W := fun _ => rfl
  have h_w_nonneg : W ≠ 0 := fun h => h0 (by rw [house_pow_le_pow_house, h, smul_zero])
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := fun h => h0 (by rw [house_pow_le_pow_house, h, zero_smul])
  have bilinear_form_sub_left : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [house_pow_le_pow_house, house_pow_le_pow_house, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right h_w_nonneg)
  have h_g_ratio : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [bilinear_form_sub_left i, mul_div_cancel_right₀ _ rational_in_zmultiples_implies_zero]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := integral_element_via_valuation_subrings_integral_element_derivations (⊥ : IntermediateField k K) (f i) fun O hO =>
        valuation_membership_from_delta_condition Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [h_g_ratio]
      exact div_mem (implies_hecke_eigenvec_and_sl2_triple_3 _) (implies_hecke_eigenvec_and_sl2_triple_3 _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (h_eval_eq_15 k K p).1 τ fun h => h_w_nonneg ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  exact ⟨hτ, fun i => integral_element_via_valuation_subrings_integral_element_derivations _ (f i) fun O hO =>
    valuation_membership_algebraically_independent h_val_bound_23 h_eval_eq_15 Δ τ hτ (f i) O
      (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
      (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))⟩

end bounded_height_framework.schneider_transcendence_height.derivation_adjoin_transcendence

namespace bounded_height_framework.schneider_transcendence_height

open bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties derivation_transcendence_basis_extension derivation_adjoin_transcendence

theorem namespace_schneider_transcendence_height : implication_chain_1_schneider_transcendence_height := by
  intro h_val_bound_23 h_eval_eq_15 k K _ _ _ _ Y Δ p m τ f last_component_3
  classical
  obtain ⟨hτ, hf⟩ := derivation_on_transcendence_basis_gives_independence h_val_bound_23 h_eval_eq_15 Δ τ f last_component_3
  set E := IntermediateField.adjoin k (Set.range τ) with h_e_def_2
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hτ' : IsTranscendenceBasis k τ' := algebraically_independent_adjoin_is_transcendence_basis τ hτ
  obtain ⟨-, D₀, -, h_eventually_2, -, -⟩ := h_val_bound_23 k K ⊤ E p τ' ∅ (fun _ => ValuationSubring.mem_top _) hτ'
  have dual_basis_prop_2 : ∀ a i, D₀ a (τ i) = if a = i then 1 else 0 := h_eventually_2
  refine ⟨hτ, hf, D₀, dual_basis_prop_2, fun O h_valuation_le_one => ?_⟩
  choose t c z approximation_step_frobenius_approximation_convergence almost_every hc heq using fun i => last_component_3.2.2 i O h_valuation_le_one
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin p => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  obtain ⟨u, D, u_exists_x, h_dual_deriv_2, j_squared_eq_neg_one, left_kernel_of_one_minus_eps⟩ := h_val_bound_23 k K O E p τ' T h_valuation_le_one hτ'
  have delta_kronecker : ∀ a i, D a (τ i) = if a = i then 1 else 0 := h_dual_deriv_2
  have det_bounds_eq : wit_jacobian_determinant D₀ u = wit_jacobian_determinant D u := by
    unfold wit_jacobian_determinant
    congr 1
    ext a i
    simp only [Matrix.of_apply]
    rw [derivation_agrees_on_adjoin τ (D₀ a) (D a) (fun i => by rw [dual_basis_prop_2, delta_kronecker]) (u_exists_x i)]
  set J := wit_jacobian_determinant D u with def_j_eq
  have h_adjoin_le_4 : ∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) := fun i =>
    IntermediateField.adjoin.mono k _ _ Set.subset_union_left (u_exists_x i)
  obtain ⟨-, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_eval_eq_15 k K p
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := homogeneous_form_eval_diophantine_approximation_main_2 m D
  have hf' : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (wit_jacobian_determinant D (z i a e) / J) := fun i => by
    rw [wronskian_expansion_coefficient D ev homogeneous_form_eval_diophantine_approximation_main_2 τ delta_kronecker (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
  have h_index_set_def : O.valuation J ≠ 0 := (map_ne_zero _).2 j_squared_eq_neg_one
  have coordinate_satisfies_H : ∀ i a e j, O.valuation (z i a e j) ^ (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := almost_every i a e j
    cases hl : approximation_step_frobenius_approximation_convergence i a e j with
    | none => simp
    | some pair_element =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (valuation_subring_bound_derivation_transcendence_basis_extension Δ O h_valuation_le_one h) _
      · simp [hw]
  have integral_valued_implies_bounded_denominator : ∀ i a e, O.valuation (wit_jacobian_determinant D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_index_set_def)]
    exact (left_kernel_of_one_minus_eps _ fun j => hT i a e j).1
  have h_prod_bound_2 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight) *
      O.valuation (wit_jacobian_determinant D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => coordinate_satisfies_H i a e j) (pow_le_one' (integral_valued_implies_bounded_denominator i a e) _)
  refine ⟨u, ?_⟩
  rw [det_bounds_eq]
  by_cases hunit : ∀ i, O.valuation (u i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := inverse_bounded O Δ.system_positive_at_index c z (fun i a e j => (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight)
      (fun i a e => wit_jacobian_determinant D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using h_prod_bound_2 i a e⟩
    refine ⟨1, h_adjoin_le_4, j_squared_eq_neg_one, one_ne_zero, fun i => ?_, Or.inl ⟨hunit, rfl⟩⟩
    rw [hf']
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u i₀ ≠ 0 := fun h0 => j_squared_eq_neg_one (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, h_x0_ne_zero, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u i₀, hu0, hlt⟩
      · refine ⟨(u i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let good_function_structure_probabilistic_independence_bounds : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.dominates_at_j O j x ∧ y = x ^ Δ.weight j)
    have height_bound_bilinear : ∀ i a e, ∃ y, good_function_structure_probabilistic_independence_bounds y ∧ (∏ j, O.valuation (z i a e j) ^ (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight) *
        O.valuation (wit_jacobian_determinant D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := almost_every i a e j
        cases hl : approximation_step_frobenius_approximation_convergence i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some pair_element =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight pair_element, ⟨x, hx1, Or.inr ⟨pair_element, hx, rfl⟩⟩, by simpa [hw] using h_prod_bound_2 i a e⟩
          replace hj := lt_of_le_of_ne (valuation_subring_bound_derivation_transcendence_basis_extension Δ O h_valuation_le_one hlj) hj
          refine ⟨z i a e j ^ Δ.weight pair_element, ⟨z i a e j, hj, Or.inr ⟨pair_element, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (approximation_step_frobenius_approximation_convergence i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (integral_valued_implies_bounded_denominator i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact product_le_each_factor_in_ordered_group _ (fun j' => coordinate_satisfies_H i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight pair_element) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (wit_jacobian_determinant D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_index_set_def)]
          exact (left_kernel_of_one_minus_eps _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(wit_jacobian_determinant D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, h_y_property_3, hy0, hy⟩ := inverse_bounded O Δ.system_positive_at_index c z (fun i a e j => (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight)
      (fun i a e => wit_jacobian_determinant D (z i a e) / J) hc good_function_structure_probabilistic_independence_bounds (x₀ ^ Δ.level) (pow_ne_zero _ h_x0_ne_zero)
      ⟨x₀, hx₀, Or.inl rfl⟩ height_bound_bilinear
    refine ⟨y, h_adjoin_le_4, j_squared_eq_neg_one, hy0, fun i => ?_, Or.inr h_y_property_3⟩
    rw [hf']
    exact hy i

end bounded_height_framework.schneider_transcendence_height
