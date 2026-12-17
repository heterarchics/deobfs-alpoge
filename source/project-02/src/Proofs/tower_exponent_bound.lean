import Proofs.hypothesis_implication_chain_2
import Proofs.poly_coefficient_norms

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure

private theorem tower_exponent_is_monotone : Monotone integral_covering_and_lifting.ex := fun a b h => by
  simp only [integral_covering_and_lifting.ex]
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (d y : ℕ) : y ≤ integral_covering_and_lifting.ex^[d] y := by
  induction d generalizing y with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih _)
    simp only [integral_covering_and_lifting.ex]
    calc y ≤ y + 2 := by omega
      _ = (y + 2) ^ 1 := (pow_one _).symm
      _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : integral_covering_and_lifting.ex^[i] b ≤ integral_covering_and_lifting.ex^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm i d, Function.iterate_add_apply]
  exact (tower_exponent_is_monotone.iterate i hb).trans (le_iterated_ex_hahn_series_coefficients_and_embeddings_3 d _)

private theorem bound_on_hahn_series_coefficients_and_embeddings (g n : ℕ) (hg : 0 < g) :
    (n + 1) * integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g ≤ iterated_exponential_bound_resolution_approximation_system g n ∧ 2 * integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g ≤ iterated_exponential_bound_resolution_approximation_system g n := by
  have hH : integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g ≤ integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting (g + n) := by
    simp only [integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting]
    exact iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 (iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 le_rfl (by omega)) (by omega)
  have hgn : g + n ≤ integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting (g + n) := by
    simp only [integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting]
    exact le_iterated_ex_hahn_series_coefficients_and_embeddings_3 _ _
  have hex : integral_covering_and_lifting.ex (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting (g + n)) ≤ iterated_exponential_bound_resolution_approximation_system g n := by
    simpa [iterated_exponential_bound_resolution_approximation_system] using iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 (i := 1) (j := 3) (by norm_num) (le_refl (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting (g + n)))
  have hsq : (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting (g + n) + 2) * (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting (g + n) + 2) ≤ integral_covering_and_lifting.ex (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting (g + n)) := by
    simp only [integral_covering_and_lifting.ex]
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)

theorem main_result_101 : implication_a_h_to_j := by
  intro main_hypothesis_bundle_assembled values g n N S co hg hS co_intertwining hrange
  classical
  let B := integral_covering_and_lifting.full_index_range g
  let b_index_pair : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k).1
  have common_ring_bound : Function.Injective b_index_pair := fun k k' h => B.equivFin.symm.injective (Subtype.ext h)
  have h_psi_bound : Set.range b_index_pair = B := by
    ext q
    constructor
    · rintro ⟨k, rfl⟩
      exact (B.equivFin.symm k).2
    · intro hq
      exact ⟨B.equivFin ⟨q, hq⟩, by simp [b_index_pair]⟩
  have opaque_X_property_from_group_data : ∀ q, q ∈ full_index_range g n → ∃ k, co k = q := fun q hq => by
    have : q ∈ Set.range co := by rw [hrange]; exact hq
    exact this
  have height_product_bound_height_invariance_and_dependence : ∀ k, co k ∈ full_index_range g n := fun k => by
    have : co k ∈ Set.range co := ⟨k, rfl⟩
    rw [hrange] at this
    exact this
  have hinl : ∀ k : Fin B.card, ∃ k', co k' = Sum.inl (b_index_pair k) := fun k =>
    opaque_X_property_from_group_data _ (by simp only [full_index_range, Finset.inl_mem_disjSum]; exact (B.equivFin.symm k).2)
  have hinr : ∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ≠ 0 → ∃ k, co k = Sum.inr (i, (j : ℕ)) :=
    fun i j hj => opaque_X_property_from_group_data _ (by simp [full_index_range]; omega)
  choose a ha using hinl
  let b : Fin n → Fin (4 * g + 2) → Option (Fin N) := fun i j =>
    if h : (j : ℕ) = 0 then none else some (Classical.choose (hinr i j h))
  have corollary_Q : ∀ i (j : Fin (4 * g + 2)), (j : ℕ) = 0 → b i j = none := fun i j h => by simp only [b, h, ↓reduceDIte]
  have hb1 : ∀ i (j : Fin (4 * g + 2)) (h : (j : ℕ) ≠ 0), ∃ k, b i j = some k ∧ co k = Sum.inr (i, (j : ℕ)) :=
    fun i j h => ⟨_, by simp only [b, h, ↓reduceDIte], Classical.choose_spec (hinr i j h)⟩
  obtain ⟨E₀, h_e0_exists, h_disjoint_surj_2⟩ := main_hypothesis_bundle_assembled.point g B.card S b_index_pair hg hS common_ring_bound h_psi_bound
  obtain ⟨E₁, values_existence, h_approx_condition⟩ := values g B.card S b_index_pair hg hS common_ring_bound h_psi_bound
  let σ : Fin n → Fin B.card ⊕ Fin (4 * g + 2) → MvPolynomial (Fin N) ℤ := fun i =>
    Sum.elim (fun k => X (a k)) fun j => (b i j).elim (C 1) X
  let G : Option (Fin n) × Fin (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g) → MvPolynomial (Fin N) ℤ := fun t =>
    t.1.elim (rename a (E₀ t.2)) fun i => aeval (σ i) (E₁ t.2)

  have approx_comap_prop : ∀ t, bounded_height_number_field_structure (2 * integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g) (G t) := by
    rintro ⟨_ | i, r⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_20, -⟩ :=
        bounded_poly_closure_properties_holds (Fin B.card) (Fin N) (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g) 0 (E₀ r) 0
      exact (bounded_poly_closure_properties_holds (Fin N) (Fin N) _ (2 * integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g) _ 0).1 (by omega) (h_aeval_eq_20 (h_e0_exists r) a)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_aeval_zero_24, -⟩ :=
        bounded_poly_closure_properties_holds (Fin B.card ⊕ Fin (4 * g + 2)) (Fin N) (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g) 1 (E₁ r) 0
      obtain ⟨-, -, hX, hC, -⟩ := bounded_poly_closure_properties_holds (Fin N) (Fin N) 1 1 0 0
      have hσ : ∀ v, bounded_height_number_field_structure 1 (σ i v) := by
        rintro (k | j)
        · exact hX _
        · simp only [σ, Sum.elim_inr]
          cases b i j with
          | none => exact hC 1 (by norm_num)
          | some k => exact hX k
      have := h_aeval_zero_24 (values_existence r) (σ i) hσ
      exact (bounded_poly_closure_properties_holds _ (Fin N) _ (2 * integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g) _ 0).1 (by omega) this
  have h_g_eq_2 : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L) (t : Option (Fin n) × Fin (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g)),
      aeval x (G t) = t.1.elim (aeval (x ∘ a) (E₀ t.2))
        fun i => aeval (Sum.elim (x ∘ a) fun j => (b i j).elim 1 x) (E₁ t.2) := by
    intro L _ _ x t
    rcases t with ⟨_ | i, r⟩
    · simp [G, aeval_rename]
    · simp only [G, Option.elim_some]
      rw [show aeval (σ i) (E₁ r) = bind₁ (σ i) (E₁ r) from rfl, aeval_bind₁]
      refine congrArg (fun f => aeval f (E₁ r)) (funext fun v => ?_)
      rcases v with k | j
      · simp [σ]
      · simp only [σ, Sum.elim_inr]
        cases b i j <;> simp
  have h_analytic_at_2 : ∀ (L : Type) [Field L] (M : extended_curve_data L g n) (x : Fin N → L), M.indicator_map ∘ co = x →
      x ∘ a = M.tostep_function_structure_matrix_step_filtration_foundations.pad_with_one b_index_pair := by
    intro L _ M x hx
    funext k
    rw [← hx]
    simp [extended_curve_data.indicator_map, integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.pad_with_one, ha]
  have eval_cons_eq_x : ∀ (L : Type) [Field L] (M : extended_curve_data L g n) (x : Fin N → L), M.indicator_map ∘ co = x → M.good_hypotheses →
      ∀ i (j : Fin (4 * g + 2)), M.val i j = (b i j).elim 1 x := by
    intro L _ M x hx hM i j
    by_cases hj : (j : ℕ) = 0
    · rw [corollary_Q i j hj, hj]
      exact (hM.2 i).1
    · obtain ⟨k, hk, h_pair_elim⟩ := hb1 i j hj
      rw [hk, ← hx]
      simp [extended_curve_data.indicator_map, h_pair_elim]
  have key : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
      (∀ t, aeval x (G t) = 0) ↔ ∃ M : extended_curve_data L g n, M.period_matrix_structure S ∧ M.indicator_map ∘ co = x := by
    intro L _ _ x
    simp only [h_g_eq_2]
    constructor
    · intro hx
      obtain ⟨C, hC, hc_quotient⟩ := (h_disjoint_surj_2 L (x ∘ a)).1 fun r => hx (none, r)
      have hp : ∀ i, ∃ p, is_cone_point C p ∧ ∀ j : Fin (4 * g + 2), p j = (b i j).elim 1 x := fun i =>
        (h_approx_condition L C _ hC).1 fun r => by rw [hc_quotient]; exact hx (some i, r)
      choose p hp h_selector_def using hp
      refine ⟨⟨C, p⟩, ⟨hC, hC.1, hp⟩, ?_⟩
      funext k
      have hk := height_product_bound_height_invariance_and_dependence k
      rcases h_pair_elim : co k with q | ⟨i, j⟩
      · rw [h_pair_elim] at hk
        simp only [full_index_range, Finset.inl_mem_disjSum] at hk
        have hq : b_index_pair (B.equivFin ⟨q, hk⟩) = q := by simp [b_index_pair]
        have hak : a (B.equivFin ⟨q, hk⟩) = k := co_intertwining (by rw [ha, hq, h_pair_elim])
        have := congrFun hc_quotient (B.equivFin ⟨q, hk⟩)
        simp only [Function.comp_apply, hak, integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.pad_with_one, hq] at this
        simp [extended_curve_data.indicator_map, h_pair_elim, this]
      · rw [h_pair_elim] at hk
        simp only [full_index_range, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hk
        have hj : ((⟨j, by omega⟩ : Fin (4 * g + 2)) : ℕ) ≠ 0 := by simp; omega
        obtain ⟨k', hk', h_cc_plus_one_le⟩ := hb1 i ⟨j, by omega⟩ hj
        have degree_le_2 : k' = k := co_intertwining (by rw [h_cc_plus_one_le, h_pair_elim])
        have := h_selector_def i ⟨j, by omega⟩
        rw [hk', degree_le_2] at this
        simp [extended_curve_data.indicator_map, h_pair_elim, this]
    · rintro ⟨M, hM, h_eval_eq_zero⟩ ⟨_ | i, r⟩
      · exact (h_disjoint_surj_2 L (x ∘ a)).2 ⟨M.tostep_function_structure_matrix_step_filtration_foundations, hM.1, (h_analytic_at_2 L M x h_eval_eq_zero).symm⟩ r
      · simp only [Option.elim_some]
        rw [h_analytic_at_2 L M x h_eval_eq_zero]
        exact (h_approx_condition L M.tostep_function_structure_matrix_step_filtration_foundations _ hM.1).2 ⟨M.val i, hM.2.2 i, eval_cons_eq_x L M x h_eval_eq_zero hM.2 i⟩ r
  let e := Fintype.equivFin (Option (Fin n) × Fin (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g))
  have hcard : Fintype.card (Option (Fin n) × Fin (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g)) ≤ iterated_exponential_bound_resolution_approximation_system g n := by
    simpa [Fintype.card_prod, Fintype.card_option] using (bound_on_hahn_series_coefficients_and_embeddings g n hg).1
  refine ⟨fun k => if h : (k : ℕ) < Fintype.card (Option (Fin n) × Fin (integral_covering_and_lifting.tower_exponential_bound_integral_covering_and_lifting g))
    then G (e.symm ⟨k, h⟩) else 0, fun k => ?_, fun L _ _ x => ?_⟩
  · dsimp only
    split_ifs
    · exact (bounded_poly_closure_properties_holds (Fin N) (Fin N) _ _ _ 0).1 (bound_on_hahn_series_coefficients_and_embeddings g n hg).2 (approx_comap_prop _)
    · exact (bounded_poly_closure_properties_holds (Fin N) (Fin N) (iterated_exponential_bound_resolution_approximation_system g n) 0 0 0).2.1
  · rw [← key L x]
    constructor
    · intro hx t
      have := hx ⟨e t, (e t).2.trans_le hcard⟩
      dsimp only at this
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact this
    · intro hx k
      dsimp only
      split_ifs
      · exact hx _
      · exact map_zero _

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
