module

public import Proofs.box_sum_elim_swap

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.box_sum_swap_and_le_bounds.le_invariance_and_distribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem le_invariant_under_equiv {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (e : Γ' ≃ Γ) (f : Δ' ≃ Δ) {act' : Γ' → Δ' → Γ'} {index_map_x : approximation_data_field_sieve_construction w Γ'} {y' : approximation_data_field_sieve_construction w Δ'}
    (hact : ∀ a d, e (act' a d) = act (e a) (f d))
    (hξ : ∀ A : product_finite_type → Γ', uniform_random_variable A → index_map_x.Y A = ξ.Y fun o => e (A o))
    (hy : ∀ X : product_finite_type → Δ', uniform_random_variable X → y'.Y X = y.Y fun o => f (X o)) : Le act' index_map_x y' δ := by
  have hbij : ∀ d, Function.Bijective fun a => act' a d := by
    intro d
    have h1 : (fun a => act' a d) = e.symm ∘ (fun b => act b (f d)) ∘ e := by
      funext a
      simp only [Function.comp_apply, ← hact, Equiv.symm_apply_apply]
    rw [h1]
    exact e.symm.bijective.comp ((h.1 (f d)).comp e.bijective)
  refine ⟨hbij, fun A X h_mul_le_16 => ?_⟩
  have threshold_bound_indexing_construction : uniform_random_variable fun o => (e (A o), f (X o)) :=
    spectral_character_approximation.matrix_word_data.composition_preserves_property_predicate_height_bounds (spectral_character_approximation.matrix_word_data.equiv_is_valid (e.prodCongr f)) _ h_mul_le_16
  let g : Γ' × Δ' → Γ' × Δ' := fun p => (act' p.1 p.2, p.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ hp
      simp only [g, Prod.mk.injEq] at hp
      obtain ⟨h1, rfl⟩ := hp
      rw [(hbij d).1 h1]
    · rintro ⟨b, d⟩
      obtain ⟨a, ha⟩ := (hbij d).2 b
      exact ⟨(a, d), by simp only [g, ha]⟩
  have hA : uniform_random_variable A := uniform_random_variable.fst_2 (E := A) (E' := X) h_mul_le_16
  have hX : uniform_random_variable X := uniform_random_variable.snd (E := A) (E' := X) h_mul_le_16
  have hg' : uniform_random_variable fun o => (act' (A o) (X o), X o) :=
    spectral_character_approximation.matrix_word_data.composition_preserves_property_predicate_height_bounds (spectral_character_approximation.matrix_word_data.equiv_is_valid (Equiv.ofBijective g hg)) _ h_mul_le_16
  have hA' : uniform_random_variable fun o => act' (A o) (X o) := uniform_random_variable.fst_2 (E := fun o => act' (A o) (X o)) (E' := X) hg'
  rw [hξ A hA, hξ _ hA', hy X hX]
  have h_sum_elim_eq : (fun o => e (act' (A o) (X o))) = fun o => act (e (A o)) (f (X o)) := funext fun o => hact _ _
  rw [h_sum_elim_eq]
  exact h.2 _ _ threshold_bound_indexing_construction

theorem le_implies_nonneg_delta {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] {act : Γ → Δ → Γ}
    {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) : 0 ≤ δ := by
  obtain ⟨E, J, -, hE, -⟩ := exists_power_r_divisors (Γ × Δ) ∅
  exact dist_nonneg.trans (h.2 (fun o => (E o).1) (fun o => (E o).2) hE)

theorem prod_distribution_reindex {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) {Γ : σ × Fin N → Type}
    [∀ k, Fintype (Γ k)] (F : ∀ k, approximation_data_field_sieve_construction w (Γ k)) (X : product_finite_type → ∀ k, Γ k) (hX : uniform_random_variable X) :
    (approximation_data_field_sieve_construction.iInf_mem_x fun l : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun i : σ => F (i, l)).Y (fun o l i => X o (i, l)) = (approximation_data_field_sieve_construction.iInf_mem_x F).Y X := by
  obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : σ × Fin N, is_nonpositive_on_special_set ((F k).Y fun ω => X ω k) ∧ stabilizer_of_coloring (fun ω => X ω k) ((F k).Y fun ω => X ω k) :=
    fun k => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((F k).mean _ (hU k)), (F k).fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hI hx
  have hp := hK.finset_sum_fubini hmem
  have hc := hK.sum_commute (s := Finset.univ) (t := Finset.univ)
    (u := fun (i : σ) (l : Fin N) => (F (i, l)).Y fun ω => X ω (i, l)) (fun i _ l _ => hmem (i, l))
  exact (hp.trans hc).symm

theorem sqrt_sum_simplified (σ : Type) [Fintype σ] (N : ℕ) (δ : ℝ) :
    Real.sqrt (∑ _l : Fin N, (δ * Real.sqrt (Fintype.card σ)) ^ 2) =
      |δ| * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (δ ^ 2 * (Fintype.card σ : ℝ)) = δ ^ 2 * ((Fintype.card σ * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq_eq_abs]

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.box_sum_swap_and_le_bounds.le_invariance_and_distribution

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.box_sum_swap_and_le_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_product_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem main_le_bound_pair {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → grid_function_type}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (group_span_via_action : sigma_sieve_data w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.field_sieve_data sc (Q k) (approx_bound_fn h η P k.1),
          Le zmod_sum_type_constructions.zmod_add_projection (approximation_data_field_sieve_construction.iInf_mem_x fun k => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
            (reindex_boxed_vector N (box_sum_elim_swap_map (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) group_span_via_action.st.y))
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, structure_with_cell_distance_bound w sc (2 ^ e₃) (approx_bound_fn h η P k.1), (∀ k, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ k)) →
        Le (shift_by_integer_map (zmod_sum_type_constructions.extend_by_zero_to_sum (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (reindex_boxed_vector N (box_sum_elim_swap_map (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) group_span_via_action.st.y)) (approximation_data_field_sieve_construction.iInf_mem_x fun k => (ζ k).toapproximation_data_field_sieve_construction)
          (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  classical
  let f : (∀ k : (σ ⊕ σ) × Fin N, ZMod (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) k.1)) ≃
      (Fin N → Box (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex))) :=
    { toFun := fun X l => box_sum_elim_swap_equiv (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (fun s => X (s, l))
      invFun := fun Y k => (box_sum_elim_swap_equiv (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)).symm (Y k.2) k.1
      left_inv := fun X => by funext k; simp only [Equiv.symm_apply_apply]
      right_inv := fun Y => by funext l; simp only [Equiv.apply_symm_apply] }
  have hbound : ∀ (δ' : ℝ), (N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ') →
      Real.sqrt (∑ _l : Fin N, (δ' * Real.sqrt (Fintype.card σ)) ^ 2) ≤
        δ' * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    intro δ' h_delta_prime_bound
    rw [le_invariance_and_distribution.sqrt_sum_simplified]
    rcases h_delta_prime_bound with h0 | h0 | h0
    · subst h0; simp
    · simp [Fintype.card_eq_zero]
    · rw [abs_of_nonneg h0]
  have p_j_eq_two_false : ∀ (δ' : ℝ), (∀ l : Fin N, Nonempty σ → 0 ≤ δ' * Real.sqrt (Fintype.card σ)) →
      N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ' := by
    intro δ' h
    by_cases hN : N = 0
    · exact Or.inl hN
    by_cases hσ : IsEmpty σ
    · exact Or.inr (Or.inl hσ)
    refine Or.inr (Or.inr ?_)
    have kernel_nonzero_2 : Nonempty σ := not_isEmpty_iff.mp hσ
    have h0 := h ⟨0, Nat.pos_of_ne_zero hN⟩ kernel_nonzero_2
    have hpos : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    by_contra hneg
    have hlt : δ' < 0 := lt_of_not_ge hneg
    nlinarith
  refine ⟨fun Q _ h_q_plus_one_bound card_lower_bound_5 J => ?_, fun ζ hζ => ?_⟩
  · have hl : ∀ l : Fin N, Le lift_right_injection (approximation_data_field_sieve_construction.iInf_mem_x fun i => (J (i, l)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) group_span_via_action.st.y
        (δ * Real.sqrt (Fintype.card σ)) := fun l =>
      group_span_via_action.phi_from_scaled (fun i => Q (i, l)) (fun i => h_q_plus_one_bound (i, l)) (fun i => card_lower_bound_5 (i, l)) (fun i => J (i, l))
    have hP := matrix_word_data.le_pi_root_sum_square hl
    let c : (∀ k : σ × Fin N, ZMod (Q k)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (Q (i, l))) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := le_invariance_and_distribution.le_invariant_under_equiv hP c f
      (act' := zmod_sum_type_constructions.zmod_add_projection) (index_map_x := approximation_data_field_sieve_construction.iInf_mem_x fun k => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (y' := reindex_boxed_vector N (box_sum_elim_swap_map (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) group_span_via_action.st.y))
      (fun a d => rfl)
      (fun A hA => (le_invariance_and_distribution.prod_distribution_reindex N (fun k => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) A hA).symm)
      (fun X _ => rfl)
    exact matrix_word_data.le_monotone_in_delta hT (hbound δ (p_j_eq_two_false δ fun l _ => le_invariance_and_distribution.le_implies_nonneg_delta (hl l)))
  · have hl : ∀ l : Fin N, Le lift_sum_injection group_span_via_action.st.y (approximation_data_field_sieve_construction.iInf_mem_x fun i => (ζ (i, l)).toapproximation_data_field_sieve_construction)
        (δ₁ * Real.sqrt (Fintype.card σ)) := fun l =>
      group_span_via_action.upper (fun i => ζ (i, l)) (fun i => hζ (i, l))
    have hP := matrix_word_data.le_pi_root_sum_square hl
    let c : (∀ k : σ × Fin N, ZMod (2 ^ e₃)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (2 ^ e₃)) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := le_invariance_and_distribution.le_invariant_under_equiv hP f c
      (act' := shift_by_integer_map (zmod_sum_type_constructions.extend_by_zero_to_sum (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
      (index_map_x := reindex_boxed_vector N (box_sum_elim_swap_map (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) group_span_via_action.st.y))
      (y' := approximation_data_field_sieve_construction.iInf_mem_x fun k => (ζ k).toapproximation_data_field_sieve_construction)
      (fun a d => by
        funext l s
        cases s with
        | inl i =>
          show a (Sum.inr i, l) + (((0 : ℤ)) : ZMod _) = a (Sum.inr i, l)
          rw [Int.cast_zero, add_zero]
        | inr i =>
          show a (Sum.inl i, l) + ((((d (i, l)).val : ℤ)) : ZMod _) = a (Sum.inl i, l) + ((d (i, l)).val : ZMod _)
          rw [Int.cast_natCast])
      (fun X _ => rfl)
      (fun X hX => (le_invariance_and_distribution.prod_distribution_reindex N (fun k => (ζ k).toapproximation_data_field_sieve_construction) X hX).symm)
    exact matrix_word_data.le_monotone_in_delta hT (hbound δ₁ (p_j_eq_two_false δ₁ fun l _ => le_invariance_and_distribution.le_implies_nonneg_delta (hl l)))

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.box_sum_swap_and_le_bounds
