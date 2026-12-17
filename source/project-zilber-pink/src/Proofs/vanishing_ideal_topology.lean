import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.F
open MvPolynomial

variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem mem_ideal_iff_eval_normalized {c₀ : κ} {W : Set A} {P : MvPolynomial κ ℂ} :
    P ∈ affine_substitution θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (proportional_entries_from θ c₀ τ) P = 0 := by
  simp only [affine_substitution, mem_vanishingIdeal_iff, Set.forall_mem_image, Set.mem_ofPred_eq, aeval_eq_eval,
    and_imp]

private theorem vanishing_ideal_anti_monotone {c₀ : κ} {W W' : Set A} (h : W ⊆ W') : affine_substitution θ c₀ W' ≤ affine_substitution θ c₀ W :=
  vanishingIdeal_anti_mono (Set.image_mono fun _ hτ => ⟨h hτ.1, hτ.2⟩)

private theorem ideal_containment_reverses_solution_set {P P' : Ideal (MvPolynomial κ ℂ)} (h : P ≤ P') : integer_bounded_by_99 X θ P' ⊆ integer_bounded_by_99 X θ P :=
  fun _ hτ => ⟨hτ.1, fun Q hQ k hk => hτ.2 Q (h hQ) k hk⟩

private theorem variable_nonmembership_in_vanishing_ideal {c₀ c₁ : κ} {W : Set A} :
    MvPolynomial.X c₁ ∉ affine_substitution θ c₀ W ↔ ∃ τ ∈ W, θ τ c₀ ≠ 0 ∧ θ τ c₁ ≠ 0 := by
  rw [mem_ideal_iff_eval_normalized]
  push Not
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  simp only [eval_X, proportional_entries_from]
  exact ⟨fun ⟨h0, h1⟩ => ⟨h0, (div_ne_zero_iff.1 h1).1⟩, fun ⟨h0, h1⟩ => ⟨h0, div_ne_zero h1 h0⟩⟩

private theorem function_family_support_subset {𝓕 : Set (A → ℂ)} {W : Set A} (h : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) :
    W ⊆ X := by
  obtain ⟨T, -, h⟩ := h.1
  exact h ▸ fun _ hτ => hτ.1

private theorem zero_set_is_closed (c : κ) : ring_like_structure_on_relation X (theta_specialization θ) {τ ∈ X | θ τ c = 0} := by
  refine ⟨{fun τ => θ τ c}, ?_, ?_⟩
  · rintro f rfl
    exact ⟨1, MvPolynomial.X c, isHomogeneous_X ℂ c, fun _ => Set.mem_univ _, by funext τ; simp⟩
  · ext τ
    simp

private theorem nonvanishing_intersection {W : Set A} (hW : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) {c₀ c₁ : κ}
    (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0) (h₁ : ∃ τ ∈ W, θ τ c₁ ≠ 0) :
    ∃ τ ∈ W, θ τ c₀ ≠ 0 ∧ θ τ c₁ ≠ 0 := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  rcases hW.2.2 _ _ (zero_set_is_closed c₀) (zero_set_is_closed c₁) (fun τ hτ => by
      by_cases h : θ τ c₀ = 0
      · exact Or.inl ⟨function_family_support_subset hW hτ, h⟩
      · exact Or.inr ⟨function_family_support_subset hW hτ, kernel_nonzero τ hτ h⟩) with h | h
  · obtain ⟨τ, hτ, h0⟩ := h₀
    exact h0 (h hτ).2
  · obtain ⟨τ, hτ, h1⟩ := h₁
    exact h1 (h hτ).2

private theorem euclidean_realization_existence (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) {W : Set A} (hW : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) :
    ∃ c, ∃ τ ∈ W, θ τ c ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (function_family_support_subset hW hτ))
  exact ⟨c, τ, hτ, hc⟩

private theorem closed_set_vanishing_ideal_galois {Y : Set A} (hY : ring_like_structure_on_relation X (theta_specialization θ) Y) :
    integer_bounded_by_99 X θ (vanishingIdeal ℂ (θ '' Y)) = Y := by
  obtain ⟨S, hS, rfl⟩ := hY
  ext τ
  refine ⟨fun ⟨hX, h⟩ => ⟨hX, fun f hf => ?_⟩, fun hτ => ⟨hτ.1, fun Q hQ k _ => ?_⟩⟩
  · obtain ⟨k, P, hP, -, rfl⟩ := hS hf
    refine h P (mem_vanishingIdeal_iff.2 ?_) k hP
    rintro _ ⟨σ, hσ, rfl⟩
    simpa using hσ.2 _ hf
  · simpa using mem_vanishingIdeal_iff.1 hQ (θ τ) ⟨τ, hτ, rfl⟩

private theorem chain_length_bound [Fintype κ] (hK1 : adjoin_range_T) (hK2 : subharmonic_constancy) (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) {W : Set A}
    (hW : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) {n : ℕ} {c : Fin (n + 1) → Set A} (hc : StrictMono c)
    (hci : ∀ i, is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (c i) ∧ c i ⊆ W) {c₁ : κ} (h0 : ∃ τ ∈ c 0, θ τ c₁ ≠ 0) :
    n ≤ trivial_implication_to (affine_substitution θ c₁ W) := by
  have hK := (hK2 A κ X θ 𝒯 hM).2 c₁
  have third_component_7 : ∀ i, ∃ τ ∈ c i, θ τ c₁ ≠ 0 := fun i => by
    obtain ⟨τ, hτ, h⟩ := h0
    exact ⟨τ, hc.monotone (Fin.zero_le i) hτ, h⟩
  have hprime : ∀ i, (affine_substitution θ c₁ (c i)).IsPrime := fun i => (hK.1 _ (hci i).1 (third_component_7 i)).1
  have hlt : ∀ i j, i < j → affine_substitution θ c₁ (c j) < affine_substitution θ c₁ (c i) := by
    intro i j hij
    refine lt_of_le_of_ne (vanishing_ideal_anti_monotone (hc hij).le) fun heq => (hc hij).ne ?_
    rw [← (hK.1 _ (hci i).1 (third_component_7 i)).2.1, ← (hK.1 _ (hci j).1 (third_component_7 j)).2.1, heq]
  have hmono : StrictMono fun i => trivial_implication_to (affine_substitution θ c₁ (c i)) := fun i j hij =>
    (hK1 κ _ (hprime j)).2.2.1 _ (hprime i) (hlt i j hij)
  have hle : ∀ i : Fin (n + 1), (i : ℕ) ≤ trivial_implication_to (affine_substitution θ c₁ (c i)) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have := hmono (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_succ, Fin.val_castSucc] at ih this ⊢
      omega
  obtain ⟨τ, hτ, h1⟩ := h0
  have hWp := (hK.1 W hW ⟨τ, (hci 0).2 hτ, h1⟩).1
  have hlast := hle (Fin.last n)
  rw [Fin.val_last] at hlast
  rcases (vanishing_ideal_anti_monotone (hci (Fin.last n)).2 : affine_substitution θ c₁ W ≤ _).lt_or_eq with h | h
  · exact hlast.trans ((hK1 κ _ hWp).2.2.1 _ (hprime _) h).le
  · rw [h]
    exact hlast

private theorem direct_limit_exists [Fintype κ] (hK1 : adjoin_range_T) (hK2 : subharmonic_constancy) (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) {W : Set A}
    (hW : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) {c₀ c₁ : κ} (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0)
    (h₁ : ∃ τ ∈ W, θ τ c₁ ≠ 0) :
    ∃ c : Fin (trivial_implication_to (affine_substitution θ c₀ W) + 1) → Set A, StrictMono c ∧
      (∀ i, is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (c i) ∧ c i ⊆ W) ∧ ∃ τ ∈ c 0, θ τ c₁ ≠ 0 := by
  have hK := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hWp, h_subspace_2, T, hT, hχ⟩ := hK.1 W hW h₀
  have h_ratio_le : affine_substitution θ c₀ X ≤ affine_substitution θ c₀ W := vanishing_ideal_anti_monotone (function_family_support_subset hW)
  have key : ∀ P : Ideal (MvPolynomial κ ℂ), P.IsPrime → affine_substitution θ c₀ W ≤ P →
      MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ P →
      is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (integer_bounded_by_99 X θ P) ∧ affine_substitution θ c₀ (integer_bounded_by_99 X θ P) = P ∧ integer_bounded_by_99 X θ P ⊆ W ∧
        ∃ τ ∈ integer_bounded_by_99 X θ P, θ τ c₁ ≠ 0 := by
    intro P hP h_intro_param_2 hg
    have h_chi_aeval : ∏ i ∈ T, MvPolynomial.X i ∉ P := fun hm => hg (Ideal.mul_mem_left _ _ hm)
    have hX1 : MvPolynomial.X c₁ ∉ P := fun hm => hg (Ideal.mul_mem_right _ _ hm)
    obtain ⟨hsub, normalized_ratio_eq_p⟩ := (hK.2 P (h_ratio_le.trans h_intro_param_2)).2 hP ⟨T, hT, h_chi_aeval⟩
    refine ⟨hsub, normalized_ratio_eq_p, fun τ hτ => ?_, ?_⟩
    · rw [← h_subspace_2]
      exact ideal_containment_reverses_solution_set h_intro_param_2 hτ
    · rw [← normalized_ratio_eq_p] at hX1
      obtain ⟨τ, hτ, -, h1⟩ := variable_nonmembership_in_vanishing_ideal.1 hX1
      exact ⟨τ, hτ, h1⟩
  have step : ∀ m : ℕ, ∀ P : Ideal (MvPolynomial κ ℂ), P.IsPrime → affine_substitution θ c₀ W ≤ P →
      MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ P → trivial_implication_to P = m →
      ∃ c : Fin (m + 1) → Set A, StrictAnti c ∧ (∀ i, is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (c i) ∧ c i ⊆ W) ∧
        c 0 = integer_bounded_by_99 X θ P ∧ ∃ τ ∈ c (Fin.last m), θ τ c₁ ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro P hP h_intro_param_2 hg _
      obtain ⟨hsub, -, h_log_sum_bound_2, third_component_7⟩ := key P hP h_intro_param_2 hg
      refine ⟨fun _ => integer_bounded_by_99 X θ P, fun i j hij => absurd hij ?_, fun _ => ⟨hsub, h_log_sum_bound_2⟩, rfl, third_component_7⟩
      rw [Subsingleton.elim (α := Fin 1) i j]
      exact lt_irrefl _
    | succ m ih =>
      intro P hP h_intro_param_2 hg hr
      obtain ⟨P', hP', hlt, hg', hr'⟩ := (hK1 κ P hP).2.2.2 _ hg m hr
      obtain ⟨c, hc, hci, hc0, hlast⟩ := ih P' hP' (h_intro_param_2.trans hlt.le) hg' hr'
      obtain ⟨hsub, normalized_ratio_eq_p, h_log_sum_bound_2, -⟩ := key P hP h_intro_param_2 hg
      obtain ⟨-, h_key_result_10, -, -⟩ := key P' hP' (h_intro_param_2.trans hlt.le) hg'
      refine ⟨Matrix.vecCons (integer_bounded_by_99 X θ P) c, strictAnti_vecCons.2 ⟨?_, hc⟩, ?_, rfl, ?_⟩
      · rw [hc0]
        refine lt_of_le_of_ne (ideal_containment_reverses_solution_set hlt.le) fun heq => hlt.ne ?_
        rw [← normalized_ratio_eq_p, ← h_key_result_10, heq]
      · intro i
        refine Fin.cases ⟨hsub, h_log_sum_bound_2⟩ (fun j => ?_) i
        simpa using hci j
      · rw [← Fin.succ_last, Matrix.cons_val_succ]
        exact hlast
  have hg : MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ affine_substitution θ c₀ W := by
    intro hm
    rcases hWp.mem_or_mem hm with h | h
    · exact variable_nonmembership_in_vanishing_ideal.2 (nonvanishing_intersection hW h₀ h₁) h
    · exact hχ h
  obtain ⟨c, hc, hci, -, hlast⟩ := step _ _ hWp le_rfl hg rfl
  refine ⟨fun i => c i.rev, hc.comp Fin.rev_strictAnti, fun i => hci _, ?_⟩
  simpa using hlast

private theorem dimension_equals_rank [Fintype κ] (hK1 : adjoin_range_T) (hK2 : subharmonic_constancy) (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) {W : Set A}
    (hW : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) {c₀ : κ} (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    dim X (theta_specialization θ) W = trivial_implication_to (affine_substitution θ c₀ W) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨c, hc, hci, -⟩ := direct_limit_exists hK1 hK2 hM hW h₀ h₀
    exact ⟨c, hc, hci⟩
  · rintro n ⟨c, hc, hci⟩
    obtain ⟨c₁, τ, hτ, h1⟩ := euclidean_realization_existence hM (hci 0).1
    obtain ⟨d, hd, hdi, moller_character_formula⟩ := direct_limit_exists hK1 hK2 hM hW ⟨τ, (hci 0).2 hτ, h1⟩ h₀
    exact (chain_length_bound hK1 hK2 hM hW hc hci ⟨τ, hτ, h1⟩).trans
      (chain_length_bound hK1 hK2 hM hW hd hdi moller_character_formula)

private theorem bdd_above_implies [Fintype κ] (hK1 : adjoin_range_T) (hK2 : subharmonic_constancy) (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) : filter_structure_irreducible_component_dimension_3 X (theta_specialization θ) where
  empty := by
    refine ⟨{fun _ => 1}, ?_, ?_⟩
    · rintro f rfl
      exact ⟨0, C 1, isHomogeneous_C _ _, fun _ => Set.mem_univ _, by funext; simp⟩
    · ext
      simp
  union := by
    rintro Y Z ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
    refine ⟨{f | ∃ a ∈ S, ∃ b ∈ S', f = a * b}, ?_, ?_⟩
    · rintro f ⟨a, ha, b, hb, rfl⟩
      obtain ⟨k, P, hP, -, rfl⟩ := hS ha
      obtain ⟨l, Q, hQ, -, rfl⟩ := hS' hb
      exact ⟨k + l, P * Q, hP.mul hQ, fun _ => Set.mem_univ _, by funext τ; simp⟩
    · ext τ
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hX, h⟩ | ⟨hX, h⟩)
        · exact ⟨hX, by rintro f ⟨a, ha, b, hb, rfl⟩; simp [h a ha]⟩
        · exact ⟨hX, by rintro f ⟨a, ha, b, hb, rfl⟩; simp [h b hb]⟩
      · rintro ⟨hX, h⟩
        by_cases hY : ∀ a ∈ S, a τ = 0
        · exact Or.inl ⟨hX, hY⟩
        · push Not at hY
          obtain ⟨a, ha, hat⟩ := hY
          refine Or.inr ⟨hX, fun b hb => ?_⟩
          have hab := h _ ⟨a, ha, b, hb, rfl⟩
          simp only [Pi.mul_apply, mul_eq_zero] at hab
          exact hab.resolve_left hat
  wf := by
    intro 𝒞 h𝒞 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
    obtain ⟨I, ⟨Y, hY, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
      (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
      ((fun Y => vanishingIdeal ℂ (θ '' Y)) '' 𝒞) (h𝒞.image _)
    refine ⟨Y, hY, fun Y' hY' hle => ?_⟩
    have heq := (vanishingIdeal_anti_mono (Set.image_mono hle)).eq_of_not_lt
      (hmax _ ⟨Y', hY', rfl⟩)
    rw [← closed_set_vanishing_ideal_galois (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation Y hY), ← closed_set_vanishing_ideal_galois (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation Y' hY'), heq]
  bdd := by
    refine ⟨Fintype.card κ, ?_⟩
    rintro n ⟨c, hc, hci⟩
    obtain ⟨c₁, τ, hτ, h1⟩ := euclidean_realization_existence hM (hci 0).1
    have hlast := (hci (Fin.last n)).1
    have third_component_7 : ∃ τ ∈ c (Fin.last n), θ τ c₁ ≠ 0 := ⟨τ, hc.monotone (Fin.zero_le _) hτ, h1⟩
    exact (chain_length_bound hK1 hK2 hM hlast hc
      (fun i => ⟨(hci i).1, hc.monotone (Fin.le_last i)⟩) ⟨τ, hτ, h1⟩).trans
      (hK1 κ _ ((hK2 A κ X θ 𝒯 hM).2 c₁ |>.1 _ hlast third_component_7).1).2.1

end matrix_quadratic_form_bounds.F

theorem matrix_quadratic_form_bounds.F.main_theorem_implication : matrix_quadratic_form_bounds.F.adjoin_range_T → matrix_quadratic_form_bounds.F.subharmonic_constancy → matrix_quadratic_form_bounds.F.domain_regular_axiom := by
  intro hK1 hK2 A κ inst X θ 𝒯 hM
  exact ⟨matrix_quadratic_form_bounds.F.bdd_above_implies hK1 hK2 hM, fun W c₀ hW h₀ => matrix_quadratic_form_bounds.F.dimension_equals_rank hK1 hK2 hM hW h₀⟩
