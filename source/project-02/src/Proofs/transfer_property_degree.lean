module
public import Proofs.multivar_poly_vanishing

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {f : σ → τ}
    (hf : Function.Injective f) (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem valuation_diff_of_variables {σ : Type} {g : ℕ} {a b : σ} (hab : a ≠ b) (hg : 1 ≤ g) :
    bounded_height_number_field_structure g (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X, hg]), ?_⟩
  have hsub : (X a - X b : MvPolynomial σ ℤ).support ⊆
      {Finsupp.single a 1, Finsupp.single b 1} := fun m hm => by
    have := support_sub σ (X a : MvPolynomial σ ℤ) (X b) hm
    simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
    simpa using this
  have kernel_nonzero : Finsupp.single a 1 ≠ Finsupp.single b 1 := fun h =>
    hab ((Finsupp.single_left_inj one_ne_zero).1 h)
  calc ∑ m ∈ (X a - X b : MvPolynomial σ ℤ).support, ((X a - X b : MvPolynomial σ ℤ).coeff m).natAbs
      ≤ ∑ m ∈ {Finsupp.single a 1, Finsupp.single b 1},
          ((X a - X b : MvPolynomial σ ℤ).coeff m).natAbs := Finset.sum_le_sum_of_subset hsub
    _ = 2 := by simp [Finset.sum_pair kernel_nonzero, coeff_X, kernel_nonzero, kernel_nonzero.symm]
    _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem growth_bound_two_b_lt_G_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b < G b := by
  have h₁ := hG.2 b
  have h₂ : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private def transfer_property_def_ball_containment_transcendence (c : ℕ) (B : ℕ → ℕ) {μ ι : Type} (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (t : ι → F), c ≤ g → set_has_degree_bound g S → bounded_height_number_field_structure g D → common_zeros_of_set S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), set_has_degree_bound (B g) S' ∧
      bounded_height_number_field_structure (B g) D' ∧ common_zeros_of_set S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
        (y : μ → WittVector p K), good_point_with_nonzero_eval S' D' y → ∃ x, good_point_with_nonzero_eval S D x ∧ x ∘ e = y

private theorem transfer_property_monotone {c c' : ℕ} {B B' : ℕ → ℕ} {μ ι : Type} {e : μ → ι}
    (h : transfer_property_def_ball_containment_transcendence c B e) (hc : c ≤ c') (hB : ∀ g, c' ≤ g → B g ≤ B' g) :
    transfer_property_def_ball_containment_transcendence c' B' e := by
  intro F _ _ g S D t hg hS hD h0 h1
  obtain ⟨S', D', hS', hD', k_nonneg, h_coeff_eq_15, hl⟩ := h F g S D t (hc.trans hg) hS hD h0 h1
  exact ⟨S', D', fun q hq => poly_degree_monotone_algebraic_independence_bounding (hB g hg) (hS' q hq), poly_degree_monotone_algebraic_independence_bounding (hB g hg) hD',
    k_nonneg, h_coeff_eq_15, hl⟩

private theorem transfer_property_compose {c₁ c₂ : ℕ} {B₁ B₂ : ℕ → ℕ} {μ κ ι : Type} {e₁ : μ → κ}
    {e₂ : κ → ι} (h₁ : transfer_property_def_ball_containment_transcendence c₁ B₁ e₁) (h₂ : transfer_property_def_ball_containment_transcendence c₂ B₂ e₂)
    (hc : ∀ g, c₂ ≤ g → c₁ ≤ B₂ g) : transfer_property_def_ball_containment_transcendence c₂ (B₁ ∘ B₂) (e₂ ∘ e₁) := by
  intro F _ _ g S D t hg hS hD h0 h1
  obtain ⟨S₁, D₁, hS₁, obtain_extra, h_n1_l_nonneg, obtain_component, hl₁⟩ := h₂ F g S D t hg hS hD h0 h1
  obtain ⟨S', D', hS', hD', k_nonneg, h_coeff_eq_15, hl⟩ := h₁ F (B₂ g) S₁ D₁ (t ∘ e₂) (hc g hg) hS₁ obtain_extra h_n1_l_nonneg obtain_component
  refine ⟨S', D', hS', hD', k_nonneg, h_coeff_eq_15, fun p _ K _ _ _ y hy => ?_⟩
  obtain ⟨x₁, hx₁, rfl⟩ := hl p K y hy
  obtain ⟨x, hx, rfl⟩ := hl₁ p K x₁ hx₁
  exact ⟨x, hx, rfl⟩

private theorem transfer_property_equiv (c : ℕ) {μ ι : Type} (φ : μ ≃ ι) : transfer_property_def_ball_containment_transcendence c id φ := by
  intro F _ _ g S D t _ hS hD h0 h1
  refine ⟨rename φ.symm '' S, rename φ.symm D, ?_, height_rename_injective_number_field_approximation_and_witt_vectors φ.symm.injective hD, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact height_rename_injective_number_field_approximation_and_witt_vectors φ.symm.injective (hS q hq)
  · rintro _ ⟨q, hq, rfl⟩
    simpa [aeval_rename, Function.comp_def] using h0 q hq
  · simpa [aeval_rename, Function.comp_def] using h1
  · rintro p _ K _ _ _ y ⟨hy0, hy1⟩
    refine ⟨y ∘ φ.symm, ⟨fun q hq => ?_, ?_⟩, funext fun m => by simp⟩
    · simpa [aeval_rename] using hy0 _ ⟨q, hq, rfl⟩
    · simpa [aeval_rename] using hy1

private theorem transfer_property_sum_inl {c : ℕ} {B : ℕ → ℕ} {μ ι : Type} (e : μ → ι)
    (h : transfer_property_def_ball_containment_transcendence c B (Sum.inl : μ → μ ⊕ ι)) : transfer_property_def_ball_containment_transcendence (max c 1) B e := by
  intro F _ _ g S D t hg hS hD h0 h1
  let S₂ : Set (MvPolynomial (μ ⊕ ι) ℤ) :=
    rename Sum.inr '' S ∪ Set.range fun m => X (Sum.inl m) - X (Sum.inr (e m))
  have hS₂ : set_has_degree_bound g S₂ := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨m, rfl⟩)
    · exact height_rename_injective_number_field_approximation_and_witt_vectors Sum.inr_injective (hS q hq)
    · exact valuation_diff_of_variables Sum.inl_ne_inr (le_of_max_le_right hg)
  have h_nonneg_product_6 : common_zeros_of_set S₂ (Sum.elim (t ∘ e) t) := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨m, rfl⟩)
    · simpa [aeval_rename] using h0 q hq
    · simp
  obtain ⟨S', D', hS', hD', k_nonneg, h_coeff_eq_15, hl⟩ := h F g S₂ (rename Sum.inr D) _
    (le_of_max_le_left hg) hS₂ (height_rename_injective_number_field_approximation_and_witt_vectors Sum.inr_injective hD) h_nonneg_product_6
    (by simpa [aeval_rename] using h1)
  refine ⟨S', D', hS', hD', k_nonneg, h_coeff_eq_15, fun p _ K _ _ _ y hy => ?_⟩
  obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := hl p K y hy
  refine ⟨x ∘ Sum.inr, ⟨fun q hq => ?_, ?_⟩, funext fun m => ?_⟩
  · simpa [aeval_rename] using hx0 _ (Or.inl ⟨q, hq, rfl⟩)
  · simpa [aeval_rename] using hx1
  · exact (sub_eq_zero.1 (by simpa using hx0 _ (Or.inr ⟨m, rfl⟩))).symm

private theorem transfer_property_iterated_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hE : option_embedding_transfer G) (n : ℕ)
    (μ : Type) [Fintype μ] :
    transfer_property_def_ball_containment_transcendence (2 * (card μ + n)) G^[n] (Sum.inl : μ → μ ⊕ Fin n) := by
  induction n with
  | zero => exact transfer_property_equiv _ (Equiv.sumEmpty μ (Fin 0)).symm
  | succ n ih =>
    let φ : Option (μ ⊕ Fin n) ≃ μ ⊕ Fin (n + 1) :=
      (Equiv.optionEquivSumPUnit.{0} (μ ⊕ Fin n)).trans <|
      (Equiv.sumAssoc _ _ _).trans <| Equiv.sumCongr (Equiv.refl μ) <|
        (Equiv.optionEquivSumPUnit.{0} (Fin n)).symm.trans (finSuccEquiv n).symm
    have reduce_polynomial_identity_to_S : transfer_property_def_ball_containment_transcendence (card (μ ⊕ Fin n) + card (Option (μ ⊕ Fin n))) G some :=
      hE (μ ⊕ Fin n)
    have h := transfer_property_compose ih (transfer_property_compose reduce_polynomial_identity_to_S (transfer_property_equiv _ φ)
      fun _ hg => hg) fun g hg => by
        have := growth_bound_two_b_lt_G_b hG g
        simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hg
        simp only [Function.comp_apply, id_eq]
        omega
    have h_sum_elim_eq_2 : (φ ∘ some) ∘ (Sum.inl : μ → μ ⊕ Fin n) = Sum.inl := funext fun _ => by simp [φ]
    rw [h_sum_elim_eq_2] at h
    refine transfer_property_monotone h ?_ fun g _ => (Function.iterate_succ_apply G n g).ge
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega

theorem main_result_ball_containment_transcendence_6 : projection_implies_all_embedding_transfer := by
  intro G G' left_kernel_of_one_minus_eps hE μ ι _ _ e
  have hG := left_kernel_of_one_minus_eps.1
  let φ : μ ⊕ Fin (card ι) ≃ μ ⊕ ι := Equiv.sumCongr (Equiv.refl μ) (Fintype.equivFin ι).symm
  have h₁ := transfer_property_compose (transfer_property_iterated_G hG hE (card ι) μ) (transfer_property_equiv _ φ)
    fun _ hg => hg
  have h_sum_elim_eq_2 : φ ∘ (Sum.inl : μ → μ ⊕ Fin (card ι)) = Sum.inl := funext fun _ => rfl
  rw [h_sum_elim_eq_2] at h₁
  have h_log_prod_eq : transfer_property_def_ball_containment_transcendence (card μ + card ι) G (Equiv.refl ι) :=
    transfer_property_monotone (transfer_property_equiv _ (Equiv.refl ι)) le_rfl fun g _ =>
      (by have := growth_bound_two_b_lt_G_b hG g; simp only [id_eq]; omega)
  have h₂ := transfer_property_compose (transfer_property_sum_inl e h₁) h_log_prod_eq fun g hg => by
    have := growth_bound_two_b_lt_G_b hG g
    exact max_le (by omega) (by omega)
  refine transfer_property_monotone h₂ le_rfl fun g hg => ?_
  have hg' : g ≤ G g := by have := growth_bound_two_b_lt_G_b hG g; omega
  have hmono := hG.1.monotone_iterate_of_le_map hg'
  have h_iterate_bound_42 : G g ≤ G^[99] g := by simpa using hmono (show 1 ≤ 99 by norm_num)
  calc ((G^[card ι] ∘ id) ∘ G) g = G^[card ι + 1] g := (Function.iterate_succ_apply G _ g).symm
    _ ≤ G^[G^[99] g] g := hmono (by have := growth_bound_two_b_lt_G_b hG g; omega)
    _ ≤ G' g := by simpa [iterated_99_composition] using left_kernel_of_one_minus_eps.2 g

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
