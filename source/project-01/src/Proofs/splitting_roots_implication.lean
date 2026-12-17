import Proofs.number_field_root_counting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
open Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem finite_finitely_many_nonunit_places {α : Type} (p : α → Prop) (n : ℕ) (h : ∀ Z : Finset α, (∀ z ∈ Z, p z) → Z.card ≤ n) :
    ∃ Z : Finset α, Z.card ≤ n ∧ ∀ z, p z → z ∈ Z := by
  have hf : {z | p z}.Finite := by
    by_contra hi
    obtain ⟨Z, morphism_evaluation_at_points, hc⟩ := Set.Infinite.exists_subset_card_eq hi (n + 1)
    have := h Z fun z hz => morphism_evaluation_at_points hz
    omega
  exact ⟨hf.toFinset, h _ fun z hz => hf.mem_toFinset.1 hz, fun z hz => hf.mem_toFinset.2 hz⟩

private theorem divisibility_preserves_splits_and_roots {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) (x : L) (h0 : ef H x ≠ 0) :
    ((ef H x).Splits → (ef G x).Splits) ∧ matrix_factorization_consequence G x ⊆ matrix_factorization_consequence H x := by
  have hd : ef G x ∣ ef H x := Polynomial.map_dvd _ h
  refine ⟨fun hs => hs.of_dvd h0 hd, fun y hy => ?_⟩
  unfold matrix_factorization_consequence at hy ⊢
  exact Multiset.mem_toFinset.2 (Multiset.mem_of_le (roots.le_of_dvd h0 hd) (Multiset.mem_toFinset.1 hy))

theorem e2 : box_properties → fiber_nonvanishing_and_roots → main_rank_bound → monomial_decomposition → mv_poly_subst_adjoin → root_counting_bound → grid_pair := by
  intro box_properties_2 box_to_fiber c2 main_classification_result secondary_classification_result main_theorem_chain_3_main_implication_chains K L _ _ _ _ S relation_data_fast_growing_bounds_algebraic O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨⟨⟨height_product_bound, height_product_bound_height_invariance_and_dependence, -⟩, -⟩, ⟨c₁, d₁, n₁⟩, ⟨c₂, d₂, n₂⟩, ⟨-, -, X₁, hX₁, r₁⟩, ⟨-, -, X₂, hX₂, r₂⟩, -, -, kernel_nonzero⟩ := hD
  have swap_flag := fun G : L[X][X] => box_properties_2 L S.P.m S.P.m 0 0 G 0
  have lie_tangent_space : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (swap_flag G).2.2.2.2.2.2.1 (x, y)
  have c₁' := (swap_flag O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have c₂' := (swap_flag O₂).2.2.2.2.2.2.2.2.2.1 _ c₂
  have swap_bideg_eq : bivariate_nat_degree (swap O₂) = bivariate_swap_nat_degree O₂ := (swap_flag O₂).2.2.2.2.2.2.2.2.1
  have hm := S.P.m_ge_three
  have hN : 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : 8 * S.P.m ^ 2 * S.P.s₁ ^ 2 = 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) := by ring
    omega
  obtain ⟨h_main_implication_13, g₁₁, main_chain_result⟩ := main_theorem_chain_3_main_implication_chains K L S τ₁ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₂₁, g₂₁, h_orthogonal_all_levels⟩ := main_theorem_chain_3_main_implication_chains K L S τ₂ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₁₂, g₁₂, idx_sum_four⟩ := main_theorem_chain_3_main_implication_chains K L S τ₁ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨h_main_chain, g₂₂, h_main_result_12⟩ := main_theorem_chain_3_main_implication_chains K L S τ₂ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨B₁, b₁, f₁⟩ := secondary_classification_result L S.P.m O₁ c₁
  obtain ⟨B₂, b₂, f₂⟩ := secondary_classification_result L S.P.m (swap O₂) c₂'
  obtain ⟨T₁, t₁, z₁⟩ := (main_classification_result L S.P.m relation_data_fast_growing_bounds_algebraic height_product_bound height_product_bound_height_invariance_and_dependence).2
  obtain ⟨T₂, t₂, z₂⟩ := (main_classification_result L S.P.m (swap relation_data_fast_growing_bounds_algebraic) (by simpa using height_product_bound) ((swap_flag relation_data_fast_growing_bounds_algebraic).2.2.2.1.1 height_product_bound_height_invariance_and_dependence)).2
  obtain ⟨I, hI, mem_span_singleton_iff_dvd⟩ := finite_finitely_many_nonunit_places (fun z : L × L => ¬ Associated O₁ O₂ ∧ ev O₁ z = 0 ∧ ev O₂ z = 0)
    (S.P.m ^ 2 * (S.P.m + S.P.m)) fun Z morphism_evaluation_at_points => by
      rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · simp
      · exact c2 L S.P.m _ _ O₁ O₂ Z c₁ ⟨c₂.2.2.1, c₂.2.2.2.2⟩
          (fun h => (morphism_evaluation_at_points z hz).1 (c₁.1.associated_of_dvd c₂.1 h)) fun z hz => (morphism_evaluation_at_points z hz).2
  set Z := X₁ ∪ X₂ ∪ h_main_implication_13 ∪ G₂₁ ∪ G₁₂ ∪ h_main_chain ∪ I with morphism_evaluation_at_points
  set sl3_matrix_instance := Z.image Prod.snd ∪ B₂ ∪ T₂ with h_sl3_instance
  have implication_chain_14 : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
  have card_le_param_product : sl3_matrix_instance.card ≤ S.P.aux_expression := by
    have u := fun a b : Finset (L × L) => card_union_le a b
    have a₁ := u X₁ X₂
    have a₂ := u (X₁ ∪ X₂) h_main_implication_13
    have a₃ := u (X₁ ∪ X₂ ∪ h_main_implication_13) G₂₁
    have a₄ := u (X₁ ∪ X₂ ∪ h_main_implication_13 ∪ G₂₁) G₁₂
    have a₅ := u (X₁ ∪ X₂ ∪ h_main_implication_13 ∪ G₂₁ ∪ G₁₂) h_main_chain
    have a₆ : Z.card ≤ _ := u (X₁ ∪ X₂ ∪ h_main_implication_13 ∪ G₂₁ ∪ G₁₂ ∪ h_main_chain) I
    have a₇ : (Z.image Prod.snd).card ≤ Z.card := card_image_le
    have a₈ := card_union_le (Z.image Prod.snd) B₂
    have a₉ : sl3_matrix_instance.card ≤ _ := card_union_le (Z.image Prod.snd ∪ B₂) T₂
    have e₁ : S.P.aux_expression = 2 * (8 * S.P.m ^ 4 * S.P.M * S.P.E) + 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) + 8 * S.P.m ^ 3 := by
      unfold sieve_parameter_conditions.aux_expression; ring
    have e₂ : S.P.m ^ 2 * (S.P.m + S.P.m) = 2 * S.P.m ^ 3 := by ring
    omega
  refine ⟨sl3_matrix_instance.biUnion (matrix_factorization_consequence (swap O₁)) ∪ B₁ ∪ T₁, ?_, fun x hx n hd => ?_⟩
  · have a₁ := card_biUnion_le_card_mul sl3_matrix_instance (matrix_factorization_consequence (swap O₁)) S.P.m fun y _ => (box_to_fiber L _ _ y c₁').2.1.trans c₁'.2.2.2.2
    have a₂ := card_union_le (sl3_matrix_instance.biUnion (matrix_factorization_consequence (swap O₁))) B₁
    have a₃ := card_union_le (sl3_matrix_instance.biUnion (matrix_factorization_consequence (swap O₁)) ∪ B₁) T₁
    have a₄ : sl3_matrix_instance.card * S.P.m ≤ S.P.aux_expression * S.P.m := Nat.mul_le_mul_right _ card_le_param_product
    have a₅ : 8 * S.P.m ^ 3 ≤ S.P.aux_expression := Nat.le_add_left _ _
    have a₆ : S.P.aux_expression ≤ S.P.aux_expression * S.P.m := Nat.le_mul_of_pos_right _ (by omega)
    have e : 3 * S.P.m * S.P.aux_expression = 3 * (S.P.aux_expression * S.P.m) := by ring
    omega
  simp only [mem_union, not_or, mem_biUnion, not_exists, not_and] at hx
  obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
  obtain ⟨sp, -, dp, -⟩ := (iterated_splitting_succ relation_data_fast_growing_bounds_algebraic (n + 1) x).1 hd
  obtain ⟨q₁, q₂⟩ := divisibility_preserves_splits_and_roots d₁ x (z₁ x hx₃)
  have order_bound : ∀ y ∈ matrix_factorization_consequence O₁ x, ev O₁ (x, y) = 0 := fun y hy => ((box_to_fiber L _ _ x c₁).2.2 y).1 hy
  have h_support_bound_2 : ∀ y, ∀ x' ∈ matrix_factorization_consequence (swap O₂) y, ev O₂ (x', y) = 0 := fun y x' h => by
    rw [← lie_tangent_space]; exact ((box_to_fiber L _ _ y c₂').2.2 x').1 h
  have off : ∀ y ∈ matrix_factorization_consequence O₁ x, (∀ x', (x', y) ∉ Z) ∧ y ∉ B₂ ∧ y ∉ T₂ := by
    intro y hy
    have : y ∉ sl3_matrix_instance := fun h => hx₁ y h (((box_to_fiber L _ _ y c₁').2.2 x).2 (by rw [lie_tangent_space]; exact order_bound y hy))
    simp only [h_sl3_instance, mem_union, not_or] at this
    exact ⟨fun x' h => this.1.1 (mem_image.2 ⟨_, h, rfl⟩), this.1.2, this.2⟩
  have compose_choice : ∀ y ∈ matrix_factorization_consequence O₁ x, (matrix_factorization_consequence (swap O₂) y).card = bivariate_swap_nat_degree O₂ ∧ ∀ x' ∈ matrix_factorization_consequence (swap O₂) y, fundamental_strip relation_data_fast_growing_bounds_algebraic n x' := by
    intro y hy
    obtain ⟨-, derivation_expansion, -, h_splitting_succ⟩ := (iterated_splitting_succ relation_data_fast_growing_bounds_algebraic n y).1 (dp y (q₂ hy))
    obtain ⟨q₃, nonvanishing_coeff⟩ := divisibility_preserves_splits_and_roots (_root_.map_dvd swap d₂) y (z₂ y (off y hy).2.2)
    exact ⟨swap_bideg_eq ▸ f₂ y (off y hy).2.1 (q₃ derivation_expansion), fun x' h => h_splitting_succ x' (nonvanishing_coeff h)⟩
  have h_f1_applied := f₁ x hx₂ (q₁ sp)
  refine ⟨⟨h_f1_applied, fun y hy => (compose_choice y hy).1⟩, ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (matrix_factorization_consequence O₁ x).card by have := c₁.2.2.2.1; omega)
    by_cases h1 : bivariate_swap_nat_degree O₂ = 1
    · obtain ⟨x', hx'⟩ := card_pos.1 (show 0 < (matrix_factorization_consequence (swap O₂) y).card by rw [(compose_choice y hy).1]; omega)
      refine ⟨x', ⟨y, hy, hx'⟩, ?_⟩
      rintro rfl
      exact (off y hy).1 x' (mem_union_right _ (mem_span_singleton_iff_dvd _ ⟨fun h => kernel_nonzero ⟨h1, h⟩, order_bound y hy, h_support_bound_2 y x' hx'⟩))
    · obtain ⟨x', hx', h⟩ := exists_mem_ne (show 1 < (matrix_factorization_consequence (swap O₂) y).card by
        have := c₂.2.1; rw [(compose_choice y hy).1]; omega) x
      exact ⟨x', ⟨y, hy, hx'⟩, h⟩
  · have o := (off y hy).1
    simp only [morphism_evaluation_at_points, mem_union, not_or] at o
    refine ⟨⟨r₁ _ (order_bound y hy) (o x).1.1.1.1.1.1, fun a b =>
      ⟨main_chain_result _ (order_bound y hy) (o x).1.1.1.1.2 a b, h_orthogonal_all_levels _ (order_bound y hy) (o x).1.1.1.2 a b⟩⟩, fun x' hx' =>
      ⟨⟨r₂ _ (h_support_bound_2 y x' hx') (o x').1.1.1.1.1.2, fun a b =>
        ⟨idx_sum_four _ (h_support_bound_2 y x' hx') (o x').1.1.2 a b, h_main_result_12 _ (h_support_bound_2 y x' hx') (o x').1.2 a b⟩⟩, (compose_choice y hy).2 x' hx'⟩⟩

end height_comparison_framework.valuation_compatible_data
