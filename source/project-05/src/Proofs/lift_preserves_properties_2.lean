module
public import Proofs.sextic_lift_chain

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open bounded_height_framework.V.algebraic_independence_bounding

private theorem five_distinct_elements_from_large_set {α : Type} {T : Set α} (hT : 4 < T.encard) :
    ∃ w : Fin 5 → α, Function.Injective w ∧ ∀ j, w j ∈ T := by
  obtain ⟨t, htT, ht⟩ := Set.exists_subset_encard_eq (s := T) (k := 5) (Order.add_one_le_of_lt hT)
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hcard : hfin.toFinset.card = 5 := by
    rw [← ENat.natCast_inj, ← Set.Finite.encard_eq_coe_toFinset_card, ht]; rfl
  let e := hfin.toFinset.equivFin.symm
  refine ⟨fun j => (e (Fin.cast hcard.symm j) : α), fun i j hij => ?_, fun j => htT ?_⟩
  · simpa using e.injective (Subtype.ext hij)
  · exact (Set.Finite.mem_toFinset hfin).1 (e _).2

private theorem injective_points_in_set_with_pairwise_property.restrict_points_to_intersection {α : Type} [PseudoMetricSpace α] {m n g b : ℕ} {S Γ : Set α}
    {p : Fin m → α} (hp : injective_points_in_set_with_pairwise_property g S p) (f : Fin n ↪ Fin m) (hf : ∀ k, p (f k) ∈ Γ)
    (hgb : g ≤ b) : injective_points_in_set_with_pairwise_property b (S ∩ Γ) (p ∘ f) :=
  ⟨hp.1.comp f.injective, fun k => ⟨hp.2.1 _, hf k⟩, fun _ _ => (hp.2.2 _ _).mono hgb⟩

private theorem all_points_satisfy_pairwise_property.comp {α : Type} [PseudoMetricSpace α] {m n b : ℕ} {T : Set α}
    {p : Fin m → α} (h : all_points_satisfy_pairwise_property b T p) (f : Fin n → Fin m) : all_points_satisfy_pairwise_property b T (p ∘ f) :=
  fun z hz k => h z hz (f k)

theorem lift_preserves_property_c_algebraic_height_bounds_2_3 : lift_preserves_property_c_algebraic_height_bounds_2_2 := by
  intro G G' hGG' group_inclusion_hypothesis has_deriv_at_smul_single h_intro_cond_2 h_separation_3 g S p hS hp hp3
  have hG := hGG'.1
  have hb : G g ≤ G' g := hGG'.le (i := 1) le_rfl (by norm_num)
  have h_ggg_le_g : G (G (G g)) ≤ G' g := hGG'.le (i := 3) le_rfl (by norm_num)
  have g_le_g_of_g : g ≤ G (G g) := (hG.lower_tail_sup g).le.trans (hG.lower_tail_sup _).le
  rcases h_separation_3 g S p hS hp hp3 with box_extension_bound | ⟨Γ, hΓ, ⟨e, he⟩, hoff⟩
  · exact Or.inr fun z hz i => (box_extension_bound z hz i).mono hb
  by_cases h4 : (S \ Γ).encard ≤ 4
  · exact Or.inl ⟨Γ, hΓ, h4, fun z hz i => (hoff z hz i).mono hb⟩
  obtain ⟨w, hw, w_in_s⟩ := five_distinct_elements_from_large_set (not_le.1 h4)
  have pairwise_property_holds : all_points_satisfy_pairwise_property (G g) (Set.range w) p := by
    rintro _ ⟨j, rfl⟩ i
    exact hoff _ (w_in_s j) i
  refine Or.inr fun z hz i => ?_
  by_cases h_intro_var_9 : z ∈ Γ
  swap
  · exact (hoff z ⟨hz, h_intro_var_9⟩ i).mono hb
  have hon : dist_is_bounded_rational (G (G g)) z (p (e 0)) ∧ dist_is_bounded_rational (G (G g)) z (p (e 1)) := by
    rcases hΓ with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
    · let f : Fin 2 ↪ Fin 20 := (Fin.castLEEmb (by norm_num)).trans e
      have h := has_deriv_at_smul_single (G g) S hS a b c hab (p ∘ f) w
        (hp.restrict_points_to_intersection f (fun k => he _) (hG.lower_tail_sup g).le) hw w_in_s (pairwise_property_holds.comp f) z ⟨hz, h_intro_var_9⟩
      exact ⟨h 0, h 1⟩
    · have h := h_intro_cond_2 (G g) S hS c r hr (p ∘ e) w (hp.restrict_points_to_intersection e he (hG.lower_tail_sup g).le) hw w_in_s
        (pairwise_property_holds.comp e) z ⟨hz, h_intro_var_9⟩
      exact ⟨h 0, h 1⟩
  have kernel_nonzero : p (e 0) ≠ p (e 1) := fun h => by simpa using e.injective (hp.1 h)
  obtain ⟨t, ht⟩ := hS z hz (p i) (hp.2.1 i)
  exact (group_inclusion_hypothesis (G (G g)) _ _ z (p i) kernel_nonzero ((hp.2.2 _ _).mono g_le_g_of_g) hon.1 hon.2
    ((hp.2.2 _ _).mono g_le_g_of_g) ((hp.2.2 _ _).mono g_le_g_of_g) ⟨t, by rw [dist_eq_norm, ht]⟩).mono h_ggg_le_g

theorem lift_preserves_property_b_algebraic_height_bounds_2_3 : lift_preserves_property_b_algebraic_height_bounds_2_2 :=
  fun G G' hL group_inclusion_hypothesis has_deriv_at_smul_single h_intro_cond_2 h_separation_3 g S p hS hp hp3 =>
    (lift_preserves_property_c_algebraic_height_bounds_2_3 G G' hL group_inclusion_hypothesis has_deriv_at_smul_single h_intro_cond_2 h_separation_3 g S p hS hp hp3).imp
      (fun ⟨Γ, hΓ, h4, _⟩ => ⟨Γ, hΓ, h4⟩) id

end valuation_height_bounds_4.algebraic_height_bounds
