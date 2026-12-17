import Proofs.shifted_sequence_poly_val
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable shifted_poly_valuation

theorem main_result_prop_imp_chain_h : prop_imp_chain_h_transcendence_main_implications := by
  intro _T S L dominates_level D Γ R hR
  obtain ⟨G, identity_germ, dominates_level⟩ := dominates_level
  obtain ⟨W, scaled_product_as_nonneg_real, hL⟩ := L
  obtain ⟨B, tower_height_base, power_bound_formula, hB⟩ := scaled_product_as_nonneg_real
  have hT : is_section_transcendence_main_implications (Γ.color_count fun _ => Unit) fun _ x => x.2 () := (D.var (Γ := Γ) fun _ => Unit).forget_2 (Hom.id_2 (Γ.color_count fun _ => Unit)) fun _ => ()
  obtain ⟨c, matrix_product_identity_implication, hc⟩ := hR _ (Hom.incl_extended Γ fun _ => Unit) _ hT
  refine ⟨fun π => B (G (c π)), (admissible_growth.computable_nat_implies tower_height_base).comp (identity_germ.comp matrix_product_identity_implication), fun π x h_factorization_11 => ?_⟩
  obtain ⟨R', ⟨E, v, hE, hRE⟩, hR'⟩ := hc π
  obtain ⟨y, hy⟩ := Γ.ex π x
  let w : ℕ → Option ℕ := fun i => match v i with
    | none => none
    | some (Sum.inl _) => some (i + 1)
    | some (Sum.inr _) => some 0
  obtain ⟨E', h_k_exists, hO⟩ := dominates_level.order ℕ (fun z => satisfiable_by_interleave E fun i => (w i).elim 0 z) (fun k => min k (c π)) (c π)
    ⟨E, w, hE, fun _ => Iff.rfl⟩ fun k => min_le_right k (c π)
  let x' : ℕ → ℂ := fun k => match v k with
    | some (Sum.inl u) => y u
    | _ => 0
  have key : ∀ t, R π x t ↔ satisfiable_by_interleave E' (cons_nat t x') := by
    intro t
    refine (hR' (x, fun _ => t) (Sum.elim y fun _ => t) ⟨by rw [Sum.elim_comp_inl]; exact hy, by
      rw [Sum.elim_comp_inr]⟩).trans ?_
    rw [hRE, ← hO]
    refine independent_of_tail S fun i hi => ?_
    rcases tendsto_v : v i with _ | u | u
    · simp [w, tendsto_v]
    · have h1 : min (i + 1) (c π) = i + 1 := min_eq_left (by omega)
      simp [w, x', tendsto_v, h1, shift_sequence_succ]
    · simp [w, tendsto_v, shift_sequence_zero]
  obtain ⟨p, hp, kernel_nonzero, p_j_eq_two_false⟩ := hL E' x'
  have h_not_in_ball : encode p ≤ B (G (c π)) := hp.trans ((hB _ : W _ ≤ B _).trans (power_bound_formula h_k_exists))
  obtain ⟨hfin, hcard⟩ := zero_set_finite_bounded S p x' kernel_nonzero
  rcases p_j_eq_two_false with h1 | h1
  · have hsub : {t | R π x t} ⊆ {t | p.val (cons_nat t x') = 0} := fun t ht => h1 t ((key t).1 ht)
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans h_not_in_ball)⟩
  · have hsub : {t | R π x t}ᶜ ⊆ {t | p.val (cons_nat t x') = 0} := fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using h_factorization_11.union (hfin.subset hsub).countable) not_countable_complex

end bounded_height_framework.algebraic_independence_bounding
