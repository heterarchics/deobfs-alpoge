import Proofs.trunc_homogeneous_eval

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open NumberField Module Height V.extended_scheme_height_properties

namespace main_conjecture_hypotheses_conjunction

theorem discr_log_bound_field_extension_transfer (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem logHeight_cons_inequality {F : Type} [Field F] [NumberField F] {N : ℕ} (y : Fin N → F) (t : F) {b : Fin N}
    (hb : y b ≠ 0) : logHeight y ≤ logHeight (Fin.cons 1 (Fin.cons t ((y b)⁻¹ • y)) : Fin (N + 1 + 1) → F) := by
  rw [← logHeight_smul_eq_logHeight y (inv_ne_zero hb)]
  have e : (y b)⁻¹ • y = (Fin.cons 1 (Fin.cons t ((y b)⁻¹ • y)) : Fin (N + 1 + 1) → F) ∘ fun j => j.succ.succ := by
    funext j
    simp
  rw [e]
  exact logHeight_comp_le _ _

end main_conjecture_hypotheses_conjunction

open main_conjecture_hypotheses_conjunction in
theorem main_conjecture_prop_holds : main_conjecture_hypotheses_conjunction := by
  intro _ h_etale_field hDL h_tl_upper_bound hS bound_result hPG
  obtain ⟨E, hE, h_cond_sat⟩ := trunc_condition_satisfiable hDL h_tl_upper_bound
  obtain ⟨c, hc, P, hP, hPs⟩ := hS
  let Q : ((ℕ × signed_nat_list × List signed_nat_list × List signed_nat_list) × ℕ) × (List ℕ × ℕ) → Prop := fun q =>
    ∀ b < q.1.1.1, P ((q.1.1.1 + 1, E (q.1.1, b)), q.2.1.getD b 0) ∧ c (q.2.1.getD b 0) q.1.2 ≤ q.2.2
  have hgd : Computable fun r : (((ℕ × signed_nat_list × List signed_nat_list × List signed_nat_list) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      r.1.2.1.getD r.2 0 :=
    (Primrec.list_getD 0).to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have pair_fst_arg : Computable fun r : (((ℕ × signed_nat_list × List signed_nat_list × List signed_nat_list) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      ((r.1.1.1.1 + 1, E (r.1.1.1, r.2)), r.1.2.1.getD r.2 0) :=
    ((Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))).pair
      (hE.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))).pair hgd
  have hQ : REPred Q :=
    h_etale_field.h_repred_bounded (P := fun r : (((ℕ × signed_nat_list × List signed_nat_list × List signed_nat_list) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      P ((r.1.1.1.1 + 1, E (r.1.1.1, r.2)), r.1.2.1.getD r.2 0) ∧ c (r.1.2.1.getD r.2 0) r.1.1.2 ≤ r.1.2.2)
      (n := fun q => q.1.1.1) (h_etale_field.and (h_etale_field.comp hP pair_fst_arg) (ComputablePred.to_re (computable_pred_nat_le_number_field_bounds_and_homogeneous_components
        (hc.comp hgd (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
  obtain ⟨g, hg, h_last_hyp⟩ := h_etale_field.choice hQ
  refine ⟨fun a => (g a).map Prod.snd, hg.map (Computable.snd.comp Computable.snd), ?_⟩
  intro N w G H θ hw hθ hG hH hyp d
  have hgen : ∀ b < N, ∃ s, P ((N + 1, E ((N, w, G, H), b)), s) := fun b hb =>
    (hPs (N + 1) (E ((N, w, G, H), b))).2 fun x hx =>
      main_result_number_field_bounds_and_homogeneous_components bound_result hPG hDL h_tl_upper_bound hw hθ hG hH hyp hb ((h_cond_sat _ x).mpr hx)
  choose s hs using fun b : Fin N => hgen b b.2
  have hex : Q (((N, w, G, H), d), (List.ofFn s, ∑ b : Fin N, c (s b) d)) := by
    intro b hb
    dsimp only
    have e : (List.ofFn s).getD b 0 = s ⟨b, hb⟩ := by simp [List.getD_eq_getElem?_getD, hb]
    rw [e]
    exact ⟨hs ⟨b, hb⟩, Finset.single_le_sum (f := fun b => c (s b) d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)⟩
  have hdom : (g ((N, w, G, H), d)).Dom := (h_last_hyp _).2 ⟨_, hex⟩
  have hp := Part.get_mem hdom
  set p := (g ((N, w, G, H), d)).get hdom
  have hQp := (h_last_hyp _).1 p hp
  refine ⟨p.2, Part.mem_map Prod.snd hp, ?_⟩
  intro F _ _ t hd ht y hy
  obtain ⟨h_y_property, h_witness_13⟩ := hy
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (discr_log_bound_field_extension_transfer F)
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨hPb, hcb⟩ := hQp b b.2
  obtain ⟨σ, hσ⟩ := fiber_card_injection_exists (F := F) (t := t) (θ := θ) hw (by rw [aeval_X_eq_val]; exact ht) (by rw [aeval_X_eq_val]; exact hθ)
  set y' : Fin (N + 1) → F := Fin.cons t ((y b)⁻¹ • y) with hy'
  set zc : Fin N → ℂ := (σ (y b))⁻¹ • (σ ∘ y) with coeff_complex_height_bound
  let x : ℕ → ℂ := fun i => if h : i < N + 1 then σ (y' ⟨i, h⟩) else 0
  have hx0 : x 0 = σ t := by simp [x, y']
  have hxs : ∀ j : Fin N, x (j + 1) = zc j := fun j => by
    have hj : (j : ℕ) + 1 < N + 1 := by omega
    simp only [x, hj, ↓reduceDIte]
    show σ (y' j.succ) = _
    simp [y', zc, map_inv₀]
  have pred_trace : trunc N x = scaled_base_point θ zc := by
    rw [trunc_eq_cons, hx0, hσ]
    congr 1
    funext j
    exact hxs j
  have is_unit_preserved_under_ring_map : ∀ e : signed_nat_list, e.val (scaled_base_point θ (σ ∘ y)) = σ (e.val (scaled_base_point t y)) := fun e => by
    rw [ring_hom_commutes_with_poly_eval_alt]
    congr 1
    funext i
    rw [Function.comp_apply, prepend_get_map _ (map_zero σ), hσ]
  have decomp_partition : σ (y b) ≠ 0 := (map_ne_zero σ).mpr hb
  have h_map_ne_zero : σ ∘ y = σ (y b) • zc := by
    funext j
    simp only [coeff_complex_height_bound, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ decomp_partition, one_mul]
  have witness_exists_4 : zc ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G := hG _ _ fun e he => by
    show e.val (scaled_base_point θ (σ ∘ y)) = 0
    rw [is_unit_preserved_under_ring_map, show e.val (scaled_base_point t y) = 0 from h_y_property e he, map_zero]
  have h_mem_9 : ∃ e ∈ H, e.val (scaled_base_point θ zc) ≠ 0 := by
    by_contra h
    push Not at h
    have h' := hH (σ (y b)) zc h
    rw [← h_map_ne_zero] at h'
    exact h_witness_13 fun e he => (map_eq_zero σ).mp ((is_unit_preserved_under_ring_map e).symm.trans (h' e he))
  have hx : filtration_data_structure_submodule_filtration_floor_decomposition ((N, w, G, H), b) x := by
    show (w.val fun _ => x 0) = 0 ∧ (∀ e ∈ G, e.val (trunc N x) = 0) ∧ (∃ e ∈ H, e.val (trunc N x) ≠ 0) ∧
      x (b + 1) = 1
    rw [pred_trace, hx0, hσ, hxs b]
    exact ⟨hθ, witness_exists_4, h_mem_9, by simp [zc, decomp_partition]⟩
  have ideal_restriction_norm_bound := (hPs (N + 1) (E ((N, w, G, H), b))).1 _ hPb x ((h_cond_sat _ x).mp hx) F σ y'
    fun j => by simp only [x, j.2, ↓reduceDIte, Fin.eta]
  rw [hd] at ideal_restriction_norm_bound
  calc logHeight y ≤ logHeight (Fin.cons 1 y' : Fin (N + 1 + 1) → F) := logHeight_cons_inequality y t hb
    _ ≤ _ := ideal_restriction_norm_bound
    _ ≤ p.2 * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (discr_log_bound_field_extension_transfer F)

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
