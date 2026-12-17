module
public import Proofs.height_scaling_subfield

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height Module MvPolynomial

variable {F : Type} [Field F] [CharZero F]

private theorem vec2_coe_compat (E : IntermediateField ℚ F) (a b : E) :
    (fun i => ((![a, b] i : E) : F)) = ![(a : F), (b : F)] := by
  funext i
  fin_cases i <;> rfl

private theorem eval_map_coe_compat (E : IntermediateField ℚ F) (p : MvPolynomial (Fin 2) E) (x : Fin 2 → E) :
    eval (fun i => (x i : F)) (p.map (algebraMap E F)) = (eval x p : F) := by
  rw [eval_map]
  have H := eval₂_comp_left (algebraMap E F) (RingHom.id E) x p
  simp only [RingHom.comp_id] at H
  exact H.symm

private theorem form_proportional_property_transfer (hR : coercion_compat_lift) (E : IntermediateField ℚ F) {δ : ℕ}
    (f : homogeneous_form_data F δ) (h : homogeneous_form_data E δ) (c : F) (hc : c ≠ 0)
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) : h.gaussian_space_structure ↔ f.gaussian_space_structure := by
  have H := hR F E δ f h c hc hf
  unfold homogeneous_form_data.gaussian_space_structure
  rw [H, H, H, vec2_coe_compat, vec2_coe_compat, vec2_coe_compat]
  simp

private theorem adjoin_of_adjoin_is_top_ultrafilter_height_main_assembly (S : Set F) :
    IntermediateField.adjoin ℚ (((↑) : IntermediateField.adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  congr 1
  ext x
  refine ⟨?_, fun hx => ⟨⟨x, IntermediateField.subset_adjoin ℚ S hx⟩, hx, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact hy

private theorem form_proportional_under_gl_transfer (E : IntermediateField ℚ F) {δ : ℕ} (f g' : homogeneous_form_data F δ) (h g : homogeneous_form_data E δ)
    (c : F) (M : GL (Fin 2) E) (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e)
    (hg : h.frobenius_data_unitary_approximation_setup g M) (hg' : f.frobenius_data_unitary_approximation_setup g' (Matrix.GeneralLinearGroup.map (algebraMap E F) M)) (e : Fin 2) :
    (g.form e).map (algebraMap E F) = C c * g'.form e := by
  have hinf : (Set.range (algebraMap E F)).Infinite :=
    Set.infinite_range_of_injective (algebraMap E F).injective
  refine funext_set (fun _ => Set.range (algebraMap E F)) (fun _ => hinf) fun y hy => ?_
  choose x hx using fun i => hy i (Set.mem_univ i)
  obtain rfl : y = fun i => (x i : F) := funext fun i => (hx i).symm
  set z := ((M⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).mulVec x with hz
  have hxz : x = (M : Matrix (Fin 2) (Fin 2) E).mulVec z := by
    rw [hz, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hh : (fun j => ((h.lift z j : E) : F)) = c • f.lift (fun i => (z i : F)) := by
    funext j
    simp only [homogeneous_form_data.lift, Pi.smul_apply, smul_eq_mul]
    rw [← eval_map_coe_compat, hf, eval_mul, eval_C]
  have hcoe : ∀ v : Fin 2 → E, (fun i => (((M : Matrix (Fin 2) (Fin 2) E).mulVec v i : E) : F)) =
      ((Matrix.GeneralLinearGroup.map (algebraMap E F) M : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F).mulVec (fun i => (v i : F)) := by
    intro v
    funext i
    exact RingHom.map_mulVec (algebraMap E F) _ v i
  rw [eval_map_coe_compat, eval_mul, eval_C]
  calc ((eval x (g.form e) : E) : F) = ((g.lift ((M : Matrix (Fin 2) (Fin 2) E).mulVec z) e : E) : F) := by
        rw [← hxz]; rfl
    _ = (((M : Matrix (Fin 2) (Fin 2) E).mulVec (h.lift z) e : E) : F) := by rw [hg z]
    _ = _ := congrFun (hcoe _) e
    _ = c * ((Matrix.GeneralLinearGroup.map (algebraMap E F) M : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F).mulVec (f.lift (fun i => (z i : F))) e := by
        rw [hh, Matrix.mulVec_smul]; rfl
    _ = c * g'.lift (((Matrix.GeneralLinearGroup.map (algebraMap E F) M : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F).mulVec (fun i => (z i : F))) e := by rw [hg']
    _ = c * eval (fun i => (x i : F)) (g'.form e) := by rw [← hcoe, ← hxz]; rfl

private theorem log_height_scales_by_degree_height_conjectures_and_cross_ratio (hL : log_height_scales_by_finrank_height_conjectures_and_cross_ratio) {K : Type} [Field K] [NumberField K]
    (E : IntermediateField ℚ K) {δ : ℕ} (f : homogeneous_form_data K δ) (h : homogeneous_form_data E δ) (c : K) (hc : c ≠ 0)
    (hf : ∀ e, (h.form e).map (algebraMap E K) = C c * f.form e) (m : Fin 2 × Fin (δ + 1) → Fin 2 →₀ ℕ) :
    logHeight (fun p => (f.form p.1).coeff (m p)) =
      finrank E K * logHeight (fun p => (h.form p.1).coeff (m p)) := by
  have H : (fun p => (f.form p.1).coeff (m p)) = c⁻¹ • fun p => (((h.form p.1).coeff (m p) : E) : K) := by
    funext p
    have hp := congrArg (fun q => q.coeff (m p)) (hf p.1)
    rw [coeff_map, coeff_C_mul] at hp
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (((h.form p.1).coeff (m p) : E) : K) = algebraMap E K ((h.form p.1).coeff (m p)) from rfl, hp,
      inv_mul_cancel_left₀ hc]
  rw [H, logHeight_smul_eq_logHeight _ (inv_ne_zero hc)]
  exact hL K E _ _

theorem implication_chain_prop_holds_height_conjectures_and_cross_ratio : implication_chain_root_equivalence := by
  intro hR hX hL K _ _ δ f c h exists_orthogonal_nilpotent_element hc hf
  have hpre := hR K _ δ f h c hc hf
  refine ⟨(form_proportional_property_transfer hR _ f h c hc hf).2 exists_orthogonal_nilpotent_element.1, fun g M hg hgf => ?_, ?_⟩
  · obtain ⟨g', hg'⟩ := hX K δ f (Matrix.GeneralLinearGroup.map (algebraMap _ K) M)
    have hgg' := form_proportional_under_gl_transfer _ f g' h g c M hf hg hg'
    have hle := exists_orthogonal_nilpotent_element.2 g' _ hg' ((form_proportional_property_transfer hR _ g' g c hc hgg').1 hgf)
    unfold homogeneous_form_data.size at hle ⊢
    rw [log_height_scales_by_degree_height_conjectures_and_cross_ratio hL _ f h c hc hf, log_height_scales_by_degree_height_conjectures_and_cross_ratio hL _ g' g c hc hgg'] at hle
    have hpos : (0 : ℝ) < finrank (IntermediateField.adjoin ℚ {t : K | f.has_degenerate_orbit ![t, 1]}) K := by
      exact_mod_cast Module.finrank_pos
    have := le_of_mul_le_mul_left (le_of_add_le_add_right hle) hpos
    linarith
  · have h_set_eq_singleton : {t : IntermediateField.adjoin ℚ {t : K | f.has_degenerate_orbit ![t, 1]} | h.has_degenerate_orbit ![t, 1]} =
        (↑) ⁻¹' {t : K | f.has_degenerate_orbit ![t, 1]} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hpre, vec2_coe_compat, IntermediateField.coe_one]
    rw [h_set_eq_singleton]
    exact adjoin_of_adjoin_is_top_ultrafilter_height_main_assembly _

end bounded_height_framework.height_conjectures_and_cross_ratio
