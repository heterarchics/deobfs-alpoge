import Proofs.hensel_dvr_implications

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.submodule_stability_endomorphism

variable {K L : Type} [Field K] [CommRing L] [Algebra K L]

private def submodule_multiplication_endomorphism (W : Submodule K L) (A : Subalgebra K L) (h_w_bound_2 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W)
    (f : A) : W →ₗ[K] W where
  toFun q := ⟨f * q, h_w_bound_2 f f.2 q q.2⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_smul_comm]

theorem submodule_equality_via_finite_span (W Z : Submodule K L) (A : Subalgebra K L) (B : Set L) (hB : B.Finite)
    (h_wronskian_vanish : B ⊆ W) (hW : W ≤ Z ⊔ Submodule.span K B) (hZW : Z ≤ W)
    (h_w_bound_2 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W) (h_free_eval : ∀ f ∈ A, ∀ q ∈ Z, f * q ∈ Z)
    (h_normal_form : ∀ f ∈ A, f ≠ 0 → ∀ q ∈ W, ∃ q' ∈ W, f * q' - q ∈ Z) (hA : ¬ Module.Finite K A) :
    W ≤ Z := by
  set Z' : Submodule K W := Z.comap W.subtype
  set term_index_type : Set W := {x | (x : L) ∈ B}
  have hBs : term_index_type.Finite := hB.preimage (Subtype.val_injective.injOn)
  have h_deformation : Submodule.span K (Z'.mkQ '' term_index_type) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x⟩ -
    obtain ⟨z, hz, y, hy, hxy⟩ := Submodule.mem_sup.mp (hW x.2)
    have hyx : y = (x : L) - z := by rw [← hxy]; ring
    have hy_witness : y ∈ W := hyx ▸ W.sub_mem x.2 (hZW hz)
    have h_zero_locus_prop : W.subtype '' term_index_type = B := by
      ext b
      exact ⟨fun ⟨c, hc, hcb⟩ => hcb ▸ hc, fun hb => ⟨⟨b, h_wronskian_vanish hb⟩, hb, rfl⟩⟩
    have hy' : y ∈ (Submodule.span K term_index_type).map W.subtype := by
      rw [← Submodule.span_image, h_zero_locus_prop]; exact hy
    obtain ⟨y', hy'_membership, h_y'_prop⟩ := hy'
    have hx : Z'.mkQ x = Z'.mkQ y' := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      show ((x - y' : W) : L) ∈ Z
      have : ((x - y' : W) : L) = z := by
        simp only [Submodule.coe_sub]; rw [show (y' : L) = y from h_y'_prop, hyx]; ring
      rw [this]; exact hz
    change Z'.mkQ x ∈ _
    rw [hx, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hy'_membership
  have : Module.Finite K (W ⧸ Z') := by
    rw [Module.finite_def, ← h_deformation]
    exact Submodule.fg_span (hBs.image _)
  let Ψ : A →ₗ[K] Module.End K (W ⧸ Z') :=
    { toFun := fun f => Z'.mapQ Z' (submodule_multiplication_endomorphism W A h_w_bound_2 f) (fun q hq => h_free_eval f f.2 q hq)
      map_add' := fun f g => by
        ext q
        simp [submodule_multiplication_endomorphism, add_mul]
        rfl
      map_smul' := fun c f => by
        ext q
        simp [submodule_multiplication_endomorphism]
        rfl }
  have existence_of_differentiable_determinant_function : LinearMap.ker Ψ ≠ ⊥ := by
    intro h
    exact hA (Module.Finite.of_injective Ψ (LinearMap.ker_eq_bot.mp h))
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot existence_of_differentiable_determinant_function
  intro q hq
  obtain ⟨q', weight_bounded, hq'⟩ := h_normal_form f f.2 (by simpa using rational_in_zmultiples_implies_zero) q hq
  have h0 : Ψ f (Z'.mkQ ⟨q', weight_bounded⟩) = 0 := by rw [LinearMap.mem_ker.mp hf]; rfl
  have hfq : f * q' ∈ Z := by
    have := (Submodule.Quotient.mk_eq_zero Z').mp h0
    simpa [Z', Submodule.mem_comap, submodule_multiplication_endomorphism] using this
  simpa using Z.sub_mem hfq hq'

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.submodule_stability_endomorphism
