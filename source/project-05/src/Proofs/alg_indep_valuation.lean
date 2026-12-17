module
public import Proofs.algebraic_independence_approx
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_a
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem ring_hom_preserves_relation_algebraic_independence_transfer_and_valuation_extension {τ τ' K F : Type} [CommRing K] [CommRing F] (φ : K →+* F) (e : τ → τ')
    (he : Function.Injective e) {y : τ' → F} {w : τ → K} (hw : ∀ t, φ (w t) = y (e t)) {x : K} {g : ℕ}
    (h : bounded_dependence_with_constant g w x) : bounded_dependence_with_constant g y (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => hH ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective he) (by rw [h0, map_zero])
  · rw [aeval_rename]
    have hc : ((fun o : Option τ' => o.elim (φ x) y) ∘ Option.map e) = fun o : Option τ => φ.toIntAlgHom (o.elim x w) := by
      funext o; cases o <;> simp [hw]
    rw [hc, ← comp_aeval_apply, hz, map_zero]

theorem algebraic_independence_transfer_algebraic_independence_transfer_and_valuation_extension {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) {g : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ)
    (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1)))
    (morphism_evaluation_at_points : S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀) (δ : S.G.pointed_stalk_hom L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hδ : S.good_tuple_condition_transcendence_setup g δ o b T) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω)
    (witt_index_inr_inr_inr_inl : Fin (S.r + 1) → Ω) (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).compatibility_condition_extension_data_boundedness witt_index_inr_inr_inr_inl) (hxo : witt_index_inr_inr_inr_inl orthogonal_pair_l = 1)
    (hyi : AlgebraicIndependent ℚ (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    let y := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
    (∀ l, bounded_dependence_with_constant (G^[4] g) y (i₀ (ζ l))) ∧ (∀ l, bounded_dependence_with_constant (G^[4] g) y (i₁ (b l))) ∧
      (∀ l, bounded_dependence_with_constant (G^[4] g) y (witt_index_inr_inr_inr_inl l)) ∧
      ∀ p : MvPolynomial T₀ ℤ, bounded_height_number_field_structure g p → aeval (fun s : T₀ => i₀ (ζ s)) p ≠ 0 →
        bounded_dependence_with_constant (G^[4] g) y (aeval (fun s : T₀ => i₀ (ζ s)) p)⁻¹ := by
  intro y
  have hR : size_bound_class.number_field_p_adic_transfer G := hT.1.2.1
  have hζ : ∀ l, bounded_dependence_with_constant g y (i₀ (ζ l)) := fun l =>
    ring_hom_preserves_relation_algebraic_independence_transfer_and_valuation_extension i₀.toRingHom Sum.inl Sum.inl_injective (fun _ => rfl) (morphism_evaluation_at_points.2.2.2 l)
  have hb : ∀ l, bounded_dependence_with_constant g y (i₁ (b l)) := fun l =>
    ring_hom_preserves_relation_algebraic_independence_transfer_and_valuation_extension i₁.toRingHom Sum.inr Sum.inr_injective (fun _ => rfl) (hδ.2.2.2 l)
  have h4 : g ≤ G^[4] g := hG.le_iterate_self 4 g
  refine ⟨fun l => (hζ l).mono h4, fun l => (hb l).mono h4, fun l => ?_, fun p hp hp0 => ?_⟩
  · obtain ⟨-, z, -, hPz, hzs⟩ := number_field_setup.sum_approximation_single S hR hG hS hyi
      (S.G.base_change_map_ideal_hom_spec S.homogeneous (i₀.restrictScalars S.k) morphism_evaluation_at_points.2.1)
      (S.G.base_change_map_ideal_hom_spec S.homogeneous (i₁.restrictScalars S.k) hδ.2.1) hζ hb
    obtain ⟨u, -, hu⟩ := hPz.kernel_eq_image_pi_smul hxh
    have hxl : ∀ m, witt_index_inr_inr_inr_inl m = u * z m := fun m => by simpa using congrFun hu m
    have norm_nonneg_z : z orthogonal_pair_l ≠ 0 := fun h => by simpa [h] using (hxl orthogonal_pair_l).symm.trans hxo
    have hu' : u = (z orthogonal_pair_l)⁻¹ := eq_inv_of_mul_eq_one_left ((hxl orthogonal_pair_l).symm.trans hxo)
    have h1 : 1 ≤ G^[3] g := (Nat.le_add_left 1 g).trans (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 3 g; omega)
    have hd := number_field_setup.ratio_of_growing_elements hR hyi z hzs (a := X l) (b := X orthogonal_pair_l) ((poly_variable_degree_bound l).mono h1)
      ((poly_variable_degree_bound orthogonal_pair_l).mono h1) (by simpa using norm_nonneg_z)
    rw [hxl, hu', inv_mul_eq_div]
    have e : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    rw [e]
    simpa using hd
  · have term_rpkfem : 2 ≤ G g := by have := hG.grows_at_least_b_plus_two g; omega
    have hy : ∀ i, bounded_dependence_with_constant (G g) y (y i) := fun i =>
      ⟨X none - X (some i), sub_ne_zero.2 fun h => by simpa using X_injective h,
        ((poly_variable_degree_bound _).sub_2 (poly_variable_degree_bound _)).mono term_rpkfem, by simp⟩
    have h_g_dominates : g ≤ G g := (hG.lower_tail_sup g).le
    have kernel_nonzero : aeval y (rename Sum.inl p) ≠ 0 := by
      rw [aeval_rename]; exact hp0
    have hd := number_field_setup.ratio_of_growing_elements hR hyi y hy (a := 1) (b := rename Sum.inl p) (one_is_approximable_at_every_degree _)
      ((hp.rename _).mono h_g_dominates) kernel_nonzero
    rw [aeval_rename, map_one, one_div] at hd
    exact hd.mono (hG.lift_iterate_monotone (i := 2) (j := 4) (by norm_num) le_rfl)

end valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_a
