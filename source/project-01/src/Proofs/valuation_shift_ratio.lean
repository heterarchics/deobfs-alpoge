import Proofs.diophantine_axiom_framework

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems

namespace polynomial_nor_bound

theorem up {N n a : ℕ} {L k : Type} [CommRing L] [Field k] {e : ℕ} (f : ℕ) {δ : atom_collection N n a L} {φ : L →+* k}
    {x : Fin N → k} {w : Fin (n + 1) → Fin N → k} {c : k} (h : Val e δ φ x w c) :
    Val (e + f) (fun l S => X l ^ f * δ l S) φ x w c := by
  intro l S
  rw [eval₂_mul, eval₂_pow, eval₂_X, h l S]
  ring

theorem computable_binary_composition_computable_function_closure_5 (full_closure_structure_instance : diophantine_hypotheses) (vb : valuation_axiom_system) (hc : proportional_mod_ideal) {N n d a b e f : ℕ} {L : Type} [Field L] {J : Ideal (exponential_map_posdef N L)}
    {β δ : atom_collection N n a L} (hs : saturation_2 J = J) (hM : entropy_axioms_full n d a b J) (h1 : exists_good_kahler_form n a b e J β)
    (h2 : exists_good_kahler_form n a b f J δ) : ∃ c₀ : L, ∀ (k : Type) [Field k] (φ : L →+* k) x w c c', is_pull_family J φ x →
      LinearIndependent k w → Val e β φ x w c → Val f δ φ x w c' → c' = φ c₀ * c := by
  obtain ⟨P, hP, hPJ, -⟩ := hM.integral L (RingHom.id L)
  have fiber_product_construction : (map (RingHom.id L) : exponential_map_posdef N L →+* exponential_map_posdef N L) = RingHom.id _ := RingHom.ext map_id
  rw [fiber_product_construction, Ideal.map_id] at hPJ
  have p_mem_iff : ∀ p, p ∈ P ↔ p ∈ J := fun p => by
    rw [hPJ]
    conv_rhs => rw [← hs]
    rfl
  obtain ⟨c₀, reduction_coordinate_height_dichotomy⟩ := hc N n d a b L (Fin N × (Fin a → Fin (n + 1) → Fin N)) J (fun i => X i.1 ^ e * δ i.1 i.2)
    (fun i => X i.1 ^ f * β i.1 i.2) (e + f + a * (n + 1) + b) hM (fun i => by
      constructor
      · have h := ((isHomogeneous_X L i.1).pow e).mul (h2.1 i.1 i.2)
        convert h using 1
        ring
      · have h := ((isHomogeneous_X L i.1).pow f).mul (h1.1 i.1 i.2)
        convert h using 1
        ring) (fun i j => by
      rw [← hs]
      intro l
      obtain ⟨r, hr⟩ := (full_closure_structure_instance.sat N L J).2.2.2.2.1 (X i.1 ^ e * δ i.1 i.2 * (X j.1 ^ f * β j.1 j.2) -
        X j.1 ^ e * δ j.1 j.2 * (X i.1 ^ f * β i.1 i.2)) (fun k _ φ x hx => by
          obtain ⟨w, c, period_matrix_col0, period_matrix_col1, -, ratio_le_sum_cross⟩ := h1.2 k φ x hx.1 hx.2
          obtain ⟨c', -, hv'⟩ := ((vb N n a f L k δ φ x w).2.2 b J h2).2 hx ⟨period_matrix_col0, period_matrix_col1⟩
          simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, ratio_le_sum_cross, hv' i.1 i.2, hv' j.1 j.2]
          ring) l
      refine ⟨1, ?_⟩
      rw [pow_one]
      exact (p_mem_iff _).1 (hP.mem_of_pow_mem r ((p_mem_iff _).2 hr))) (fun k _ φ x hx => by
      by_contra h0
      push Not at h0
      obtain ⟨w, c, period_matrix_col0, period_matrix_col1, hc0, ratio_le_sum_cross⟩ := h1.2 k φ x hx.1 hx.2
      refine hc0 ((vb N n a (e + f) L k (fun l S => X l ^ f * β l S) φ x w).2.1 hx.1 period_matrix_col0 c 0 (up f ratio_le_sum_cross) fun l S => ?_)
      rw [h0 (l, S)]
      ring)
  refine ⟨c₀, fun k _ φ x w c c' hx hw ratio_le_sum_cross hv' => ?_⟩
  refine (vb N n a (f + e) L k (fun l S => X l ^ e * δ l S) φ x w).2.1 hx.1 hw _ _ (up e hv') fun l S => ?_
  have h7 := hx.2 _ (reduction_coordinate_height_dichotomy (l, S))
  rw [eval₂_sub, sub_eq_zero] at h7
  rw [h7, eval₂_mul, eval₂_C, up f ratio_le_sum_cross l S]
  ring

end polynomial_nor_bound

theorem valuation_implication_chain_ideal_saturation_main_theorems : diophantine_hypotheses → valuation_axiom_system → proportional_mod_ideal → most_zeros_in_height_bound := by
  intro full_closure_structure_instance vb hc N n d a b e e' A L _ _ ι I I' γ γ' g h1 h2 hM left_kernel_of_one_minus_eps
  have pt : ∀ (I : Ideal (exponential_map_posdef N A)) (k : Type) [Field k] (φ : L →+* k) x,
      (is_pull_family (saturation_2 (I.map (map ι))) φ x ↔ is_pull_family I (φ.comp ι) x) ∧
        (is_pull_family I (φ.comp ι) x → base_to_add_hom (saturation_2 (I.map (map ι))) φ x = base_to_add_hom I (φ.comp ι) x) := by
    intro I k _ φ x
    have s1 := (full_closure_structure_instance.sat N L (I.map (map ι))).2.2.2.1 k φ x
    have s2 := ((full_closure_structure_instance.sat N A I).2.2.2.2.2.2 L ι).2.1 k φ x
    exact ⟨s1.1.trans s2.1, fun h => (s1.2 (s2.1.2 h)).trans (s2.2 h)⟩
  have can : ∀ (I : Ideal (exponential_map_posdef N A)) (e : ℕ) (γ : atom_collection N n a A), exists_good_kahler_form n a b e I γ →
      exists_good_kahler_form n a b e (saturation_2 (I.map (map ι))) fun l S => map ι (γ l S) := fun I e γ h =>
    ((full_closure_structure_instance.sat N L _).2.2.2.2.2.1 n a b e _).2 (((full_closure_structure_instance.sat N A I).2.2.2.2.2.2 L ι).2.2.1 n a b e γ h)
  have val : ∀ (e : ℕ) (γ : atom_collection N n a A) (k : Type) [Field k] (φ : L →+* k) x w c,
      Val e (fun l S => map ι (γ l S)) φ x w c ↔ Val e γ (φ.comp ι) x w c := by
    intro e γ k _ φ x w c
    simp only [Val, eval₂_map]
  obtain ⟨f, δ, h3, h4⟩ := (full_closure_structure_instance.gl_action_preserves_val N n a b L _ g).1 e' _ (can I' e' γ' h2)
  rw [← left_kernel_of_one_minus_eps] at h3
  obtain ⟨c₀, h5⟩ := polynomial_nor_bound.computable_binary_composition_computable_function_closure_5 full_closure_structure_instance vb hc (full_closure_structure_instance.sat N L _).2.1 hM (can I e γ h1) h3
  refine ⟨c₀, fun k _ φ x w hx hw => ?_⟩
  have mv := (full_closure_structure_instance.move N L (saturation_2 (I'.map (map ι))) g).2.2.2.2.2.2.1 k φ x
  rw [← left_kernel_of_one_minus_eps] at mv
  have hx1 := (pt I k φ x).1.2 hx
  have hx' := (pt I' k φ _).1.1 (mv.1.1 hx1)
  have hu : IsUnit (g.val.map φ) := g.isUnit.map φ.mapMatrix
  have hi : Function.Injective (g.val.map φ).mulVecLin := Matrix.mulVec_injective_iff_isUnit.2 hu
  have hw' : matrix_submodule_retraction I' (φ.comp ι) ((g.val.map φ).mulVec x) fun i => (g.val.map φ).mulVec (w i) := by
    refine ⟨hw.1.map' (g.val.map φ).mulVecLin (LinearMap.ker_eq_bot.2 hi), ?_⟩
    ext y
    obtain ⟨z, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu y
    rw [← (pt I' k φ _).2 hx', ← mv.2, (pt I k φ x).2 hx, ← hw.2, SetLike.mem_coe, SetLike.mem_coe,
      ← Submodule.apply_mem_span_image_iff_mem_span (x := z) hi, ← Set.range_comp]
    rfl
  refine ⟨hx', hw', fun c ratio_le_sum_cross => ?_⟩
  obtain ⟨c', -, hv'⟩ := ((vb N n a e' A k γ' (φ.comp ι) _ _).2.2 b I' h2).2 hx' hw'
  rw [← h5 k φ x w c c' hx1 hw.1 ((val e γ k φ x w c).2 ratio_le_sum_cross) (h4 k φ x w c' ((val e' γ' k φ _ _ c').2 hv'))]
  exact hv'

end ideal_saturation_main_theorems
