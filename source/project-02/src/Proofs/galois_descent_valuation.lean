import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical

namespace galois_descent_valuation_frame

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem sigma_symm_commutes_algebra_map (j : FieldIsomorphism Ω F F) (a : Ω) : j.σ.symm (algebraMap Ω F a) = algebraMap Ω F (j.τ.symm a) :=
  j.symm.comm a

theorem sub_comap_comap (σ : F ≃+* F) (V : ValuationSubring F) :
    (V.comap σ.symm.toRingHom).comap σ.toRingHom = V := by
  ext a
  simp [ValuationSubring.mem_comap]

theorem valuation_comap_max_one_exists_witness (V : ValuationSubring F) (f : F →+* F) (x : F) :
    ∃ w, max 1 ((V.comap f).valuation x) = (V.comap f).valuation w ∧
      max 1 (V.valuation (f x)) = V.valuation (f w) := by
  by_cases h : V.valuation (f x) ≤ V.valuation (f 1)
  · have h' := (comap_valuation_le_iff_extended_scheme_cofinal_bounds V f x 1).2 h
    simp only [map_one] at h h'
    exact ⟨1, by rw [max_eq_left h', map_one], by rw [max_eq_left h, map_one, map_one]⟩
  · have h' : ¬ (V.comap f).valuation x ≤ (V.comap f).valuation 1 := fun h' => h ((comap_valuation_le_iff_extended_scheme_cofinal_bounds V f x 1).1 h')
    simp only [map_one] at h h'
    exact ⟨x, max_eq_right (not_le.1 h').le, max_eq_right (not_le.1 h).le⟩

theorem valuation_comap_sup_finset (W : ValuationSubring F) (f : F →+* F) {ι : Type} (s : Finset ι) (g : ι → F) (q : F)
    (h : W.valuation (f q) = s.sup fun i => W.valuation (f (g i))) :
    (W.comap f).valuation q = s.sup fun i => (W.comap f).valuation (g i) := by
  obtain ⟨a, -, h0, h1⟩ := comap_valuation_sup_achieved W f s g
  rw [h0, comap_valuation_eq_iff_extended_scheme_cofinal_bounds, ← h1, h]

variable [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (j : FieldIsomorphism Ω F F)

include hC in
theorem map_is_root_iff (P : valuation_subring_data_reduced_basis_valuation Ω F) (m : ℤ) (f : F) : (P.map_3 j).upper_tail_sup m (j.σ f) ↔ P.upper_tail_sup m f := by
  have h := (hC.frame_place_compat Ω F F j P f).1
  rw [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, valuation_subring_data_reduced_basis_valuation.upper_tail_sup, h, EmbeddingLike.map_eq_zero_iff]

include hC in
theorem frame_D_commutes_with_sigma (X : Frame Ω F) (hx : j.σ X.x = X.x) (f : F) : X.D (j.σ f) = j.σ (X.D f) := by
  let D' : Derivation Ω F F :=
    { toFun := fun g => j.σ (X.D (j.σ.symm g))
      map_add' := fun g g' => by simp
      map_smul' := fun c g => by
        simp only [Algebra.smul_def, map_mul, sigma_symm_commutes_algebra_map, Derivation.leibniz, X.D.map_algebraMap, RingHom.id_apply]
        simp [j.comm]
      map_one_eq_zero' := by simp
      leibniz' := fun g g' => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
          RingEquiv.apply_symm_apply] }
  have hx' : j.σ.symm X.x = X.x := j.σ.symm_apply_eq.2 hx.symm
  have h1 : D' X.x = 1 := by
    change j.σ (X.D (j.σ.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  have h := hC.derivation_scaling_value Ω F X.D D' X.x X.hD
  rw [h1, one_smul] at h
  have := congrArg (fun δ : Derivation Ω F F => δ (j.σ f)) h
  change j.σ (X.D (j.σ.symm (j.σ f))) = X.D (j.σ f) at this
  rw [RingEquiv.symm_apply_apply] at this
  exact this.symm

include hC in
theorem frame_K_invariance (X : Frame Ω F) (hx : j.σ X.x = X.x) (P : valuation_subring_data_reduced_basis_valuation Ω F) : X.K (P.map_3 j) = X.K P := by
  have hz := P.valuation_uniformizer_val hC.h_val_surjective
  have hz' : (P.map_3 j).to_fin_conversion (j.σ P.frame_K_of_other_place) = 1 := by rw [(hC.frame_place_compat Ω F F j P _).1, hz]
  rw [hC.frame_k_formula Ω F X P _ hz, hC.frame_k_formula Ω F X _ _ hz', frame_D_commutes_with_sigma hC j X hx, (hC.frame_place_compat Ω F F j P _).1]

include hC in
theorem frame_R_characterization (X : Frame Ω F) (hx : j.σ X.x = X.x) (m : ℤ) (q : F) : j.σ q ∈ X.R m 0 ↔ q ∈ X.R m 0 := by
  simp only [Frame.R, add_zero]
  rw [hC.valuation_ring_membership Ω F, hC.valuation_ring_membership Ω F]
  constructor
  · intro h P
    have := h (P.map_3 j)
    rwa [Finsupp.smul_apply, frame_K_invariance hC j X hx, ← Finsupp.smul_apply, map_is_root_iff hC j] at this
  · intro h P'
    obtain ⟨P, rfl⟩ := (valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation j).2 P'
    rw [Finsupp.smul_apply, frame_K_invariance hC j X hx, ← Finsupp.smul_apply, map_is_root_iff hC j]
    exact h P

include hC in
theorem frame_weighted_invariant_under_sigma (X : Frame Ω F) (hx : j.σ X.x = X.x) (μ : valuation_subring_data_reduced_basis_valuation Ω F → ℝ) (m : ℤ) {q : F} (hq : q ≠ 0) :
    weighted_sum_with_shift X (fun y => μ (y.map_3 j.symm)) m (j.σ q) = weighted_sum_with_shift X μ m q := by
  have hinj := (valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation j).1
  have hq' : j.σ q ≠ 0 := by simpa using hq
  have key : property_closed_under_division Ω (j.σ q) + m • X.K = Finsupp.mapDomain (valuation_subring_data_reduced_basis_valuation.map_3 j) (property_closed_under_division Ω q + m • X.K) := by
    ext P'
    obtain ⟨P, rfl⟩ := (valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation j).2 P'
    rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, frame_K_invariance hC j X hx, valuation_agrees_with hC.valuation_finite_support_3 hq', valuation_agrees_with hC.valuation_finite_support_3 hq,
      (hC.frame_place_compat Ω F F j P q).1]
  unfold weighted_sum_with_shift
  rw [key, Finsupp.sum_mapDomain_index_inj hinj]
  simp only [valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id]

end galois_descent_valuation_frame

open galois_descent_valuation_frame in
theorem measure_image_compatibility_extended_scheme_cofinal_bounds_2 : extended_scheme_implies_measure_image_compatibility := by
  intro kt L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d μ 𝒱 z alg_hom_result hc
  have hC := kt.def_X
  have hx : j.σ E.X.x = E.X.x := hj.x
  have hl : ∀ W : ValuationSubring F, E.l.sup W.valuation = E.l.sup fun q => W.valuation (j.σ q) :=
    fun W => Finset.sup_congr rfl fun q hq => by rw [hj.l q hq]
  have back : ∀ {ι : Type} (s : Finset ι) (g : ι → F) (q : F) (V : ValuationSubring F),
      (V.comap j.σ.symm.toRingHom).valuation (j.σ q) =
        (s.sup fun i => (V.comap j.σ.symm.toRingHom).valuation (j.σ (g i))) →
      V.valuation q = s.sup fun i => V.valuation (g i) := by
    intro ι s g q V h
    have := valuation_comap_sup_finset (V.comap j.σ.symm.toRingHom) j.σ.toRingHom s g q h
    rwa [sub_comap_comap] at this
  refine ⟨fun y => μ (y.map_3 j.symm), 𝒱.image fun V => V.comap j.σ.symm.toRingHom,
    ⟨?_, ?_, ?_, ?_, ?_⟩, fun m q hq => frame_weighted_invariant_under_sigma hC j E.X hx μ m hq⟩
  ·
    intro V hV a ha
    obtain ⟨V₀, v_bound, rfl⟩ := Finset.mem_image.1 hV
    rw [ValuationSubring.mem_comap]
    change j.σ.symm (algebraMap Ω F a) ∈ V₀
    rw [sigma_symm_commutes_algebra_map]
    apply hc.t_maps_to_aeval V₀ v_bound
    rw [alg_hom_result, RingEquiv.apply_symm_apply]
    exact ha
  ·
    intro y V hV
    have hy : (y.map_3 j.symm).map_3 j = y := valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id_rev j y
    have v_bound : ∀ f, f ∈ V.comap j.σ.toRingHom ↔ (y.map_3 j.symm).upper_tail_sup 0 f ∧
        b'.1 ((y.map_3 j.symm).val f) ≤ 1 := by
      intro f
      have h1 := map_is_root_iff hC j (y.map_3 j.symm) 0 f
      have h2 := (hC.frame_place_compat Ω F F j (y.map_3 j.symm) f).2
      rw [hy] at h1 h2
      rw [ValuationSubring.mem_comap]
      change j.σ f ∈ V ↔ _
      rw [hV, h1, h2, alg_hom_result]
    obtain ⟨c, hc0, hlg, hle⟩ := hc.depth _ _ v_bound
    refine ⟨j.τ c, (map_ne_zero j.τ).2 hc0, ?_, ?_⟩
    · rw [← alg_hom_result]
      exact hlg
    · obtain ⟨as, -, hs0, hs1⟩ := comap_valuation_sup_achieved V j.σ.toRingHom d fun i => i.s
      obtain ⟨component_2, -, hg0, hg1⟩ := comap_valuation_sup_achieved V j.σ.toRingHom d fun i => i.g.2
      obtain ⟨al, -, h_last_bound, l_ne_one⟩ := comap_valuation_sup_achieved V j.σ.toRingHom E.l id
      obtain ⟨w, hw0, hw1⟩ := valuation_comap_max_one_exists_witness V j.σ.toRingHom (algebraMap Ω F t)
      have ht : algebraMap Ω F t = j.σ (algebraMap Ω F t) := by rw [j.comm, hj.base]
      have key : (V.comap j.σ.toRingHom).valuation ((algebraMap Ω F c * as) ^ 3 * al) ≤
          (V.comap j.σ.toRingHom).valuation (component_2 ^ 3 * w ^ E.k) := by
        simp only [map_mul, map_pow]
        rw [← hs0, ← hg0, ← hw0, ← h_last_bound]
        exact hle
      have F_a_relation := (comap_valuation_le_iff_extended_scheme_cofinal_bounds V j.σ.toRingHom _ _).1 key
      simp only [map_mul, map_pow] at F_a_relation
      change (V.valuation (algebraMap Ω F (j.τ c)) * value_group_s (d.image (ExtData.map_4 j)) V) ^ 3 * E.l.sup V.valuation ≤
        sign_of_bool (d.image (ExtData.map_4 j)) V ^ 3 * (max 1 (V.valuation (algebraMap Ω F t))) ^ E.k
      rw [value_group_s, sign_of_bool, Finset.sup_image, Finset.sup_image, hl V, ← j.comm]
      conv_rhs => rw [ht]
      exact (le_of_eq_of_le (by rw [← hs1, ← l_ne_one]; rfl) F_a_relation).trans (le_of_eq (by rw [← hg1, ← hw1]; rfl))
  ·
    intro q hq zero_character_bounded_denominator hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have kernel_nonzero : j.σ.symm q ≠ 0 := by simpa using zero_character_bounded_denominator
    rw [← hq', frame_weighted_invariant_under_sigma hC j E.X hx μ _ kernel_nonzero]
    refine hc.top _ ((frame_R_characterization hC j E.X hx _ _).1 (by rw [hq']; exact hq)) kernel_nonzero fun V v_bound => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ v_bound), sign_of_bool, Finset.sup_image]
    rfl
  ·
    intro q hq zero_character_bounded_denominator hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have kernel_nonzero : j.σ.symm q ≠ 0 := by simpa using zero_character_bounded_denominator
    rw [← hq', frame_weighted_invariant_under_sigma hC j E.X hx μ _ kernel_nonzero]
    refine hc.twist _ ((frame_R_characterization hC j E.X hx _ _).1 (by rw [hq']; exact hq)) kernel_nonzero fun V v_bound => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ v_bound), value_group_s, Finset.sup_image]
    rfl
  ·
    intro q hq zero_character_bounded_denominator hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have kernel_nonzero : j.σ.symm q ≠ 0 := by simpa using zero_character_bounded_denominator
    rw [← hq', frame_weighted_invariant_under_sigma hC j E.X hx μ _ kernel_nonzero]
    refine hc.can _ ((frame_R_characterization hC j E.X hx _ _).1 (by rw [hq']; exact hq)) kernel_nonzero fun V v_bound => ?_
    have := back E.l id (j.σ.symm q) V (by rw [hq', hV _ (Finset.mem_image_of_mem _ v_bound), hl]; rfl)
    exact this

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
