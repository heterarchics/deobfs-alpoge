import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



open CategoryTheory AlgebraicGeometry KaehlerDifferential

namespace implication_chain_result

lemma geometrically_integral_implies_connected {X Y : Scheme.{0}} (f : X ⟶ Y) [GeometricallyIntegral f] :
    GeometricallyConnected f :=
  ⟨fun _ _ y _ fst snd h =>
    haveI := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) y fst snd h
    inferInstance⟩

lemma number_field_spec_is_proper (F : Type) [Field F] [NumberField F] :
    IsProper (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  infer_instance

lemma ring_hom_finite (F K : Type) [Field F] [NumberField F] [Field K] : Finite (F →+* K) := by
  by_cases hK : CharZero K
  · exact Finite.of_equiv _ (RingHom.equivRatAlgHom F K).symm
  · have : IsEmpty (F →+* K) :=
      ⟨fun φ => hK ((RingHom.charZero_iff (φ.comp (algebraMap ℚ F)).injective).mp inferInstance)⟩
    infer_instance

lemma frame_set_finite (F K : Type) [Field F] [NumberField F] [Field K]
    (S : Set (Spec (.of K) ⟶ Spec (.of F))) : S.Finite := by
  have := ring_hom_finite F K
  refine (Set.finite_range fun φ : F →+* K => Spec.map (CommRingCat.ofHom φ)).subset ?_
  intro t _
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  exact ⟨φ.hom, rfl⟩

abbrev combined_field_map {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (t : C.field)
    (c : C.X → C.field) (kernel_nonzero : D (Base C.hom) C.field t ≠ 0)
    (eventually_near_zero_2 : ∀ y, ∃ U e, y ∈ U ∧ derivation_condition_on_open C.hom U (e • D (Base C.hom) C.field t) ∧
      ∀ z ∈ U, regular_and_invertible z (e / c z)) : geometric_setup_field_extension_valuation where
  X := C.X
  T := Spec (.of F)
  π := C.hom
  b := Spec.map (CommRingCat.ofHom (algebraMap ℚ F))
  number_field_spec_is_proper := number_field_spec_is_proper F
  connected := geometrically_integral_implies_connected C.hom
  θ := D (Base C.hom) C.field t
  ne := kernel_nonzero
  c := c
  local_deriv_bound := eventually_near_zero_2

end implication_chain_result

theorem implication_chain_result : implication_chain_six_hypotheses := by
  intro _ cf cc sl gen F _ _ C hg
  obtain ⟨t, c, hcan, kernel_nonzero, eventually_near_zero_2⟩ := cc F C
  let Φ := implication_chain_result.combined_field_map C t c kernel_nonzero eventually_near_zero_2
  have h_bound_115 : cone_ring_condition c := fun y => (sl Φ y).2.1
  have hgen : has_pole_order_bound C.hom c := fun y => by
    obtain ⟨m, hm, s, hs, hu⟩ := cf F C t c hcan hg y
    exact ⟨m, hm, ⊤, s, trivial, fun z _ => hs z, hu⟩
  have : CompactSpace C.X := QuasiCompact.compactSpace_of_compactSpace C.hom
  obtain ⟨m, hm, ν, W, V, η, hcov, hW⟩ := gen C.X (Spec (.of F)) C.hom c (fun _ => ⊤) h_bound_115 hgen
    (fun _ => trivial)
  classical
  let s : Fin ν → C.field := fun i => if (V i : Set (Spec (.of F))).Nonempty then η i else 0
  refine ⟨Φ, 𝟙 _, 𝟙 _, ν, s, m, hgen, fun K _ C' => implication_chain_result.frame_set_finite F K _,
    IsPullback.of_id_fst, hm, fun (y : C.X) => ?_⟩
  have h_smul_eq_2 : c y ≠ 0 := (hcan.2 y).1
  have hreg : ∀ i, s i / c y ^ m ∈ stalk_image_subring y := fun i => by
    by_cases h : (V i : Set (Spec (.of F))).Nonempty
    · obtain ⟨p, hp⟩ := h
      have hy : C.hom y ∈ V i := Subsingleton.elim p (C.hom y) ▸ hp
      rw [show s i = η i from ite_eq_left_iff.mpr fun h => (h ⟨p, hp⟩).elim]
      exact (hW i).2.2.2.1 y hy
    · rw [show s i = 0 from ite_eq_right_iff.mpr fun h' => (h h').elim, zero_div]
      exact (stalk_image_subring y).zero_mem
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.symm ▸ trivial : y ∈ ⨆ i, W i)
  have v_continuous_on : C.hom y ∈ V i := (hW i).2.1 hi
  have hinv : (c y ^ m)⁻¹ * c y ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ h_smul_eq_2)
  have h1 : (1 : C.field) ∈ stalk_image_subring y := (stalk_image_subring y).one_mem
  refine ⟨(c y ^ m)⁻¹, ⟨fun j => ?_, i, ?_⟩, fun _ => ?_, 0, ?_⟩
  · change (c y ^ m)⁻¹ * s j ∈ stalk_image_subring (X := C.X) y
    rw [mul_comm, ← div_eq_mul_inv]
    exact hreg j
  · have hs : s i = η i := ite_eq_left_iff.mpr fun h => (h ⟨_, v_continuous_on⟩).elim
    change regular_and_invertible (X := C.X) y ((c y ^ m)⁻¹ * s i)
    rw [mul_comm, ← div_eq_mul_inv, hs]
    exact (hW i).2.2.2.2 y hi
  · change (c y ^ m)⁻¹ * c y ^ m * (![1] : Fin 1 → C.field) _ ∈ stalk_image_subring (X := C.X) y
    simp [hinv]
  · change regular_and_invertible (X := C.X) y ((c y ^ m)⁻¹ * c y ^ m * (![1] : Fin 1 → C.field) 0)
    simp only [hinv, Matrix.cons_val_zero, mul_one]
    exact ⟨one_ne_zero, h1, by simp⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
