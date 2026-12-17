import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace valuation_ring_local_properties
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential geometric_setup_field_extension_valuation

section
variable {X : Scheme.{0}} [IsIntegral X]

lemma stalk_to_function_field_germ_compat {V : X.Opens} {x : X} (hx : x ∈ V) (hη : genericPoint X ∈ V)
    (a : Γ(X, V)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ V x hx a) =
      X.presheaf.germ V _ hη a := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact Scheme.algebraMap_germ_eq_germToFunctionField X hx a

lemma nonzero_section_nonzero_germ {V : X.Opens} (hη : genericPoint X ∈ V) (y : PrimeSpectrum Γ(X, V))
    (s : Γ(X, V)) (hs : s ∉ y.asIdeal) : X.presheaf.germ V _ hη s ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := germ_injective_of_isIntegral X _ hη (by rw [h0, map_zero])
  rw [this]
  exact y.asIdeal.zero_mem

lemma membership_in_valuation_ring {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (y : PrimeSpectrum Γ(X, V)) (hy : hV.fromSpec y ∈ V) (g : X.functionField) :
    g ∈ stalk_image_subring (hV.fromSpec y) ↔ ∃ a s : Γ(X, V), s ∉ y.asIdeal ∧
      g = X.presheaf.germ V _ hη a * (X.presheaf.germ V _ hη s)⁻¹ := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hV.fromSpec y, hy⟩ : V)
  have : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (hV.fromSpec y)) :=
    hV.isLocalization_stalk' y hy
  have key : ∀ a : Γ(X, V), algebraMap (X.presheaf.stalk (hV.fromSpec y)) X.functionField
      (algebraMap Γ(X, V) _ a) = X.presheaf.germ V _ hη a := fun a => stalk_to_function_field_germ_compat hy hη a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl z
    refine ⟨a, s, s.2, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (nonzero_section_nonzero_germ hη y s s.2), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]
  · rintro ⟨a, s, hs, rfl⟩
    refine ⟨IsLocalization.mk' _ a (⟨s, hs⟩ : y.asIdeal.primeCompl), ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (nonzero_section_nonzero_germ hη y s hs), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]

lemma vanishing_at_product {z : X} {a b : X.functionField} (ha : regular_and_invertible z a) (hb : regular_and_invertible z b) :
    regular_and_invertible z (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, mul_mem ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

lemma denominator_inv {z : X} {a : X.functionField} (ha : regular_and_invertible z a) : regular_and_invertible z a⁻¹ :=
  ⟨inv_ne_zero ha.1, ha.2.2, by rw [inv_inv]; exact ha.2.1⟩

lemma valuation_dichotomy_valuation_ring_local_properties (hl : valuation_ring_axioms_integral_scheme) {z : X} {u v p q : X.functionField} (hu : u ∈ stalk_image_subring z)
    (frame_derivative_formula : v ∈ stalk_image_subring z) (hp : p ∈ stalk_image_subring z) (hq : q ∈ stalk_image_subring z)
    (hw : regular_and_invertible z (u * p - v * q)) : regular_and_invertible z p ∨ regular_and_invertible z q := by
  by_contra h
  rw [not_or] at h
  have vp : integral_element_at_point z p := by
    by_contra H
    exact h.1 ((((hl X).1 p).2.2 z hp).2 H)
  have theta_term_vanishing_ideal_cone_geometry : integral_element_at_point z q := by
    by_contra H
    exact h.2 ((((hl X).1 q).2.2 z hq).2 H)
  obtain ⟨m, hm, rfl⟩ := vp
  obtain ⟨n, hn, rfl⟩ := theta_term_vanishing_ideal_cone_geometry
  obtain ⟨u', rfl⟩ := RingHom.mem_range.1 hu
  obtain ⟨v', rfl⟩ := RingHom.mem_range.1 frame_derivative_formula
  have h_homogeneous_in_set : integral_element_at_point z (algebraMap _ X.functionField u' * algebraMap _ _ m -
      algebraMap _ _ v' * algebraMap _ _ n) :=
    ⟨u' * m - v' * n, Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hn),
      by rw [map_sub, map_mul, map_mul]⟩
  exact (((hl X).1 _).2.2 z hw.2.1).1 hw h_homogeneous_in_set

end

lemma homogeneous_poly_variable_factor (hl : valuation_ring_axioms_integral_scheme) (Φ : geometric_setup_field_extension_valuation) (χ : Φ.reduction_problem_data) (z : Φ.X) (hz : z ∈ χ.U) :
    Φ.slope_condition z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a) := by
  have hce := χ.unit z hz
  have hcz : Φ.c z ≠ 0 := (div_ne_zero_iff.1 hce.1).2
  have he : χ.e ≠ 0 := (div_ne_zero_iff.1 hce.1).1
  have germ_eq_f : ∀ a : Γ(Φ.X, χ.U), _ := fun a => (hl Φ.X).2.2 χ.U χ.mem a z hz
  constructor
  · rintro ⟨f, hf, e₀, eventually_near_zero_3, he₀⟩
    set y := χ.affine.primeIdealOf ⟨z, hz⟩
    have hp : χ.affine.fromSpec y = z := χ.affine.fromSpec_primeIdealOf ⟨z, hz⟩
    rw [← hp] at hf
    obtain ⟨b, s, hs, rfl⟩ := (membership_in_valuation_ring χ.affine χ.mem y (hp ▸ hz) _).1 hf
    have hzs : z ∈ Φ.X.basicOpen s := by
      have : y ∈ χ.affine.fromSpec ⁻¹ᵁ Φ.X.basicOpen s := by
        rw [χ.affine.fromSpec_preimage_basicOpen]
        exact (PrimeSpectrum.mem_basicOpen _ _).2 hs
      rw [← hp]
      exact this
    have hS := (germ_eq_f s).2.2 hzs
    have hb : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem b) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) * χ.e) • Φ.θ := χ.slope b
    have hs' : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem s) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s) * χ.e) • Φ.θ := χ.slope s
    unfold power_condition at eventually_near_zero_3
    rw [← div_eq_mul_inv, Derivation.leibniz_div] at eventually_near_zero_3
    rw [hb, hs', smul_smul, smul_smul, ← sub_smul, smul_smul] at eventually_near_zero_3
    have heq := smul_left_injective Φ.K Φ.ne eventually_near_zero_3
    simp only at heq
    have hw : regular_and_invertible z (Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) -
        Φ.X.presheaf.germ χ.U _ χ.mem b * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s)) := by
      have complex_sign_to_zmod2 : Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) -
          Φ.X.presheaf.germ χ.U _ χ.mem b * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s) =
          e₀ * (Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem s) *
            (χ.e / Φ.c z)⁻¹ := by
        have hs0 := hS.1
        field_simp at heq ⊢
        linear_combination heq
      rw [complex_sign_to_zmod2]
      exact vanishing_at_product (vanishing_at_product he₀ (vanishing_at_product hS hS)) (denominator_inv hce)
    rcases valuation_dichotomy_valuation_ring_local_properties hl (germ_eq_f s).1 (germ_eq_f b).1 (germ_eq_f _).1 (germ_eq_f _).1 hw with h | h
    · exact ⟨b, (germ_eq_f _).2.1 h⟩
    · exact ⟨s, (germ_eq_f _).2.1 h⟩
  · rintro ⟨a, ha⟩
    refine ⟨_, (germ_eq_f a).1, Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ a) * (χ.e / Φ.c z), ?_,
      vanishing_at_product ((germ_eq_f _).2.2 ha) hce⟩
    have h : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem a) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ a) * χ.e) • Φ.θ := χ.slope a
    unfold power_condition
    rw [h]
    congr 1
    field_simp

end valuation_ring_local_properties

theorem valuation_ring_local_properties : four_hypotheses_to_open_set_characterization := by
  intro _ hl _ Φ
  have h3 := _root_.bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data.valuation_ring_local_properties.homogeneous_poly_variable_factor hl Φ
  have h1 : IsOpen {z | Φ.slope_condition z} := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨χ, h_witness_36⟩ := Φ.elim_2 z
    obtain ⟨a, ha⟩ := (h3 χ z h_witness_36).1 hz
    exact ⟨Φ.X.basicOpen (U := χ.U) (χ.δ a),
      fun w hw => (h3 χ w (Φ.X.basicOpen_le _ hw)).2 ⟨a, hw⟩, (Φ.X.basicOpen _).isOpen, ha⟩
  refine ⟨h1, ?_, h3⟩
  have hc : IsClosed (Φ.π '' {z | ¬ Φ.slope_condition z}) := Φ.π.isClosedMap _ h1.isClosed_compl
  convert hc.isOpen_compl using 1
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and,
    geometric_setup_field_extension_valuation.fiber_slope_condition]
  constructor
  · intro h z hz hzt
    exact hz (h z hzt)
  · intro h z hzt
    by_contra hz
    exact h z hz hzt

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
