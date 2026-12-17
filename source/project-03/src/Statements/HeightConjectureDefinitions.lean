import Statements.HeightConjecture
import Proofs.finite_etale_twists

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace abelian_variety_model_equiv
open CategoryTheory AlgebraicGeometry

abbrev toA {F : Type} [Field F] (A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.bounded_height_framework.gaussian_theta_transformations.geometrically_integral_proper_over_spec F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev geometric_spec_to_abelian_variety {F : Type} [Field F] (A : _root_.bounded_height_framework.gaussian_theta_transformations.geometrically_integral_proper_over_spec F) : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev toM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g) :
    _root_.bounded_height_framework.gaussian_theta_transformations.transcendence_basis_data_gaussian_theta_transformations L K g :=
  ⟨m.ring, m.ring_fg, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev ofM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : _root_.bounded_height_framework.gaussian_theta_transformations.transcendence_basis_data_gaussian_theta_transformations L K g) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g :=
  ⟨m.ring, m.fg_property, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev toN {L : Type} [Field L] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety L} {R : Type} [CommRing R] [Algebra R L]
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) : _root_.bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_model_structure (toA A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasiCompact, N.generic, N.isPullback⟩

abbrev opaque_smooth_model_to_smooth_model {L : Type} [Field L] {A : _root_.bounded_height_framework.gaussian_theta_transformations.geometrically_integral_proper_over_spec L} {R : Type} [CommRing R] [Algebra R L]
    (N : _root_.bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_model_structure A R) : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel (geometric_spec_to_abelian_variety A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasi_compact_hyp, N.build_monic_poly, N.isPullback⟩

abbrev toF {K : Type} [Field K] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety K}
    (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.bounded_height_framework.gaussian_theta_transformations.transcendence_basis_data_gaussian_theta_transformations K (toA A).functionField_abelian_scheme_morphisms (toA A).dim := (toM m :)

abbrev mk_pair_from_sigma {K : Type} [Field K] {A : _root_.bounded_height_framework.gaussian_theta_transformations.geometrically_integral_proper_over_spec K}
    (m : _root_.bounded_height_framework.gaussian_theta_transformations.transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K (geometric_spec_to_abelian_variety A).functionField (geometric_spec_to_abelian_variety A).dim := (ofM m :)

theorem inverse {F : Type} [Field F] : (∀ A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F, geometric_spec_to_abelian_variety (toA A) = A) ∧
    ∀ A : _root_.bounded_height_framework.gaussian_theta_transformations.geometrically_integral_proper_over_spec F, toA (geometric_spec_to_abelian_variety A) = A := ⟨fun _ => rfl, fun _ => rfl⟩

theorem definitions_match_reference :
    @HeightConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.bounded_height_framework.gaussian_theta_transformations.commuting_square_compatible ∧
    @HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.bounded_height_framework.gaussian_theta_transformations.geometrically_integral_proper_over_spec.has_good_galois_action ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.differential_form_generated_by ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.is_adic_ring_condition ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integral_form_conductor_set ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.base_change_transfer ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.splitTorus = @_root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.finite_etale_cover_from_add_monoid_algebra ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsTorus = @_root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.is_twist_of :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem semiabelian_iff_covered_by_twist {k : Type} [Field k] (G : _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.finite_etale_group_over_spec k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsSemiabelian G ↔ _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.is_covered_by_twist G := by
  constructor
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, toA B, i, p, h⟩
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, geometric_spec_to_abelian_variety B, i, p, h⟩

theorem comp {k : Type} [Field k] (G : _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.finite_etale_group_over_spec k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianComponent G ↔ _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.has_open_immersion_cover G := by
  constructor
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (semiabelian_iff_covered_by_twist G₀).1 h₂⟩
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (semiabelian_iff_covered_by_twist G₀).2 h₂⟩

theorem smooth_model_semiabelian_reduction_preserved_under_toN {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety k}
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) (h : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction N) :
    _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.is_good_neron (toN N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).1 (h₂ κ e he)⟩

theorem ofN_preserves_semiabelian_reduction {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : _root_.bounded_height_framework.gaussian_theta_transformations.geometrically_integral_proper_over_spec k}
    (N : _root_.bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_model_structure A R) (h : _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.is_good_neron N) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction (opaque_smooth_model_to_smooth_model N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).2 (h₂ κ e he)⟩

theorem height (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith C ↔ _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.glb_height_condition C := by
  constructor
  · intro h n K _ A S hS m hm
    exact h n K (geometric_spec_to_abelian_variety A) S hS (mk_pair_from_sigma m) hm
  · intro h n K _ A S hS m hm
    exact h n K (toA A) S hS (toF m) hm

theorem formal_smoothness_pullback_lifting (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith C ↔ _root_.bounded_height_framework.gaussian_theta_transformations.Dual.dual_bound_via_extension C := by
  constructor
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (geometric_spec_to_abelian_variety A) S hS (mk_pair_from_sigma m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (geometric_spec_to_abelian_variety A') alg hc (opaque_smooth_model_to_smooth_model N) hN
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (toA A) S hS (toF m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (toA A') alg hc (toN N) hN

theorem degree : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ↔ _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.height_bound_equivalence := by
  constructor
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (geometric_spec_to_abelian_variety A) (mk_pair_from_sigma m) b (geometric_spec_to_abelian_variety A') alg hm hc (opaque_smooth_model_to_smooth_model G) (opaque_smooth_model_to_smooth_model N) (ofN_preserves_semiabelian_reduction G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg opaque_smooth_model_to_smooth_model x)) H
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (toA A) (toF m) b (toA A') alg hm hc (toN G) (toN N) (smooth_model_semiabelian_reduction_preserved_under_toN G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg toN x)) H

theorem slope : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ↔ _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.height_lower_bound_existence_neron_group_law_main_theorems := by
  constructor
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨toA A, S, toF m, H⟩
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨geometric_spec_to_abelian_variety A, S, mk_pair_from_sigma m, H⟩

theorem existence_good_model : HeightConjecture.Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies ↔ _root_.bounded_height_framework.gaussian_theta_transformations.Dual.rank_one_lattice_existence := by
  constructor
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (geometric_spec_to_abelian_variety A)
    exact ⟨hS, toF m, hm, fun m' => H (mk_pair_from_sigma m')⟩
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (toA A)
    exact ⟨hS, mk_pair_from_sigma m, hm, fun m' => H (toF m')⟩

theorem iff : HeightConjecture.Statement ↔
    (_root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.glb_height_condition (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.bounded_height_framework.gaussian_theta_transformations.Dual.dual_bound_via_extension (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.height_bound_equivalence ∧ _root_.bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.height_lower_bound_existence_neron_group_law_main_theorems ∧
    _root_.bounded_height_framework.gaussian_theta_transformations.Dual.rank_one_lattice_existence) :=
  and_congr (height _) (and_congr (formal_smoothness_pullback_lifting _) (and_congr degree (and_congr slope existence_good_model)))

end abelian_variety_model_equiv
end
