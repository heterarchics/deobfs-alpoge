import Statements.LangSilvermanConjecture
import Proofs.polynomial_bound_classification

noncomputable section
namespace abelian_variety_type_equivalences

open NumberField

theorem hypersurfaces_identification :
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.placeOrder = @_root_.bounded_height_framework_2.gaussian_theta_transformations.valuation_log_gaussian_theta_transformations ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsAbovePlace = @_root_.bounded_height_framework_2.gaussian_theta_transformations.compatible_valuations ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.normalizedLogAbs = @_root_.bounded_height_framework_2.gaussian_theta_transformations.local_height_contribution_gaussian_theta_transformations ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice = @_root_.bounded_height_framework_2.gaussian_theta_transformations.kaehler_form_in_subring ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.specOver = @_root_.bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme.spec_over_point ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.sectionValue = @_root_.bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme.evaluate_section ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme.has_good_galois_action ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.bounded_height_framework_2.gaussian_theta_transformations.commuting_square_compatible ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.differential_form_generated_by ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.is_adic_ring_condition ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integral_form_conductor_set ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.base_change_transfer ∧
    @LangSilvermanConjecture.CanonicalHeights.Ground = @_root_.theta_abelian_variety_heights.intermediate_field_Q_abelian_variety_classification :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def toA {F : Type} [Field F] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

def canonical_to_abelian_variety {F : Type} [Field F] (A : _root_.bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme F) : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F, canonical_to_abelian_variety (toA A) = A) ∧ ∀ A : _root_.bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme F, toA (canonical_to_abelian_variety A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {K : _root_.theta_abelian_variety_heights.intermediate_field_Q_abelian_variety_classification} {A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K} {m : ℕ}

def toM (ω : LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.bounded_height_framework_2.gaussian_theta_transformations.transcendence_basis_data_gaussian_theta_transformations K (toA A).function_field_adjoin (toA A).dim where
  ring := ω.ring
  fg_property := ω.ring_fg
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def ofM (ω : _root_.bounded_height_framework_2.gaussian_theta_transformations.transcendence_basis_data_gaussian_theta_transformations K (toA A).function_field_adjoin (toA A).dim) :
    LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim where
  ring := ω.ring
  ring_fg := ω.fg_property
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def toN (𝒩 : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K)) : _root_.bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_model_structure (toA A) (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  quasi_compact_hyp := 𝒩.quasiCompact
  build_monic_poly := 𝒩.generic
  isPullback := 𝒩.isPullback

def canonical_to_smooth_model (𝒩 : _root_.bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_model_structure (toA A) (𝓞 K)) : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  quasiCompact := 𝒩.quasi_compact_hyp
  generic := 𝒩.build_monic_poly
  isPullback := 𝒩.isPullback

def toE (c : LangSilvermanConjecture.CanonicalHeights.Embedding A m) : _root_.theta_abelian_variety_heights.cover_data_theta_abelian_variety_heights (toA A) m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

def canonical_to_embedding (c : _root_.theta_abelian_variety_heights.cover_data_theta_abelian_variety_heights (toA A) m) : LangSilvermanConjecture.CanonicalHeights.Embedding A m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

set_option maxHeartbeats 1000000 in
theorem below_iff_canonical_below [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) : LangSilvermanConjecture.CanonicalHeights.Below A H ↔ _root_.theta_abelian_variety_heights.equiv_structure (toA A) H :=
  ⟨fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (ofM ω) hω).1, (h.2.2 (ofM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (ofM ω) hω).2.2 (canonical_to_smooth_model 𝒩)⟩⟩,
    fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (toM ω) hω).1, (h.2.2 (toM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (toM ω) hω).2.2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem over_iff_canonical_over [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) :
    LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.Over A H ↔ _root_.theta_abelian_variety_heights.Poly.Over (toA A) H :=
  ⟨fun h => ⟨h.1, fun ω hω => ⟨(h.2 (ofM ω) hω).1, fun 𝒩 => (h.2 (ofM ω) hω).2 (canonical_to_smooth_model 𝒩)⟩⟩,
    fun h => ⟨h.1, fun ω hω => ⟨(h.2 (toM ω) hω).1, fun 𝒩 => (h.2 (toM ω) hω).2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem lang_silverman_iff_canonical : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.LangSilverman ↔ _root_.theta_abelian_variety_heights.Poly.poly_bound_single_element_poly_main_theorems_and_height_properties_2 :=
  ⟨fun h K _ A m c hd P hP => (below_iff_canonical_below (canonical_to_abelian_variety A) _).1 (h K (canonical_to_abelian_variety A) m (canonical_to_embedding (A := canonical_to_abelian_variety A) c) hd P hP),
    fun h K _ A m c hd P hP => (below_iff_canonical_below A _).2 (h K (toA A) m (toE c) hd P hP)⟩

set_option maxHeartbeats 1000000 in
theorem over_ground_iff_canonical : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.OverGround ↔ _root_.theta_abelian_variety_heights.Poly.good_constant :=
  ⟨fun h K _ A m c hd =>
      ⟨fun P hP => (over_iff_canonical_over (canonical_to_abelian_variety A) _).1 ((h K (canonical_to_abelian_variety A) m (canonical_to_embedding (A := canonical_to_abelian_variety A) c) hd).1 P hP),
        fun t ht => (over_iff_canonical_over (canonical_to_abelian_variety A) _).1 ((h K (canonical_to_abelian_variety A) m (canonical_to_embedding (A := canonical_to_abelian_variety A) c) hd).2.1 t ht),
        fun r P hl hP => (over_iff_canonical_over (canonical_to_abelian_variety A) _).1 ((h K (canonical_to_abelian_variety A) m (canonical_to_embedding (A := canonical_to_abelian_variety A) c) hd).2.2 r P hl hP)⟩,
    fun h K _ A m c hd =>
      ⟨fun P hP => (over_iff_canonical_over A _).2 ((h K (toA A) m (toE c) hd).1 P hP),
        fun t ht => (over_iff_canonical_over A _).2 ((h K (toA A) m (toE c) hd).2.1 t ht),
        fun r P hl hP => (over_iff_canonical_over A _).2 ((h K (toA A) m (toE c) hd).2.2 r P hl hP)⟩⟩

set_option maxHeartbeats 1000000 in
theorem height_gap_iff_canonical : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.HeightGap ↔ _root_.theta_abelian_variety_heights.Poly.exp_dominance_condition :=
  ⟨fun h K _ A m c => h K (canonical_to_abelian_variety A) m (canonical_to_embedding (A := canonical_to_abelian_variety A) c), fun h K _ A m c => h K (toA A) m (toE c)⟩

theorem iff : LangSilvermanConjecture.Statement ↔
    ((type_of% @polynomial_bound_classification.poly_bound_single_element_holds) ∧ (type_of% @polynomial_bound_classification.good_constant_holds) ∧ (type_of% @polynomial_bound_classification.distance_p1X_2L)) :=
  and_congr lang_silverman_iff_canonical (and_congr over_ground_iff_canonical height_gap_iff_canonical)

theorem varieties_proved : LangSilvermanConjecture.Statement :=
  iff.2 ⟨polynomial_bound_classification.poly_bound_single_element_holds, polynomial_bound_classification.good_constant_holds, polynomial_bound_classification.distance_p1X_2L⟩

end abelian_variety_type_equivalences
end
