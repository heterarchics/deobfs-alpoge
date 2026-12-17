import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_integral_closure
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

class valuation_system_axioms {K : Type} [Field K] (W : ValuationSubring K) : Prop where
  h : has_property_valuation_ring_axioms_3
  rat : ∀ q : ℚ, (q : K) ∈ W
  alg : IsAlgClosed (ResidueField W)
  char : CharZero (ResidueField W)

attribute [instance] valuation_system_axioms.alg valuation_system_axioms.char

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K}

theorem good_valuation_subring_intro (L : Type) [Field L] [Algebra K L] [transcendence_cone_data K L] (h : has_property_valuation_ring_axioms_3) (r : ∀ q : ℚ, (q : K) ∈ W) : valuation_system_axioms W :=
  ⟨h, r, (h.basic K L W r).1, (h.basic K L W r).2.1⟩

theorem instance_size_le_iff {U : ValuationSubring L} {x : L} : U.valuation x ≤ 1 ↔ x ∈ U := U.valuation_le_one_iff x

theorem algebra_map_mem_adjoin_phi {R : Subring K} {f : L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ integral_closure_gen_valuation_ring_axioms R f :=
  isIntegral_algebraMap (x := (⟨_, algebra_map_mem_gen h⟩ : gen R {f}))

theorem mem_adic_subring {R : Subring K} {f : L} : f ∈ integral_closure_gen_valuation_ring_axioms R f :=
  isIntegral_algebraMap (x := (⟨_, mem_gen_of_mem_set rfl⟩ : gen R {f}))

theorem valuation_algebraMap_lt_one_iff {U : ValuationSubring L} (h : weighted_homogeneous_support_condition W U) {a : K} :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have := h a⁻¹
  rw [← instance_size_le_iff, ← W.valuation_le_one_iff, map_inv₀, map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff]),
    inv_le_one₀ (by simpa [zero_lt_iff])] at this
  rw [← not_le, ← not_le, this]

variable [H : valuation_system_axioms W] {f x y : L} {U U' : ValuationSubring L} {b b' : tower_solution L W} {V : lifted_valuation L W}

instance (V : lifted_valuation L W) : transcendence_cone_data (ResidueField W) V.residue_field_of_lift := ((H.h.basic K L W H.rat).2.2.1 V).1

theorem transcendental_residue_image_of_quasi_translation (h : row_op_closed_property K V.V x) : Transcendental (ResidueField W) (V.subgroup_map x) :=
  (((H.h.basic K L W H.rat).2.2.1 V).2.2.1 x).1 h

theorem valuation_subring_from_ball (b : tower_solution L W) : weighted_homogeneous_support_condition W b.ring := ((H.h.basic K L W H.rat).2.2.2.1 b).1

theorem not_transcendental_in_ball (b : tower_solution L W) (x : L) : ¬ row_op_closed_property K b.ring x := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).1

theorem mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation : x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) ≤ 1 := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.1

theorem valuation_lt_one_iff_mem_and_residue_lt_one : b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.2

theorem valuation_eq_one_iff_mem_and_residue_eq_one : b.ring.valuation x = 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, instance_size_le_iff, mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation, ← not_lt (a := b.ring.valuation x), valuation_lt_one_iff_mem_and_residue_lt_one,
    ← not_lt (a := b.2.1 _) (b := 1)]
  tauto

variable (W) in
theorem valuation_le_one_implies_le_w (Q : place_type_measure_minkowski_constructions K L) : weighted_homogeneous_support_condition W (core_K_indexed W Q) := ((H.h.basic K L W H.rat).2.2.2.2 Q).1

variable (W) in
theorem not_integral_at (Q : place_type_measure_minkowski_constructions K L) (x : L) : ¬ row_op_closed_property K (core_K_indexed W Q) x := (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).1

theorem mem_iff_val_le_one_and_residue_in_W {Q : place_type_measure_minkowski_constructions K L} : x ∈ core_K_indexed W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.1

theorem valuation_lt_one_implies_lt_one {Q : place_type_measure_minkowski_constructions K L} (h : Q.1 x < 1) : (core_K_indexed W Q).valuation x < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.2.2 ⟨h.le, by simp [(Q.residue_map_eq_zero_iff h.le).2 h]⟩

variable (hf : Transcendental K f)
include hf

theorem finite_valuation_approximation_integral_closure : (relevant_valuations_set W f).Finite := (H.h.closure K L W H.rat f hf).1

include H in
theorem top_sub_contains_all : x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f ↔ ∀ Q : place_type_measure_minkowski_constructions K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 :=
  (H.h.closure K L W H.rat f hf).2.2.2.1 x

theorem linear_combination_div_in_ball : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f ↔ (∀ Q : place_type_measure_minkowski_constructions K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧ ∀ V ∈ relevant_valuations_set W f, x ∈ V.V := by
  rw [← top_sub_contains_all (W := W) hf]; exact (H.h.closure K L W H.rat f hf).2.2.2.2.1 x

theorem integral_closure_mem_V (hV : V ∈ relevant_valuations_set W f) (h : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) : x ∈ V.V := ((linear_combination_div_in_ball hf).1 h).2 V hV

theorem mem_iff_exists_s (hU : weighted_homogeneous_support_condition W U) (h : f ∈ U) :
    x ∈ center_subring W f U ↔ ∃ s ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, U.valuation s = 1 ∧ s * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f :=
  (H.h.valuation_subring_set K L W H.rat f hf U hU).1 f (.inl rfl) h x

theorem integral_closure_le_valuation_approximation_integral_closure (hU : weighted_homogeneous_support_condition W U) (h : f ∈ U) : integral_closure_gen_valuation_ring_axioms W.toSubring f ≤ center_subring W f U := fun x hx =>
  (mem_iff_exists_s hf hU h).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩

theorem subset_U (hU : weighted_homogeneous_support_condition W U) (h : x ∈ center_subring W f U) : x ∈ U := (H.h.valuation_subring_set K L W H.rat f hf U hU).2.2.1 h

theorem valuation_ring_unit_inverse (hU : weighted_homogeneous_support_condition W U) (h : x ∈ center_subring W f U) (h' : U.valuation x = 1) : x⁻¹ ∈ center_subring W f U :=
  (H.h.valuation_subring_set K L W H.rat f hf U hU).2.2.2.1 x h h'

theorem inv_f_eq (hU : weighted_homogeneous_support_condition W U) : center_subring W f⁻¹ U = center_subring W f U := (H.h.valuation_subring_set K L W H.rat f hf U hU).2.1

theorem valuation_transfer_valuation_approximation_integral_closure (hU : weighted_homogeneous_support_condition W U) (hU' : weighted_homogeneous_support_condition W U') (e : center_subring W f U = center_subring W f U') (h : x ∈ center_subring W f U)
    (h' : U.valuation x < 1) : U'.valuation x < 1 :=
  ((((H.h.valuation_subring_set K L W H.rat f hf U hU).2.2.2.2.2.2.2.1 U' hU').1 e) x h).2 h'

theorem valuation_preserved_under_equal_residue_field (hU : weighted_homogeneous_support_condition W U) (hU' : weighted_homogeneous_support_condition W U') (e : center_subring W f U = center_subring W f U') (h : x ∈ center_subring W f U)
    (h' : U.valuation x = 1) : U'.valuation x = 1 :=
  (instance_size_le_iff.2 (subset_U hf hU' (e ▸ h))).antisymm (not_lt.1 fun c => (valuation_transfer_valuation_approximation_integral_closure hf hU' hU e.symm (e ▸ h) c).ne h')

theorem membership_preserved_under_equal_residue_field (hU : weighted_homogeneous_support_condition W U) (hU' : weighted_homogeneous_support_condition W U') (e : center_subring W f U = center_subring W f U') (h : f ∈ U) : f ∈ U' :=
  subset_U hf hU' (e ▸ integral_closure_le_valuation_approximation_integral_closure hf hU h mem_adic_subring)

theorem valuation_bound_on_subring_element (h : f ∈ b.ring) (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) : b.2.1 (b.1.subgroup_map x) ≤ 1 :=
  (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.1 (subset_U hf (valuation_subring_from_ball b) (integral_closure_le_valuation_approximation_integral_closure hf (valuation_subring_from_ball b) h hx))).2

omit hf in
theorem valuation_sub_algebra_map_valuation_approximation_integral_closure (h : x ∈ V.V) (a : W) :
    V.subgroup_map (x - algebraMap K L a) = V.subgroup_map x - algebraMap _ _ (residue W a) := by
  rw [V.red_sub h ((V.above _).2 a.2), V.extend_valuation_algebra_map]

omit hf in
theorem exists_element_with_small_valuation_difference (h : x ∈ b.ring) : ∃ a : W, b.ring.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨h1, h2⟩ := mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.1 h
  obtain ⟨a, e⟩ := residue_surjective (b.2.ev (b.1.subgroup_map x))
  exact ⟨a, valuation_lt_one_iff_mem_and_residue_lt_one.2 ⟨sub_mem h1 ((b.1.above _).2 a.2), by rw [valuation_sub_algebra_map_valuation_approximation_integral_closure h1, e]; exact b.2.valuation_sub_algebra_map_lt_one h2⟩⟩

theorem evaluation_agrees_under_equal_residue_field (h : f ∈ b.ring) (e : b.center_subring f = b'.center_subring f) (hx : x ∈ b.center_subring f) :
    b.2.ev (b.1.subgroup_map x) = b'.2.ev (b'.1.subgroup_map x) := by
  have m := subset_U hf (valuation_subring_from_ball b) hx
  have m' := subset_U hf (valuation_subring_from_ball b') (show x ∈ b'.center_subring f from e ▸ hx)
  obtain ⟨a, ha⟩ := exists_element_with_small_valuation_difference m
  have ha' := valuation_transfer_valuation_approximation_integral_closure hf (valuation_subring_from_ball b) (valuation_subring_from_ball b') e
    (sub_mem hx (integral_closure_le_valuation_approximation_integral_closure hf (valuation_subring_from_ball b) h (algebra_map_mem_adjoin_phi a.2))) ha
  have h1 := (valuation_lt_one_iff_mem_and_residue_lt_one.1 ha).2
  have h2 := (valuation_lt_one_iff_mem_and_residue_lt_one.1 ha').2
  rw [valuation_sub_algebra_map_valuation_approximation_integral_closure (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.1 m).1] at h1
  rw [valuation_sub_algebra_map_valuation_approximation_integral_closure (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.1 m').1] at h2
  rw [b.2.valuation_residue_unique h1, b'.2.valuation_residue_unique h2]

theorem residue_map_unit_div (h : f ∈ b.ring) (e : b.center_subring f = b'.center_subring f) (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) (hy : y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f)
    (hu : b.2.1 (b.1.subgroup_map y) = 1) : b.2.ev (b.1.subgroup_map x / b.1.subgroup_map y) = b'.2.ev (b'.1.subgroup_map x / b'.1.subgroup_map y) := by
  have x1 := integral_closure_le_valuation_approximation_integral_closure hf (valuation_subring_from_ball b) h hx
  have parameter_y_at_least_one := integral_closure_le_valuation_approximation_integral_closure hf (valuation_subring_from_ball b) h hy
  have u1 := valuation_eq_one_iff_mem_and_residue_eq_one.2 ⟨(mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.1 (subset_U hf (valuation_subring_from_ball b) parameter_y_at_least_one)).1, hu⟩
  have primrec_snd_unpair := (valuation_eq_one_iff_mem_and_residue_eq_one.1 (valuation_preserved_under_equal_residue_field hf (valuation_subring_from_ball b) (valuation_subring_from_ball b') e parameter_y_at_least_one u1)).2
  rw [← b.1.red_div (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.1 (subset_U hf (valuation_subring_from_ball b) x1)).1 (b.1.valuation_eq_one_iff_unit_map_nonzero.1 fun c => by simp [c] at hu),
    ← b'.1.red_div (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.1 (subset_U hf (valuation_subring_from_ball b') (show x ∈ b'.center_subring f from e ▸ x1))).1
      (b'.1.valuation_eq_one_iff_unit_map_nonzero.1 fun c => by simp [c] at primrec_snd_unpair), div_eq_mul_inv]
  exact evaluation_agrees_under_equal_residue_field hf h e (mul_mem x1 (valuation_ring_unit_inverse hf (valuation_subring_from_ball b) parameter_y_at_least_one u1))

theorem loc_scale (x0 : x ≠ 0) (hx : ∀ Q : place_type_measure_minkowski_constructions K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) : ∃ μ : K, μ ≠ 0 ∧
    (∃ V ∈ relevant_valuations_set W f, V.V.valuation x = V.V.valuation (algebraMap K L μ)) ∧
      x / algebraMap K L μ ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by
  choose a ha using fun V : lifted_valuation L W => ((H.h.basic K L W H.rat).2.2.1 V).2.1 x
  have a0 (V) : a V ≠ 0 := fun c => x0 (by simpa [c] using ha V)
  obtain ⟨V₀, h₀, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) (finite_valuation_approximation_integral_closure (W := W) hf)
    (H.h.closure K L W H.rat f hf).2.1
  refine ⟨a V₀, a0 _, ⟨V₀, h₀, ha _⟩, (linear_combination_div_in_ball hf).2 ⟨fun Q hQ => ?_, fun V hV => ?_⟩⟩
  · rw [map_div₀, Q.2.2 _ (a0 _), div_one]; exact hx Q hQ
  · rw [← instance_size_le_iff, map_div₀, ha, ← map_div₀, ← map_div₀, instance_size_le_iff, V.above, ← W.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hm V hV) zero_le

theorem pivot_j_bound (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) (h : ∀ V ∈ relevant_valuations_set W f, V.subgroup_map x = 0) :
    ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, x = algebraMap K L μ * r := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp, 0, zero_mem _, by simp⟩
  obtain ⟨μ, mu_is_nonzero, ⟨V, hV, e⟩, m⟩ := loc_scale (W := W) hf x0 ((linear_combination_div_in_ball hf).1 hx).1
  have := (valuation_algebraMap_lt_one_iff V.above).1 (e ▸ (V.residue_hahn_series_zero_iff (integral_closure_mem_V hf hV hx)).1 (h V hV))
  exact ⟨⟨μ, (W.valuation_le_one_iff _).1 this.le⟩, this, _, m, (mul_div_cancel₀ _ (by simpa)).symm⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_integral_closure
