import Proofs.valuation_approximation_hierarchy
import Proofs.ring_hom_lifting

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V NumberField Module Height smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data ultraproduct_valuation_hierarchy ring_hom_lifting_2 WithZero height_bound_conjectures_2
namespace valuation_structure_evaluation
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [transcendence_cone_data K L]

theorem const (x : place_type_measure_minkowski_constructions K L) {w : L} (h : ∀ P : place_type_measure_minkowski_constructions K L, P.1 w ≤ 1) : w = algebraMap K L (x.ev w) := by
  classical
  have : w - algebraMap K L (x.ev w) ∈ bounded_element_submodule (-scaled_y0 x) := mem_bounded_iff_valuation_bound.2 fun P => by
    by_cases e : P = x
    · subst e
      simpa using valuation_gap_lemma (n := 0) (P.valuation_sub_algebra_map_lt_one (h P))
    · simpa [Finsupp.single_apply, e, Ne.symm e] using P.1.map_sub_le (h P) (valuation_unit_bound_valuation_derivation_degree P _)
  rwa [negative_degree_divisor_is_bot (by simp), Submodule.mem_bot, sub_eq_zero] at this

omit [IsAlgClosed K] [transcendence_cone_data K L] in
theorem sqrt_2 {x P : place_type_measure_minkowski_constructions K L} {t : L} (h : t ∈ bounded_element_submodule (scaled_y0 x)) (e : P ≠ x) : P.1 t ≤ 1 := by
  classical
  simpa [Finsupp.single_apply, e, Ne.symm e] using mem_bounded_iff_valuation_bound.1 h P

omit [IsAlgClosed K] [transcendence_cone_data K L] in
theorem ev_algebraMap_eq_id (P : place_type_measure_minkowski_constructions K L) (a : K) : P.ev (algebraMap K L a) = a := P.valuation_residue_unique (by simp)

theorem witt_bilinear_form {x : place_type_measure_minkowski_constructions K L} {t z u : L} (ht : t ∈ bounded_element_submodule (scaled_y0 x)) (main_composite_vanishing_transfer : x.to_fin_conversion t = -1) (hz : z ∈ bounded_element_submodule (scaled_y0 x))
    (ou : x.to_fin_conversion u = 1) (e : x.ev (z * u) = 1) : x.ev (t⁻¹ / u) ≠ 0 ∧
      ∃ c, ∀ P ≠ x, P.ev z = x.ev (t⁻¹ / u) * P.ev t + c := by
  have t0 : t ≠ 0 := fun h => by simp [h, place_type_measure_minkowski_constructions.to_fin_conversion] at main_composite_vanishing_transfer
  have u0 : u ≠ 0 := fun h => by simp [h, place_type_measure_minkowski_constructions.to_fin_conversion] at ou
  have witt_vector_iterated_verschiebung := x.v_factors_through_W t0
  have valuation_one_iff_unit := x.v_factors_through_W u0
  rw [main_composite_vanishing_transfer, neg_neg] at witt_vector_iterated_verschiebung
  rw [ou] at valuation_one_iff_unit
  have embed_residue_class : x.1 z ≤ exp 1 := by simpa using mem_bounded_iff_valuation_bound.1 hz x
  have unit_type_decidable : x.1 (t * u) = 1 := by rw [map_mul, witt_vector_iterated_verschiebung, valuation_one_iff_unit, ← exp_add]; simp
  have root_of_unity_or_theta : x.1 (z * u) ≤ 1 := le_of_le_of_eq (by rw [map_mul, map_mul, witt_vector_iterated_verschiebung]; gcongr) unit_type_decidable
  have inv : t⁻¹ / u = (t * u)⁻¹ := by rw [mul_inv, div_eq_mul_inv]
  have one : x.ev (t⁻¹ / u) * x.ev (t * u) = 1 := by
    rw [← x.val_X_multiplicative (by rw [inv, map_inv₀, unit_type_decidable, inv_one]) unit_type_decidable.le, inv, inv_mul_cancel₀ (mul_ne_zero t0 u0),
      ← map_one (algebraMap K L), ev_algebraMap_eq_id]
  generalize x.ev (t⁻¹ / u) = μ at one ⊢
  have reg : ∀ (P : place_type_measure_minkowski_constructions K L) a f, P.1 f ≤ 1 → P.1 (algebraMap K L a * f) ≤ 1 := fun P a f h =>
    (map_mul P.1 _ _).trans_le (mul_le_one' (valuation_unit_bound_valuation_derivation_degree P a) h)
  have all : ∀ P : place_type_measure_minkowski_constructions K L, P.1 (z + algebraMap K L (-μ) * t) ≤ 1 := fun P => by
    by_cases p : P = x
    · subst p
      have : P.1 (z * u + algebraMap K L (-μ) * (t * u)) < 1 := by
        rw [← P.residue_map_eq_zero_iff (P.1.map_add_le root_of_unity_or_theta (reg _ _ _ unit_type_decidable.le)), P.ev_add_tree_pullback_submodule root_of_unity_or_theta (reg _ _ _ unit_type_decidable.le),
          P.val_X_multiplicative (valuation_unit_bound_valuation_derivation_degree _ _) unit_type_decidable.le, ev_algebraMap_eq_id, e, neg_mul, one, add_neg_cancel]
      rw [← mul_assoc, ← add_mul, map_mul, valuation_one_iff_unit, exp_neg, mul_inv_lt_iff₀ exp_pos, one_mul] at this
      simpa using valuation_gap_lemma this
    · exact P.1.map_add_le (sqrt_2 hz p) (reg _ _ _ (sqrt_2 ht p))
  refine ⟨left_ne_zero_of_mul_eq_one one, x.ev (z + algebraMap K L (-μ) * t), fun P p => ?_⟩
  have := congrArg P.ev (const x all)
  rw [ev_algebraMap_eq_id, P.ev_add_tree_pullback_submodule (sqrt_2 hz p) (reg _ _ _ (sqrt_2 ht p)), P.val_X_multiplicative (valuation_unit_bound_valuation_derivation_degree _ _) (sqrt_2 ht p), ev_algebraMap_eq_id] at this
  rw [← this]
  ring

theorem relation_sum_backward {m : ℕ} {x : place_type_measure_minkowski_constructions K L} {y : Fin m → place_type_measure_minkowski_constructions K L} {t : L} {Δ : local_data_structure_discriminant_height_main K L} {b : Set K} (ht : t ∈ bounded_element_submodule (scaled_y0 x))
    (main_composite_vanishing_transfer : x.to_fin_conversion t = -1) (ap : eventually_proj_converges x y) (G : Δ.good_function_structure_probabilistic_independence_bounds 0 x) (w : Δ.bounded_support_step 0 x y b) : x.ev (t⁻¹ / Δ.u) ≠ 0 ∧
      ∀ j j', ∃ p ∈ b, ∃ q ∈ b, x.ev (t⁻¹ / Δ.u) * ((y j).ev t - (y j').ev t) = p - q := by
  obtain ⟨hz, -, e⟩ := G.pole 1 (by simp)
  rw [one_smul] at hz
  rw [pow_one] at e
  obtain ⟨n, c, hc⟩ := witt_bilinear_form ht main_composite_vanishing_transfer hz G.ord e
  refine ⟨n, fun j j' => ⟨_, w.2.2 1 (by simp) j, _, w.2.2 1 (by simp) j', ?_⟩⟩
  rw [hc _ fun h => ap.1 ⟨j, h⟩, hc _ fun h => ap.1 ⟨j', h⟩]
  ring

end valuation_structure_evaluation

theorem opaque_property_link (_h : prop_level_9_valuation_approximation_hierarchy_3) : valuation_approximation_hierarchy.good_family_preservation := by
  intro N hN
  refine ⟨2 * Real.log (2 * N : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ m n x y t T h α ht main_composite_vanishing_transfer ap ⟨i₀, i₁, ne⟩ hα hT ⟨s, hs⟩
  obtain ⟨E, _, _, _, σ, sub⟩ := number_field_finite_subset_range F s
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub
  choose j hj using hα
  let a : Fin (n * n) → F := (fun p : Fin n × Fin n => α p.1 - α p.2) ∘ finProdFinEquiv.symm
  have ha : a ≠ 0 := Function.ne_iff.2 ⟨finProdFinEquiv (i₀, i₁), by simpa [a, sub_eq_zero] using ne⟩
  have key : ∀ (ν : E) (b : Set K), ∀ Δ ∈ T, σ ν = x.ev (t⁻¹ / Δ.u) → Δ.bounded_support_step 0 x y b → ν⁻¹ ≠ 0 ∧ ∀ i, ∃ G : E,
      (∃ p ∈ b, ∃ q ∈ b, σ G = p - q) ∧ 1 * (algebraMap F E ∘ a) i ^ 1 = G * 1 ^ 1 * ν⁻¹ ^ 1 := fun ν b Δ image_in_domain e w => by
    obtain ⟨n0, d⟩ := valuation_structure_evaluation.relation_sum_backward ht main_composite_vanishing_transfer ap (hT Δ image_in_domain) w
    rw [← e] at n0 d
    have n1 : ν ≠ 0 := (map_ne_zero σ).1 n0
    refine ⟨inv_ne_zero n1, fun i => ⟨ν * algebraMap F E (a i), ?_, by simp only [Function.comp_apply]; field_simp⟩⟩
    rw [map_mul, σ.commutes]
    simp only [a, Function.comp_apply, map_sub, hj]
    exact d _ _
  have := pole_instance.height_bounds_8 E _ 1 1 1 (2 * N) (algebraMap F E ∘ a) 1 1 (fun v => (μ v)⁻¹) (fun v => (μ' v)⁻¹) one_pos
    (by omega) (valuation_subring_height_transfer.ring_hom_preserves_nonzero_valuation_subring_height_transfer _ ha) one_ne_zero one_ne_zero (delta_bounded_finite_range (σ : E →+* K) T
      (fun Δ => (x.ev (t⁻¹ / Δ.u))⁻¹) fun v => (hμ' v).imp fun _ h => ⟨h.1, by rw [map_inv₀, h.2.1]⟩)
    (fun v => ?_) fun v => ?_
  · simp only [valuation_subring_height_transfer.normal_form, Nat.cast_one, one_mul, logHeight_one, sub_zero, map_inv₀, Real.log_inv, mul_neg,
      Finset.sum_neg_distrib, finsum_neg_distrib, a, logHeight_comp_equiv] at this
    have p : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
    have p' : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
    rw [← div_le_iff₀' p']
    refine le_of_mul_le_mul_left ?_ p
    unfold pairwise_difference_log_height
    linarith
  · obtain ⟨Δ, image_in_domain, e, χ, hχ, w⟩ := hμ v
    obtain ⟨n0, d⟩ := key _ _ Δ image_in_domain e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hχ, RingHom.coe_coe, e, map_sub, Nat.cast_mul, Nat.cast_two, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hp hq)
  · obtain ⟨Δ, image_in_domain, e, W, hW, w⟩ := hμ' v
    obtain ⟨n0, d⟩ := key _ _ Δ image_in_domain e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hW, RingHom.coe_coe, map_mul, map_natCast, e, Nat.cast_mul, mul_assoc, mul_sub]
    exact mul_mem (natCast_mem W 2) (sub_mem hp hq)

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
