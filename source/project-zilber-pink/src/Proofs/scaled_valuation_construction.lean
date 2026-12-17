module
public import Proofs.submodule_filter_lattice_map

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

attribute [local instance 2000] Pi.Function.module matroid_structure_entropy_decomposition_determinant_4.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : ring_like_structure_on_relation)
  {κ : Type} [Fintype κ]

def scaled_relation_div (f : ℕ) {κ : Type} [Fintype κ] (A B : (filter_from_submodule_collection ω T).Sub κ) : ℝ≥0∞ :=
  T.rel (map_submodule_to_product_type ω T κ A) (map_submodule_to_product_type ω T κ B) / f

theorem scaled_relation_is_measure (f : ℕ) : distance_axioms_entropy_decomposition_determinant (filter_from_submodule_collection ω T) (scaled_relation_div ω T f) where
  rel_zero_of_le h := by
    rw [scaled_relation_div, T.rel_zero_of_le ((field_map_order_iff ω T).mpr h), ENNReal.zero_div]
  rel_inf_eq_rel A B := by
    rw [scaled_relation_div, scaled_relation_div, field_map_inf, T.rel_inf_eq_rel]
  rel_add hCB hBA := by
    rw [scaled_relation_div, scaled_relation_div, scaled_relation_div, T.rel_add ((field_map_order_iff ω T).mpr hCB) ((field_map_order_iff ω T).mpr hBA), ENNReal.add_div]
  rel_map t A B := by
    rw [scaled_relation_div, scaled_relation_div, field_map_sup, field_map_matrix_compat, field_map_comap_compat, subobject_map_matrix, subobject_comap_matrix, T.rel_map]

def integer_valuation_from_scaled_relation (f : ℕ) : distance_structure_entropy_decomposition_determinant ℤ := distance_structure_entropy_decomposition_determinant.of_exists_and_bound (filter_from_submodule_collection ω T) (scaled_relation_div ω T f) (scaled_relation_is_measure ω T f)

theorem limit_implies_S_closure [DecidableEq κ] {S : T.Sub (κ × D)} (A : ℕ → T.Sub (κ × D))
    (hA : ∀ n, stable_under_scalars T ω (A n))
    (h : Tendsto (fun n => T.rel S (A n) + T.rel (A n) S) atTop (𝓝 0)) : stable_under_scalars T ω S := by
  intro a
  apply T.strict
  refine le_antisymm (ge_of_tendsto' h fun n => ?_) (zero_le)
  calc T.rel (scalar_matrix_subobject_map T ω a S) S
      ≤ T.rel (scalar_matrix_subobject_map T ω a S) (scalar_matrix_subobject_map T ω a (A n)) + T.rel (scalar_matrix_subobject_map T ω a (A n)) S :=
        distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
    _ ≤ T.rel S (A n) + (T.rel (scalar_matrix_subobject_map T ω a (A n)) (A n) + T.rel (A n) S) :=
        add_le_add (distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _) (distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _)
    _ = T.rel S (A n) + T.rel (A n) S := by
        rw [T.rel_zero_of_le (hA n a), zero_add]

theorem relation_equals_f_times_scaled {f : ℕ} (hf : 0 < f) (A B : (filter_from_submodule_collection ω T).Sub κ) :
    T.rel (map_submodule_to_product_type ω T κ A) (map_submodule_to_product_type ω T κ B) = f * scaled_relation_div ω T f A B :=
  (ENNReal.mul_div_cancel (by exact_mod_cast hf.ne') (ENNReal.natCast_ne_top f)).symm

theorem field_order_from_vanishing {f : ℕ} (hf : 0 < f) {A B : (filter_from_submodule_collection ω T).Sub κ} (h : scaled_relation_div ω T f A B = 0) : A ≤ B := by
  rw [scaled_relation_div, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · exact (field_map_order_iff ω T).mp (T.strict h)
  · exact absurd h (ENNReal.natCast_ne_top f)

theorem field_completeness_property {f : ℕ} (hf : 0 < f) : (integer_valuation_from_scaled_relation ω T f).distance_completeness where
  up {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.up (fun n => map_submodule_to_product_type ω T κ (A n))
      (fun m n h => (field_map_order_iff ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => relation_equals_f_times_scaled ω T hf (A n) (A 0), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (field_map_range_characterization ω T S).mpr (limit_implies_S_closure ω T _
      (fun n => (field_map_range_characterization ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this
  down {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.down (fun n => map_submodule_to_product_type ω T κ (A n))
      (fun m n h => (field_map_order_iff ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => relation_equals_f_times_scaled ω T hf (A 0) (A n), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (field_map_range_characterization ω T S).mpr (limit_implies_S_closure ω T _
      (fun n => (field_map_range_characterization ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this

def field_valuation_def_field_valuation_galois_2 (f : ℕ) (hf : 0 < f) : strict_complete_distance.{0} ℤ where
  todistance_structure_entropy_decomposition_determinant := integer_valuation_from_scaled_relation ω T f
  strict h := field_order_from_vanishing ω T hf h
  complete := field_completeness_property ω T hf

end additive_combinatorics_sieve.Field
