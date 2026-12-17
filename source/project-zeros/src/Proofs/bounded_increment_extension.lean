module

public import Proofs.index_pair_compatibility
public import Proofs.weight_subadditivity
public import Proofs.indexed_set_disjointness
public import Proofs.operator_norm_and_concentration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace admissible_path_extension

theorem prefix_property (E : main_structure_spectral_character_approximation L) {m r i : ℕ} {G : ℕ → quotient_valid_sections L} (hG : E.bounded_increment_path m r G) (hi : i ≤ r) :
    E.filtration_data_field_galois_approximation m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (by omega), fun j hj => hG.2.2 j (by omega)⟩, rfl⟩

theorem from_admissible_path_extension (E : main_structure_spectral_character_approximation L) {m r i q : ℕ} {G : ℕ → quotient_valid_sections L} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (witt_map_eq : (m : ℝ) ≤ E.Z) (hG : E.bounded_increment_path m r G) (hi : i ≤ r) (hq : is_admissible_packing E.w E.sc m q) :
    E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (G i)) q :=
  ⟨hm, hmn, witt_map_eq, indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E (prefix_property E hG hi), hq⟩

end admissible_path_extension

theorem bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L), diophantine_approximation_triple E m r₁ r₂ F F' → ∃ C : ℝ,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)]
        (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → valuation_transfer_main E m r₁ r₂ t q → E.family_independence X →
        E.pairwise_inner_product F F' t q X ≤ C := by
  intro κ
  obtain ⟨c, hc⟩ := crt_combining_and_approximation_framework.multi_var_weight_bound (L := L)
  refine ⟨c, fun E hE m r₁ r₂ F F' hS => ⟨(E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|), ?_⟩⟩
  intro ι _ _ t q _ X hcard hP hX
  have h_param_bounds : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F (t z).1)) (q z) := fun z =>
    admissible_path_extension.from_admissible_path_extension E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.1 (hP.1 z).1 (hP.2.2 z)
  have h_param_size_bounds_4 : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F' (t z).2)) (q z) := fun z =>
    admissible_path_extension.from_admissible_path_extension E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.2.1 (hP.1 z).2 (hP.2.2 z)
  have h1 := hc E hE m (fun z => E.mk_word (F (t z).1)) q X h_param_bounds hX
  have h2 := hc E hE m (fun z => E.mk_word (F' (t z).2)) q X h_param_size_bounds_4 hX
  have h_set_eq_2 : (0 : ℝ) ≤ E.Z ^ κ := (Nat.cast_nonneg _).trans hcard
  have hB : (Fintype.card ι : ℝ) * (E.Z * E.sc.T) ≤ E.Z ^ κ * |E.Z * E.sc.T| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))
  unfold main_structure_spectral_character_approximation.pairwise_inner_product
  calc inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X))
        (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X))
      ≤ |inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X))
          (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X))| := le_abs_self _
    _ ≤ norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) *
          norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X)) := inner_le_norm_mul_norm_normed_cone_structure_3 _ _
    _ ≤ (E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|) :=
        mul_le_mul (h1.trans hB) (h2.trans hB) (by unfold norm_from_origin; exact dist_nonneg) (mul_nonneg h_set_eq_2 (abs_nonneg _))

theorem empty_index_is_zero (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [IsEmpty ι] (F F' : ℕ → quotient_valid_sections L)
    (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) :
    E.pairwise_inner_product F F' t q X = 0 := by
  have hu : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty
  have h0 : ∀ a : ι → bounded_measurable_function L, norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) = 0 := fun a => by
    rw [dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm]
    simp [main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, hu, span_of_finset_pairwise, norm_from_origin]
  unfold main_structure_spectral_character_approximation.pairwise_inner_product
  have h := inner_le_norm_mul_norm_normed_cone_structure_3 (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X))
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X))
  rw [h0, h0, zero_mul] at h
  exact abs_nonpos_iff.mp h

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition

end
