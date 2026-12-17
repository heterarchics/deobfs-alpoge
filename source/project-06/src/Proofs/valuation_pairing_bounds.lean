module

public import Proofs.prime_log_defect_sum
public import Proofs.geodesic_valuation_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.degree_bound_structure}
variable {w w' Θ : S.X}

theorem bounded_degree_condition_witness_weighted_valuation.signed_quantity_nonpositive (h : S.bounded_degree_condition_witness_weighted_valuation T) (hz : S.subtype_structure_instance.Top (P₀ R) z) : S.pairing_with_nu_definition z T ≤ 0 := by
  have h₁ : S.pairing_with_nu (S.epsilon_closure T) z ≤ S.D (S.epsilon_closure T) := hz _
  have h₂ := h.degree_bound_under_embedding
  rw [pairing_with_nu_definition]
  linarith

theorem stewart_theorem_identity.valuation_sup_inf_intersection (hz : S.subtype_structure_instance.Top (P₀ R) z) (h : S.stewart_theorem_identity z T) (h' : S.stewart_theorem_identity z T') :
    S.stewart_theorem_identity z (T ⊔ T') ∧ S.stewart_theorem_identity z (T ⊓ T') ∧ S.ultrafilter_weighted_prime_log_sum T T' = 0 := by
  have h₁ := h.1.submodular_inequality_witness_weighted_valuation h'.1 z
  have h₂ := (h.1.sup_2 h'.1).signed_quantity_nonpositive hz
  have h₃ := (h.1.combine_x h'.1).signed_quantity_nonpositive hz
  have h₄ := h.1.b_invariant_nonneg h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.sup_2 h'.1, by linarith⟩, ⟨h.1.combine_x h'.1, by linarith⟩, by linarith⟩

theorem relation_depends_only_on_valuation (e : S.subtype_structure_instance.ν (P₀ R) w = S.subtype_structure_instance.ν (P₀ R) w') : S.stewart_theorem_identity w T ↔ S.stewart_theorem_identity w' T := by
  unfold stewart_theorem_identity pairing_with_nu_definition pairing_with_nu
  rw [e]

theorem local_height_bound_by_global_height_v2 (hw : S.subtype_structure_instance.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ normed_lattice_class.inner_product_form w Θ)
    (r : S.subtype_structure_instance.dense_subspace_structure (P₀ R) w Θ) (r' : S.subtype_structure_instance.dense_subspace_structure (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.stewart_theorem_identity w' T)
    (h' : S.stewart_theorem_identity w T') {c₀ c₁ : ℝ} (lo : S.mk_word T ≤ (S.pair_shift Θ).step c₀)
    (hi' : (S.mk_word T ⊔ S.mk_word T') ⊓ (S.pair_shift Θ).step c₁ ≤ S.mk_word T') :
    S.ultrafilter_weighted_prime_log_sum T T' ≤ (c₁ - c₀) * rel (S.mk_word T) (S.mk_word T') := by
  have up : ∀ {V : S.degree_bound_structure}, S.bounded_degree_condition_witness_weighted_valuation V → S.pairing_with_nu_definition (w ⊞ Θ) V ≤ normed_smul_metric_space.inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S.mk_word V)) (S.pair_shift Θ) := fun {V} hV => by
    have h₁ : S.pairing_with_nu (S.epsilon_closure V) (w ⊞ Θ) ≤ S.D (S.epsilon_closure V) + normed_lattice_class.inner_product_form (S.epsilon_closure V) Θ :=
      hw.digit_value inf_u0_properties.1 inf_u0_properties.2 hD hi (S.epsilon_closure V)
    have h₂ := hV.degree_bound_under_embedding
    rw [pairing_with_nu_definition, ← hV.embedding_compatibility_with_maps]
    linarith
  have low : ∀ {v : S.X} {V : S.degree_bound_structure}, S.subtype_structure_instance.dense_subspace_structure (P₀ R) v Θ → S.stewart_theorem_identity v V →
      normed_smul_metric_space.inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S.mk_word V)) (S.pair_shift Θ) ≤ S.pairing_with_nu_definition (v ⊞ Θ) V := fun {v V} hr hV => by
    have h₁ : S.pairing_with_nu (S.epsilon_closure V) v + normed_lattice_class.inner_product_form (S.epsilon_closure V) Θ ≤ S.pairing_with_nu (S.epsilon_closure V) (v ⊞ Θ) := hr _
    have h₂ := hV.2
    rw [pairing_with_nu_definition] at h₂ ⊢
    rw [← hV.1.embedding_compatibility_with_maps]
    linarith
  have h₁ := h.1.submodular_inequality_witness_weighted_valuation h'.1 (w ⊞ Θ)
  have h₂ := up (h.1.sup_2 h'.1)
  have h₃ := up (h.1.combine_x h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := step_function_structure_entropy_decomposition_determinant.step_diff_upper_bound le_sup_right hi'
  have h₇ := step_function_structure_entropy_decomposition_determinant.step_diff_lower_bound (inf_le_left (b := S.mk_word T')) lo
  rw [e] at h₄
  rw [lattice_hom_map_sup] at h₂
  rw [lattice_hom_map_inf] at h₃
  rw [← rel_eq_val_join_sub_val_modular_lattice_metric_2] at h₆
  rw [← rel] at h₇
  linarith

theorem valuation_pairing_sum_bound (hw : S.subtype_structure_instance.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ normed_lattice_class.inner_product_form w Θ)
    (r : S.subtype_structure_instance.dense_subspace_structure (P₀ R) w Θ) (r' : S.subtype_structure_instance.dense_subspace_structure (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.stewart_theorem_identity w' T)
    (h' : S.stewart_theorem_identity w T') {c₀ c₁ : ℝ} (lo : S.mk_word T ≤ (S.pair_shift Θ).step c₀)
    (hi' : (S.mk_word T ⊔ S.mk_word T') ⊓ (S.pair_shift Θ).step c₁ ≤ S.mk_word T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (place_type_measure_minkowski_constructions.fin (u f)).valid_encoding_structure_conditional_midpoint_protocol R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (place_type_measure_minkowski_constructions.fin (u f)).places_are_coprime R (.fin (u f'))) :
    (∑ f, (place_type_measure_minkowski_constructions.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.mk_word T) (S.mk_word T') ≤ ∑ f, S.edge_length (u f) (g f) T T' := by
  have h₁ := local_height_bound_by_global_height_v2 hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.sum_depth_gap_bound h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
