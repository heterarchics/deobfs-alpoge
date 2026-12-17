import Proofs.valuation_deriv_axioms
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

namespace compatible_derivations

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F)

theorem derivation_bound_monotone (hP : valuation_surjective_reduced_basis_valuation) {a : Derivation ℤ F F} {D D' : Finset (valuation_subring_data_reduced_basis_valuation k F)} {N N' : ℕ}
    (h : valuation_height_bounds_2 a D (fun P => P.frame_K_of_other_place) N) (hD : D ⊆ D') (hN : N ≤ N') (h1 : 1 ≤ N') :
    valuation_height_bounds_2 a D' (fun P => P.frame_K_of_other_place) N' := by
  refine ⟨fun P _ => ?_, fun P hP' => h.2 P fun hm => hP' (hD hm)⟩
  by_cases hm : P ∈ D
  · exact ⟨(h.1 P hm).1, P.val_mono_valuation_algebraic_properties_3 (by omega) (h.1 P hm).2⟩
  · exact ⟨P.valuation_uniformizer_val hP, P.val_mono_valuation_algebraic_properties_3 (by omega) (h.2 P hm)⟩

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem derivation_relation_additive {d d' : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : good_element_condition_growth_sequence_moments d a) (ha' : good_element_condition_growth_sequence_moments d' a') :
    good_element_condition_growth_sequence_moments (d + d') (a + a') := fun c => by
  rw [Derivation.add_apply, Derivation.add_apply, ha c, ha' c, map_add]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem derivation_smul_preserves (c : k) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : good_element_condition_growth_sequence_moments d a) :
    good_element_condition_growth_sequence_moments (c • d) (algebraMap k F c • a) := fun e => by
  rw [Derivation.smul_apply, Derivation.smul_apply, ha e, smul_eq_mul, smul_eq_mul, map_mul]

theorem compatible_derivation_finite_expansion (hP : valuation_surjective_reduced_basis_valuation) (effective_transfer_hyp : has_compatible_deriv_val_axioms) (k_subset_s : derivation_sum_formula) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (ha : good_element_condition_growth_sequence_moments d a) : ∃ (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) (N : ℕ), ∀ D' N', D ⊆ D' → N ≤ N' →
      ∀ q ∈ X.R 2 0, frame_deriv_sum X a q = ∑ P ∈ D', P.basis_enum P.frame_K_of_other_place (-1) (q / X.D P.frame_K_of_other_place ^ 2 * a P.frame_K_of_other_place) := by
  obtain ⟨⟨D, N, h⟩, -⟩ := effective_transfer_hyp k F X d a ha
  refine ⟨D, N + 1, fun D' N' hD hN q hq => ?_⟩
  exact k_subset_s k F X d a D' _ N' ha (derivation_bound_monotone hP h hD (by omega) (by omega)) q hq

theorem compatible_derivation_additivity (hL : conjecture_bundle_reduced_basis_valuation) (hCf : has_valuation_axioms) (effective_transfer_hyp : has_compatible_deriv_val_axioms) (k_subset_s : derivation_sum_formula) {d d' : Derivation ℤ k k}
    {a a' : Derivation ℤ F F} (ha : good_element_condition_growth_sequence_moments d a) (ha' : good_element_condition_growth_sequence_moments d' a') (q : F) (hq : q ∈ X.R 2 0) :
    frame_deriv_sum X (a + a') q = frame_deriv_sum X a q + frame_deriv_sum X a' q := by
  obtain ⟨D₁, N₁, e₁⟩ := compatible_derivation_finite_expansion X hL.h_val_surjective effective_transfer_hyp k_subset_s ha
  obtain ⟨D₂, N₂, e₂⟩ := compatible_derivation_finite_expansion X hL.h_val_surjective effective_transfer_hyp k_subset_s ha'
  obtain ⟨D₃, N₃, e₃⟩ := compatible_derivation_finite_expansion X hL.h_val_surjective effective_transfer_hyp k_subset_s (derivation_relation_additive ha ha')
  rw [e₁ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₂ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₃ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Derivation.add_apply, mul_add]
  exact (hCf k F X P _ (P.valuation_uniformizer_val hL.h_val_surjective)).1 _ _ _

theorem compatible_derivation_smul_eval (hL : conjecture_bundle_reduced_basis_valuation) (hCf : has_valuation_axioms) (effective_transfer_hyp : has_compatible_deriv_val_axioms) (k_subset_s : derivation_sum_formula) (c : k) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : good_element_condition_growth_sequence_moments d a) (q : F) (hq : q ∈ X.R 2 0) :
    frame_deriv_sum X (algebraMap k F c • a) q = c * frame_deriv_sum X a q := by
  obtain ⟨D₁, N₁, e₁⟩ := compatible_derivation_finite_expansion X hL.h_val_surjective effective_transfer_hyp k_subset_s ha
  obtain ⟨D₂, N₂, e₂⟩ := compatible_derivation_finite_expansion X hL.h_val_surjective effective_transfer_hyp k_subset_s (derivation_smul_preserves c ha)
  rw [e₁ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_left (by omega) q hq,
    e₂ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_right (by omega) q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.valuation_uniformizer_val hL.h_val_surjective)).2.1, Derivation.smul_apply, smul_eq_mul,
    Algebra.smul_def]
  ring_nf

theorem compatible_derivation_eval_add (hL : conjecture_bundle_reduced_basis_valuation) (hCf : has_valuation_axioms) (effective_transfer_hyp : has_compatible_deriv_val_axioms) (k_subset_s : derivation_sum_formula) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : good_element_condition_growth_sequence_moments d a) (q q' : F) (hq : q ∈ X.R 2 0) (hq' : q' ∈ X.R 2 0) :
    frame_deriv_sum X a (q + q') = frame_deriv_sum X a q + frame_deriv_sum X a q' := by
  obtain ⟨D, N, e⟩ := compatible_derivation_finite_expansion X hL.h_val_surjective effective_transfer_hyp k_subset_s ha
  rw [e D N le_rfl le_rfl _ (add_mem hq hq'), e D N le_rfl le_rfl q hq, e D N le_rfl le_rfl q' hq',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [add_div, add_mul]
  exact (hCf k F X P _ (P.valuation_uniformizer_val hL.h_val_surjective)).1 _ _ _

theorem compatible_derivation_eval_smul (hL : conjecture_bundle_reduced_basis_valuation) (hCf : has_valuation_axioms) (effective_transfer_hyp : has_compatible_deriv_val_axioms) (k_subset_s : derivation_sum_formula) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : good_element_condition_growth_sequence_moments d a) (c : k) (q : F) (hq : q ∈ X.R 2 0) :
    frame_deriv_sum X a (c • q) = c * frame_deriv_sum X a q := by
  obtain ⟨D, N, e⟩ := compatible_derivation_finite_expansion X hL.h_val_surjective effective_transfer_hyp k_subset_s ha
  rw [e D N le_rfl le_rfl _ (Submodule.smul_mem _ c hq), e D N le_rfl le_rfl q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.valuation_uniformizer_val hL.h_val_surjective)).2.1, Algebra.smul_def, Algebra.smul_def]
  ring_nf

theorem compatible_derivation_inner_zero (hL : conjecture_bundle_reduced_basis_valuation) (h_intro_92 : has_derivative_axioms) (f q : F) : frame_deriv_sum X (node_image X f) q = 0 := by
  have h : ∀ P : valuation_subring_data_reduced_basis_valuation k F, X.residue_map_abbrev P (q * node_image X f P.frame_K_of_other_place / X.D P.frame_K_of_other_place) = X.residue_map_abbrev P (q * f) := fun P => by
    rw [((h_intro_92 k F X).2.1 f).2]
    have := Frame.frame_derivative_nonzero_at_root_reduced_basis_valuation hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value X P (P.valuation_uniformizer_val hL.h_val_surjective)
    congr 1
    field_simp
  obtain ⟨S, hS, hsum⟩ := hL.residue_sum_zero_2 k F X (q * f)
  unfold frame_deriv_sum
  rw [finsum_congr h, finsum_eq_sum_of_support_subset _ (s := S) fun P hP => ?_]
  · exact hsum
  · by_contra hn
    exact hP (hS P hn)

theorem compatible_derivation_unique_eval (hL : conjecture_bundle_reduced_basis_valuation) (hCf : has_valuation_axioms) (h_intro_92 : has_derivative_axioms) (effective_transfer_hyp : has_compatible_deriv_val_axioms) (k_subset_s : derivation_sum_formula)
    {d : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : good_element_condition_growth_sequence_moments d a) (ha' : good_element_condition_growth_sequence_moments d a') (q : F)
    (hq : q ∈ X.R 2 0) : frame_deriv_sum X a' q = frame_deriv_sum X a q := by
  rw [((h_intro_92 k F X).2.2.2 d a ha).1 a' ha', compatible_derivation_additivity X hL hCf effective_transfer_hyp k_subset_s ha ((h_intro_92 k F X).2.1 _).1 q hq,
    compatible_derivation_inner_zero X hL h_intro_92, add_zero]

end compatible_derivations

open compatible_derivations in
theorem main_compatibility_result : prop_b_lattice_reduction_core := by
  intro hL hCf h_intro_92 effective_transfer_hyp k_subset_s k F _ _ _ _ X
  choose A hA using fun d : Derivation ℤ k k => ((h_intro_92 k F X).1 d 0).exists
  refine ⟨LinearMap.mk₂ k (fun d (q : X.R 2 0) => frame_deriv_sum X (A d) q) (fun d d' q => ?_) (fun c d q => ?_)
    (fun d q q' => ?_) (fun c d q => ?_), fun d a ha q => ?_⟩
  · rw [← compatible_derivation_unique_eval X hL hCf h_intro_92 effective_transfer_hyp k_subset_s (hA (d + d')).1 (derivation_relation_additive (hA d).1 (hA d').1) q q.2,
      compatible_derivation_additivity X hL hCf effective_transfer_hyp k_subset_s (hA d).1 (hA d').1 q q.2]
  · rw [smul_eq_mul, ← compatible_derivation_smul_eval X hL hCf effective_transfer_hyp k_subset_s c (hA d).1 q q.2]
    exact (compatible_derivation_unique_eval X hL hCf h_intro_92 effective_transfer_hyp k_subset_s (hA (c • d)).1 (derivation_smul_preserves c (hA d).1) q q.2).symm
  · rw [Submodule.coe_add]
    exact compatible_derivation_eval_add X hL hCf effective_transfer_hyp k_subset_s (hA d).1 q q' q.2 q'.2
  · rw [Submodule.coe_smul, smul_eq_mul]
    exact compatible_derivation_eval_smul X hL hCf effective_transfer_hyp k_subset_s (hA d).1 c q q.2
  · rw [LinearMap.mk₂_apply]
    exact compatible_derivation_unique_eval X hL hCf h_intro_92 effective_transfer_hyp k_subset_s (hA d).1 ha q q.2

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
