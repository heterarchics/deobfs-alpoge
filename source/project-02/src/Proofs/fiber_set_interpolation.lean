import Proofs.ultraproduct_fiber_transfer
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.fiber_set_decomposition

open reduced_basis_valuation Filter
open scoped Classical

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K]

omit [alg_closed_char_zero_with_transcendental_ext k K] in
theorem frame_x_minus_algebraMap_ne_zero (X : Frame k K) (c : k) : X.x - algebraMap k K c ≠ 0 := by
  intro h
  have h1 := congrArg X.D h
  rw [map_sub, X.hD, Derivation.map_algebraMap, map_zero, sub_zero] at h1
  exact one_ne_zero h1

def fiber_of_p (X : Frame k K) (c : k) : Set (valuation_subring_data_reduced_basis_valuation k K) := {y | y.upper_tail_sup 1 (X.x - algebraMap k K c)}

theorem fiber_set_finite (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k K) (c : k) : (fiber_of_p X c).Finite :=
  (hL.valuation_finite_support_3 k K _ (frame_x_minus_algebraMap_ne_zero X c)).subset fun P hP => by
    have h1 := (P.iff_le_valuation (frame_x_minus_algebraMap_ne_zero X c)).mp hP
    show P.to_fin_conversion (X.x - algebraMap k K c) ≠ 0
    omega

omit [alg_closed_char_zero_with_transcendental_ext k K] in
theorem fiber_sum_decomposition_lemma (X : Frame k K) (c : k) (ψ : valuation_subring_data_reduced_basis_valuation k K → k) : fiber_sum_evaluation X c ψ = ∑ᶠ y ∈ fiber_of_p X c, ψ y := rfl

theorem fiber_set_membership_characterization (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k K) (c : k) (P : valuation_subring_data_reduced_basis_valuation k K) :
    P ∈ fiber_of_p X c ↔ P.upper_tail_sup 0 X.x ∧ P.val X.x = c := by
  constructor
  · intro h
    refine ⟨?_, P.val_one_eq hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx h⟩
    have h1 := hL.multiplicative_to_additive_valuation k K P 0 _ _ (P.val_mono_valuation_algebraic_properties_3 (by norm_num) h) (P.zero_algebraMap hL.trivial_on_base c)
    rwa [sub_add_cancel] at h1
  · rintro ⟨h0, frame_derivative_formula⟩
    have h1 := P.val_residue_exists hL.val_residue_approx h0
    rwa [frame_derivative_formula] at h1

variable {s : ℕ}

def evaluation_2 (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : k :=
  b p.1 + ((p.2.2 : ℕ) : k) * (b p.2.1 - b p.1)

def stab_sup_pi (X : Frame k K) (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : Set (valuation_subring_data_reduced_basis_valuation k K) :=
  if evaluation_2 b p ∈ Set.range b then ∅ else fiber_of_p X (evaluation_2 b p)

theorem bounded_vectors_union_decomposition (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k K) (b : Fin s → k) (L : ℕ) :
    clamped_quantized_step X b L = ⋃ p : Fin s × Fin s × Fin (L + 1), stab_sup_pi X b p := by
  ext P
  simp only [clamped_quantized_step, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨h0, hnr, a, j, l, hl, frame_derivative_formula⟩
    have hp : evaluation_2 b ((a, j, ⟨l, by omega⟩) : Fin s × Fin s × Fin (L + 1)) = P.val X.x := by
      simp [evaluation_2, frame_derivative_formula]
    refine ⟨(a, j, ⟨l, by omega⟩), ?_⟩
    simp only [stab_sup_pi, hp ▸ hnr, ↓reduceIte]
    exact (fiber_set_membership_characterization hL X _ P).mpr ⟨h0, hp.symm⟩
  · rintro ⟨p, hp⟩
    rw [stab_sup_pi] at hp
    split_ifs at hp with h
    · exact absurd hp (Set.notMem_empty _)
    · obtain ⟨h0, frame_derivative_formula⟩ := (fiber_set_membership_characterization hL X _ P).mp hp
      exact ⟨h0, frame_derivative_formula ▸ h, p.1, p.2.1, p.2.2, by have := p.2.2.isLt; omega, by rw [frame_derivative_formula]; rfl⟩

theorem frame_solution_set_finite (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k K) (b : Fin s → k) (L : ℕ) : (clamped_quantized_step X b L).Finite := by
  rw [bounded_vectors_union_decomposition hL]
  refine Set.finite_iUnion fun p => ?_
  rw [stab_sup_pi]
  split_ifs
  · exact Set.finite_empty
  · exact fiber_set_finite hL X _

end One

section frame_unbounded_filtration

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [alg_closed_char_zero_with_transcendental_ext k₀ F₀]
  [∀ i, alg_closed_char_zero_with_transcendental_ext k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} {X₀ : Frame k₀ F₀}
  {X : ∀ i, Frame k (F i)} {sp : ∀ i, valuation_subring_data_reduced_basis_valuation k₀ F₀ → valuation_subring_data_reduced_basis_valuation k (F i)}

theorem fiber_set_eventually_image (hL : conjecture_bundle_reduced_basis_valuation) (h_intro_130 : structure_good_function U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (homogeneous_submodule_as_span : ideal_transfer_structure U φ Φ sp) (c : k₀) : ∀ᶠ i in U, fiber_of_p (X i) (φ i c) = sp i '' fiber_of_p X₀ c := by
  set f := X₀.x - algebraMap k₀ F₀ c with hf_def
  have rational_in_zmultiples_implies_zero : f ≠ 0 := frame_x_minus_algebraMap_ne_zero X₀ c
  have morphism_evaluation_at_points := hL.valuation_finite_support_3 k₀ F₀ f rational_in_zmultiples_implies_zero
  have hf : ∀ᶠ i in U, Φ i f = (X i).x - algebraMap k (F i) (φ i c) := by
    filter_upwards [h_intro_130.hom.sub_2 X₀.x (algebraMap k₀ F₀ c), hx, h_intro_130.comm c] with i h1 h2 h3
    rw [h1, h2, h3]
  have h1 : ∀ᶠ i in U, ∀ P ∈ {P : valuation_subring_data_reduced_basis_valuation k₀ F₀ | P.to_fin_conversion f ≠ 0}, ((sp i P).upper_tail_sup 1 (Φ i f) ↔ P.upper_tail_sup 1 f) :=
    (eventually_all_finite morphism_evaluation_at_points).mpr fun P _ => homogeneous_submodule_as_span.ge P 1 f
  filter_upwards [hf, h1, homogeneous_submodule_as_span.surjective_cover f, h_intro_130.hom.map_ne_zero_2 rational_in_zmultiples_implies_zero] with i hfi const_integrable h_normal_form kernel_nonzero
  ext Q
  simp only [fiber_of_p, Set.mem_ofPred_eq, Set.mem_image]
  rw [← hfi, ← hf_def]
  constructor
  · intro hQ
    have h_q_plus_one_bound := (Q.iff_le_valuation kernel_nonzero).mp hQ
    obtain ⟨P, hP, rfl⟩ := h_normal_form Q (by omega)
    exact ⟨P, (const_integrable P hP).mp hQ, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    have hP1 := (P.iff_le_valuation rational_in_zmultiples_implies_zero).mp hP
    exact (const_integrable P (show P.to_fin_conversion f ≠ 0 by omega)).mpr hP

omit [alg_closed_char_zero_with_transcendental_ext k₀ F₀] [∀ i, alg_closed_char_zero_with_transcendental_ext k (F i)] in
theorem specialization_injOn_eventually (homogeneous_submodule_as_span : ideal_transfer_structure U φ Φ sp) {S : Set (valuation_subring_data_reduced_basis_valuation k₀ F₀)} (hS : S.Finite) :
    ∀ᶠ i in U, Set.InjOn (sp i) S := by
  have h : ∀ᶠ i in U, ∀ P ∈ S, ∀ P' ∈ S, P ≠ P' → sp i P ≠ sp i P' :=
    (eventually_all_finite hS).mpr fun P _ => (eventually_all_finite hS).mpr fun P' _ => by
      by_cases h : P = P'
      · exact .of_forall fun _ h' => absurd h h'
      · exact (homogeneous_submodule_as_span.inj P P' h).mono fun _ hi _ => hi
  filter_upwards [h] with i hi P hP P' hP' he
  by_contra kernel_nonzero
  exact hi P hP P' hP' kernel_nonzero he

theorem weighted_sum_compatibility (hL : conjecture_bundle_reduced_basis_valuation) (h_intro_130 : structure_good_function U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (homogeneous_submodule_as_span : ideal_transfer_structure U φ Φ sp) (c : k₀) (h_iso_2 : valuation_subring_data_reduced_basis_valuation k₀ F₀ → k₀) (ψ : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i) → k)
    (hψ : ∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (h_iso_2 P)) :
    ∀ᶠ i in U, fiber_sum_evaluation (X i) (φ i c) (ψ i) = φ i (fiber_sum_evaluation X₀ c h_iso_2) := by
  have hS := fiber_set_finite hL X₀ c
  filter_upwards [fiber_set_eventually_image hL h_intro_130 hx homogeneous_submodule_as_span c, specialization_injOn_eventually homogeneous_submodule_as_span hS,
    (eventually_all_finite hS).mpr fun P _ => hψ P, h_intro_130.const.growth_bound_finset_sum hS.toFinset h_iso_2] with i h1 h2 h3 h4
  rw [fiber_sum_decomposition_lemma, fiber_sum_decomposition_lemma, h1, finsum_mem_image h2, finsum_mem_eq_finite_toFinset_sum _ hS,
    finsum_mem_eq_finite_toFinset_sum _ hS, h4]
  exact Finset.sum_congr rfl fun P hP => h3 P (hS.mem_toFinset.mp hP)

theorem weighted_step_sum_transfer_along_ultrafilter (hL : conjecture_bundle_reduced_basis_valuation) (h_intro_130 : structure_good_function U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (homogeneous_submodule_as_span : ideal_transfer_structure U φ Φ sp) (z : Fin 2 → F₀) (J : ℕ × ℕ × ℕ) (f : F₀) :
    ∀ᶠ i in U, weighted_step_sum (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (weighted_step_sum X₀ z J f) := by
  have hψ : ∀ P, ∀ᶠ i in U, (sp i P).val (Φ i f) * (sp i P).val (Φ i (z 0)) ^ J.2.1 *
      (sp i P).val (Φ i (z 1)) ^ J.2.2 = φ i (P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2) := by
    intro P
    filter_upwards [homogeneous_submodule_as_span.val P f, homogeneous_submodule_as_span.val P (z 0), homogeneous_submodule_as_span.val P (z 1),
      h_intro_130.const.mul (P.val f * P.val (z 0) ^ J.2.1) (P.val (z 1) ^ J.2.2),
      h_intro_130.const.mul (P.val f) (P.val (z 0) ^ J.2.1), h_intro_130.const.pow (P.val (z 0)) J.2.1,
      h_intro_130.const.pow (P.val (z 1)) J.2.2] with i h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7
    rw [h4, h5, reduction_coordinate_height_dichotomy, h7, h1, h2, h3]
  filter_upwards [weighted_sum_compatibility hL h_intro_130 hx homogeneous_submodule_as_span (J.1 : k₀)
    (fun P => P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2)
    (fun i Q => Q.val (Φ i f) * Q.val (Φ i (z 0)) ^ J.2.1 * Q.val (Φ i (z 1)) ^ J.2.2) hψ, h_intro_130.const.natCast J.1] with i h1 h2
  simp only [weighted_step_sum]
  rw [← h2]
  exact h1

theorem fiber_at_interpolation_compatibility (hL : conjecture_bundle_reduced_basis_valuation) (h_intro_130 : structure_good_function U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (homogeneous_submodule_as_span : ideal_transfer_structure U φ Φ sp) {s : ℕ} (b : Fin s → k₀) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) :
    ∀ᶠ i in U, stab_sup_pi (X i) (fun j => φ i (b j)) p = sp i '' stab_sup_pi X₀ b p := by
  have ht : ∀ᶠ i in U, evaluation_2 (fun j => φ i (b j)) p = φ i (evaluation_2 b p) := by
    filter_upwards [h_intro_130.const.add (b p.1) (((p.2.2 : ℕ) : k₀) * (b p.2.1 - b p.1)),
      h_intro_130.const.mul ((p.2.2 : ℕ) : k₀) (b p.2.1 - b p.1), h_intro_130.const.sub_2 (b p.2.1) (b p.1),
      h_intro_130.const.natCast (p.2.2 : ℕ)] with i h1 h2 h3 h4
    rw [evaluation_2, evaluation_2, h1, h2, h3, h4]
  by_cases hr : evaluation_2 b p ∈ Set.range b
  · obtain ⟨m, hm⟩ := hr
    filter_upwards [ht] with i hi
    have h1 : evaluation_2 (fun j => φ i (b j)) p ∈ Set.range fun j => φ i (b j) := ⟨m, by rw [hi]; show φ i (b m) = _; rw [hm]⟩
    have h2 : evaluation_2 b p ∈ Set.range b := ⟨m, hm⟩
    simp only [stab_sup_pi, h1, h2, ↓reduceIte, Set.image_empty]
  · have kernel_nonzero : ∀ᶠ i in U, ∀ m, φ i (b m) ≠ φ i (evaluation_2 b p) :=
      eventually_all.mpr fun m => h_intro_130.const.map_ne_x fun h => hr ⟨m, h⟩
    filter_upwards [ht, kernel_nonzero, fiber_set_eventually_image hL h_intro_130 hx homogeneous_submodule_as_span (evaluation_2 b p)] with i h1 h2 h3
    have h4 : evaluation_2 (fun j => φ i (b j)) p ∉ Set.range fun j => φ i (b j) := by
      rintro ⟨m, hm⟩
      exact h2 m (hm.trans h1)
    simp only [stab_sup_pi, h4, hr, ↓reduceIte]
    rw [h1, h3]

theorem filter_eventually_image_eq (hL : conjecture_bundle_reduced_basis_valuation) (h_intro_130 : structure_good_function U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (homogeneous_submodule_as_span : ideal_transfer_structure U φ Φ sp) {s : ℕ} (b : Fin s → k₀) (L : ℕ) :
    ∀ᶠ i in U, clamped_quantized_step (X i) (fun j => φ i (b j)) L = sp i '' clamped_quantized_step X₀ b L := by
  filter_upwards [eventually_all.mpr fun p => fiber_at_interpolation_compatibility hL h_intro_130 hx homogeneous_submodule_as_span b (L := L) p] with i hi
  rw [bounded_vectors_union_decomposition hL, bounded_vectors_union_decomposition hL, Set.image_iUnion]
  exact Set.iUnion_congr hi

end frame_unbounded_filtration

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.fiber_set_decomposition

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open reduced_basis_valuation fiber_set_decomposition

theorem trivial_proposition_chain_b : lattice_reduction_implication_chain_b := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_intro_130 X₀ X sp hx homogeneous_submodule_as_span
  exact ⟨fun c h_iso_2 ψ hψ => weighted_sum_compatibility hL h_intro_130 hx homogeneous_submodule_as_span c h_iso_2 ψ hψ, fun z J f => weighted_step_sum_transfer_along_ultrafilter hL h_intro_130 hx homogeneous_submodule_as_span z J f,
    fun s b L => ⟨frame_solution_set_finite hL X₀ b L, filter_eventually_image_eq hL h_intro_130 hx homogeneous_submodule_as_span b L⟩⟩

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
