import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace solution_to_translation

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem conjugate_fixes_non_special_element {S : galois_frame_structure L} {β : S.dependent_pair_type} (h : β ∉ S.count_in_N) : S.H_dominates_image β = β := by
  by_contra h'
  exact h (by simpa [galois_frame_structure.count_in_N] using h')

theorem action_membership_equiv {S : galois_frame_structure L} {β : S.dependent_pair_type} (h : β ∈ S.count_in_N) : S.H_dominates_image β ∈ S.count_in_N := by
  simp only [galois_frame_structure.count_in_N, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.involution_is_identity]
  exact Ne.symm h

theorem gen_negation_under_conjugation {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : full_reduction_structure_axioms X b M)
    {β : S.dependent_pair_type} (h : β ∈ S.count_in_N) : M.gen X (S.H_dominates_image β) = -M.gen X β := by
  obtain ⟨c, hc, -, hpq⟩ := (hM.par β).2.2 h
  have hp : M.par β ≠ 0 := fun hp => hc (by simpa [hp] using hpq.symm)
  have hq : M.par (S.H_dominates_image β) ≠ 0 := fun hq => hc (by simpa [hq] using hpq.symm)
  have hD : M.par β * X.D (M.par (S.H_dominates_image β)) + M.par (S.H_dominates_image β) * X.D (M.par β) = 0 := by
    have e := X.D.leibniz (M.par β) (M.par (S.H_dominates_image β))
    rw [hpq, X.D.map_algebraMap, smul_eq_mul, smul_eq_mul] at e
    exact e.symm
  simp only [reduction_problem_data.gen, h, action_membership_equiv h, ↓reduceIte]
  by_cases hd : X.D (M.par β) = 0
  · have hd' : X.D (M.par (S.H_dominates_image β)) = 0 := by
      rw [hd, mul_zero, add_zero] at hD
      exact (mul_eq_zero.1 hD).resolve_left hp
    simp [hd, hd']
  · have hd' : X.D (M.par (S.H_dominates_image β)) ≠ 0 := fun hd' => by
      rw [hd', mul_zero, zero_add] at hD
      exact (mul_eq_zero.1 hD).elim hq hd
    rw [eq_neg_iff_add_eq_zero, div_add_div _ _ hd' hd, div_eq_zero_iff]
    left
    linear_combination hD

theorem valuation_invariance_under_conjugation_gen {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : full_reduction_structure_axioms X b M)
    (β : S.dependent_pair_type) (x : F) : M.v (S.H_dominates_image β).1 (x / M.gen X (S.H_dominates_image β)) = M.v (S.H_dominates_image β).1 (x / M.gen X β) := by
  by_cases h : β ∈ S.count_in_N
  · rw [gen_negation_under_conjugation hM h, div_neg, Valuation.map_neg]
  · rw [conjugate_fixes_non_special_element h]

theorem valuation_algebra_map_scaling {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : full_reduction_structure_axioms X b M)
    (i : S.ι) (c : Ω) (x : F) : M.v i (algebraMap Ω F c * x) = b c * M.v i x := by
  rw [map_mul, hM.ext]

theorem positive_val_implies_lt_one {x : ℝ≥0} (h : 0 < neg_log x) : x < 1 := by
  have hx : x ≠ 0 := by rintro rfl; simp [neg_log] at h
  have hl : Real.log x < 0 := by simp only [neg_log] at h; linarith
  exact_mod_cast (Real.log_neg_iff (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx))).1 hl

theorem negative_val_implies_gt_one {x : ℝ≥0} (h : neg_log x < 0) : 1 < x := by
  have hx : x ≠ 0 := by rintro rfl; simp [neg_log] at h
  have hl : 0 < Real.log x := by simp only [neg_log] at h; linarith
  by_contra hle
  push Not at hle
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast hle)
  linarith

theorem explicit_formula_main (k : main_prop_structure) {t : Ω} (hB : transcendental_extension_setup L t) (b : ring_hom_data L t) (d : Derivation ℤ Ω Ω) (hd : d t = 1)
    (hL : ∀ c, d (algebraMap L Ω c) = 0) :
    ∃ c : L, ∀ x, b.1 (((t - algebraMap L Ω c) • d) x) ≤ b.1 x := by
  have key : ∀ (c : L) (u : Ω), u ≠ 0 → b.1 u < 1 → b.1 (((t - algebraMap L Ω c) • d) u) ≤ b.1 u →
      ∃ c : L, ∀ x, b.1 (((t - algebraMap L Ω c) • d) x) ≤ b.1 x := fun c u hu hu1 hdu =>
    ⟨c, (k.divisibility_condition L Ω t hB b _ u (fun c' => ⟨0, by simp [Derivation.smul_apply, hL]⟩) hu hu1 hdu).1⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · have ht : 1 < b.1 t := negative_val_implies_gt_one (by rw [h]; norm_num)
    have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; simp at ht
    refine key 0 t⁻¹ (inv_ne_zero height_of_finite_family_nonneg) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ht) (le_of_eq ?_)
    rw [Derivation.smul_apply, Derivation.leibniz_inv, hd, map_zero, sub_zero, smul_eq_mul, smul_eq_mul, mul_one,
      pow_two, mul_neg, ← mul_assoc, mul_inv_cancel₀ height_of_finite_family_nonneg, one_mul, Valuation.map_neg]
  · have hu1 : b.1 (t - algebraMap L Ω c) < 1 := positive_val_implies_lt_one (by rw [h]; norm_num)
    have hu0 : t - algebraMap L Ω c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      simp [neg_log] at h
    refine key c _ hu0 hu1 (le_of_eq ?_)
    rw [Derivation.smul_apply, map_sub, hd, hL, sub_zero, smul_eq_mul, mul_one]

theorem ratio_in_range_of_mapped_element [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation Ω F) {a g : F} (h : y.upper_tail_sup (y.to_fin_conversion g) a) :
    a / g ∈ y.R := by
  by_cases hg : g = 0
  · simp [hg]
  · exact (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds y.R hg).1 ((valuation_le_iff_relation hC y hg).2 h)

theorem algebraic_fraction_decomposition_conjugation_valuation_derivations {ρ : ℕ} (T φ and_of_pred ad f₀ gen : F) (κ hh lam f : Fin ρ → F) :
    ((f₀ - φ + ∑ j, T * κ j * (lam j - f j)) - (f₀ - ∑ j, T * κ j * f j)) / gen =
      (T * and_of_pred / ad - φ) / gen - T * ((and_of_pred / ad - ∑ j, κ j * hh j) / gen) -
        ∑ j, T * κ j * ((hh j - lam j) / gen) := by
  have h1 : ∑ j, T * κ j * (lam j - f j) = ∑ j, T * κ j * lam j - ∑ j, T * κ j * f j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, T * κ j * ((hh j - lam j) / gen) = (∑ j, T * κ j * hh j - ∑ j, T * κ j * lam j) / gen := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : T * ((and_of_pred / ad - ∑ j, κ j * hh j) / gen) = (T * and_of_pred / ad - ∑ j, T * κ j * hh j) / gen := by
    rw [show ∑ j, T * κ j * hh j = T * ∑ j, κ j * hh j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  rw [h1, h2, h3]
  ring

theorem scaled_sum_fraction_identity {ρ : ℕ} (T and_of_pred ad f₀ gen : F) (κ lam f : Fin ρ → F) :
    T * (∑ j, κ j * lam j - and_of_pred / ad) / gen =
      ((f₀ - T * and_of_pred / ad + ∑ j, T * κ j * (lam j - f j)) - (f₀ - ∑ j, T * κ j * f j)) / gen := by
  have h1 : ∑ j, T * κ j * (lam j - f j) = ∑ j, T * κ j * lam j - ∑ j, T * κ j * f j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : T * ∑ j, κ j * lam j = ∑ j, T * κ j * lam j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, mul_sub, h4]
  ring

theorem distribute_division_over_sum {ρ : ℕ} (x y z : F) (c l : Fin ρ → F) :
    (x - y + ∑ j, c j * l j) / z = -((y - x) / z) + ∑ j, c j * (l j / z) := by
  rw [add_div, Finset.sum_div]
  simp only [mul_div_assoc]
  ring

end solution_to_translation

open solution_to_translation in
theorem main_implication_9_extended_scheme_cofinal_bounds_3 : main_implication_9_extended_scheme_cofinal_bounds_2 := by
  intro k valuation_extension_property_via_adjoin hR hK L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF
  have hM := hP.model
  obtain ⟨d0, h_lift_d0, lift_witness, h_lift_2⟩ := hE.lift
  obtain ⟨c, hc⟩ := explicit_formula_main k hB b d0 h_lift_d0 lift_witness
  refine ⟨c, ?_⟩
  set τ := t - algebraMap L Ω c
  have hlift : good_element_condition_growth_sequence_moments (τ • d0) (τ • E.a) := fun x => by
    rw [Derivation.smul_apply, Derivation.smul_apply, h_lift_2 x, Algebra.smul_def, smul_eq_mul, map_mul]
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F E.X
  have hmem : ∀ j, η j ∈ E.X.R 2 0 := fun j => by
    rw [← hE.span]
    exact Submodule.subset_span ⟨j, rfl⟩
  have homomorphism_lift_via_surjection : ∀ j, frame_deriv_sum E.X (τ • E.a) (η j) = τ * E.κ j := fun j => by
    rw [show frame_deriv_sum E.X (τ • E.a) (η j) = θ (τ • d0) ⟨η j, hmem j⟩ from hθ _ _ hlift ⟨η j, hmem j⟩,
      hE.pair j, show frame_deriv_sum E.X E.a (η j) = θ d0 ⟨η j, hmem j⟩ from hθ _ _ h_lift_2 ⟨η j, hmem j⟩,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨C, hC⟩ := k.family L Ω F t hB E.X
  have degree_bound_eq_2 : ∀ j, b.1 (τ * E.κ j) ≤ frame_sup_norm_reduced_basis_valuation E.X 2 b.1 (η j) := fun j => by
    have h := k.sublevel_set_inclusion_2 L Ω F t hB hg C b (τ • d0) (τ • E.a) hlift (.inl hc) (η j) (by rw [hC]; exact hmem j)
    rw [← homomorphism_lift_via_surjection j]
    simpa only [derivation_interpolation_data.ν, hC] using h
  have hwb : ∀ j, w j ≠ 0 ∧ b.1 (w j) ≤ 1 := fun j => by
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := h
      obtain ⟨c', hc', hb', hpq⟩ := (hM.par β).2.2 (hP.sub hβ)
      have e := (algebraMap Ω F).injective ((hA.width β hβ).symm.trans hpq)
      rw [e]
      exact ⟨hc', hb'.le⟩
    · push Not at h
      rw [hA.one j h]
      simp
  have derivation_valuation_transfer_from_hypotheses : ∀ j, frame_sup_norm_reduced_basis_valuation E.X 2 b.1 (η j) = b.1 (w j) := fun j => by
    have h := hA.on (Pi.single j (w j) : Fin ρ → Ω)
    have hs : ∑ i, (Pi.single j (w j) : Fin ρ → Ω) i • (w i)⁻¹ • η i = η j := by
      rw [Fintype.sum_eq_single j (fun i hi => by simp [hi]), Pi.single_eq_same, smul_smul,
        mul_inv_cancel₀ (hwb j).1, one_smul]
    have hsup : (Finset.univ.sup fun i => b.1 ((Pi.single j (w j) : Fin ρ → Ω) i)) = b.1 (w j) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · by_cases hi : i = j
        · subst hi
          simp
        · simp [hi]
      · simpa using Finset.le_sup (f := fun i => b.1 ((Pi.single j (w j) : Fin ρ → Ω) i)) (Finset.mem_univ j)
    rw [← hs, ← hsup]
    exact h
  have hbase : ∀ j, b.1 (τ * E.κ j) ≤ b.1 (w j) := fun j => (degree_bound_eq_2 j).trans_eq (derivation_valuation_transfer_from_hypotheses j)
  have hcj : ∀ j, b.1 (τ * E.κ j) ≤ 1 := fun j => (hbase j).trans (hwb j).2
  obtain ⟨⟨f₀, hf₀⟩, hloc⟩ := hK L Ω F t hB E.X b S M hM.pre (τ • d0) (τ • E.a) hlift hc
  have add_order_eq_n : ∀ β y, M.Over y β → y.to_fin_conversion (M.gen E.X β) = E.X.K y :=
    (k.form.triple_from_pair L Ω F t hB hg E.X b S M hM).2.1
  obtain ⟨g, g_def_2⟩ : ∃ g : F, g = f₀ - ∑ j, algebraMap Ω F τ * algebraMap Ω F (E.κ j) * f j := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : S.dependent_pair_type → F, ∀ β, g' β = f₀ - (τ • E.a) (M.par β) / E.X.D (M.par β) +
      ∑ j, algebraMap Ω F τ * algebraMap Ω F (E.κ j) * (lam β j - f j) := ⟨_, fun _ => rfl⟩
  have hy : ∀ β y, M.Over y β → (g' β - g) / M.gen E.X β ∈ y.R := by
    intro β y hyo
    have hK1 := (k.def_X.valuation_ring_char Ω F y _).2 ((hloc β).1 y hyo)
    rw [show (τ • E.a) y.frame_K_of_other_place = algebraMap Ω F τ * E.a y.frame_K_of_other_place by
      rw [Derivation.smul_apply, Algebra.smul_def]] at hK1
    have hR1 : (E.a y.frame_K_of_other_place / E.X.D y.frame_K_of_other_place - ∑ j, algebraMap Ω F (E.κ j) * E.place_product_bound y.R j) / M.gen E.X β ∈ y.R := by
      apply ratio_in_range_of_mapped_element k.def_X y
      rw [add_order_eq_n β y hyo]
      simpa only [Algebra.smul_def] using hE.reg y
    have spectrum_map_composition_2 : ∀ j, (E.place_product_bound y.R j - lam β j) / M.gen E.X β ∈ y.R := fun j =>
      (k.def_X.valuation_ring_char Ω F y _).2 (hF.reg β y hyo j)
    rw [hg' β, g_def_2, algebraic_fraction_decomposition_conjugation_valuation_derivations (algebraMap Ω F τ) _ (E.a y.frame_K_of_other_place) (E.X.D y.frame_K_of_other_place) f₀ (M.gen E.X β)
      (fun j => algebraMap Ω F (E.κ j)) (E.place_product_bound y.R) (lam β) f]
    exact sub_mem (sub_mem hK1 (mul_mem (y.h_algebra_map_mem_3 τ) hR1))
      (sum_mem fun j _ => mul_mem (mul_mem (y.h_algebra_map_mem_3 τ) (y.h_algebra_map_mem_3 _)) (spectrum_map_composition_2 j))
  have log_height_bound : ∀ i j (x : F), M.v i x ≤ 1 →
      M.v i (algebraMap Ω F τ * algebraMap Ω F (E.κ j) * x) ≤ 1 := fun i j x hx => by
    rw [← map_mul, valuation_algebra_map_scaling hM]
    exact mul_le_one' (hcj j) hx
  have hv1 : ∀ β, M.v β.1 (g' β / M.gen E.X β) ≤ 1 := fun β => by
    rw [hg' β, distribute_division_over_sum]
    refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact (hf₀ β).1) ?_
    exact Valuation.map_sum_le _ fun j _ => log_height_bound _ j _ (hF.of_target β j)
  have hgg : ∀ i (x : F), M.v i (x / x) ≤ 1 := fun i x => by
    by_cases hx : x = 0 <;> simp [hx]
  have global_presentation_existence_conjecture_trivial : ∀ β, M.v (S.H_dominates_image β).1 (g' β / M.gen E.X β) ≤ 1 := fun β => by
    rw [hg' β, distribute_division_over_sum]
    refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact (hf₀ β).2) ?_
    refine Valuation.map_sum_le _ fun j _ => ?_
    have e : lam β j - f j = (lam (S.H_dominates_image β) j - f j) - (if (β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β then
        M.gen E.X β / (M.par β * M.par (S.H_dominates_image β)) else 0) := by
      rw [hF.iterated_99_composition β j]
      ring
    rw [e, sub_div, mul_sub]
    refine Valuation.map_sub_le _ (log_height_bound _ j _ (by rw [← valuation_invariance_under_conjugation_gen hM]; exact hF.of_target (S.H_dominates_image β) j)) ?_
    split_ifs with h_nilpotent_3
    · have hpp : M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F (w j) := by
        obtain ⟨h_prime_factor | h_prime_factor, rfl⟩ := h_nilpotent_3
        · exact hA.width β h_prime_factor
        · have e' := hA.width (S.H_dominates_image β) h_prime_factor
          rw [S.involution_is_identity, hA.H_dominates_image, mul_comm] at e'
          exact e'
      rw [hpp, show algebraMap Ω F τ * algebraMap Ω F (E.κ j) * (M.gen E.X β / algebraMap Ω F (w j) / M.gen E.X β) =
          algebraMap Ω F (τ * E.κ j * (w j)⁻¹) * (M.gen E.X β / M.gen E.X β) by
        simp only [map_mul, map_inv₀]
        ring, valuation_algebra_map_scaling hM]
      have hw : b.1 (τ * E.κ j * (w j)⁻¹) ≤ 1 :=
        calc b.1 (τ * E.κ j * (w j)⁻¹) = b.1 (τ * E.κ j) * b.1 (w j)⁻¹ := map_mul _ _ _
          _ ≤ b.1 (w j) * b.1 (w j)⁻¹ := mul_le_mul_of_nonneg_right (hbase j) (by positivity)
          _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (hwb j).1, map_one]
      exact mul_le_one' hw (hgg _ _)
    · simp
  have gen_val_le_one : ∀ β, M.v β.1 (g / M.gen E.X β) ≤ 1 :=
    hR L Ω F t hB hg E.X b S M hM P hP g fun β => ⟨g' β, hv1 β, global_presentation_existence_conjecture_trivial β, fun y hyo => by
      rw [← neg_sub, neg_div]
      exact (k.def_X.valuation_ring_char Ω F y _).1 (neg_mem (hy β y hyo))⟩
  refine ⟨fun j => hcj j, fun β => ?_, fun β o ho => ?_⟩
  · have hX : τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β =
        (g' β - g) / M.gen E.X β := by
      rw [hg' β, g_def_2]
      simp only [Derivation.smul_apply, Algebra.smul_def]
      exact scaled_sum_fraction_identity _ _ _ _ _ _ _ _
    rw [hX]
    simp only [reduction_problem_data.computable_with_exp_bound, Set.mem_ofPred_eq]
    refine ⟨fun y hyo => (k.def_X.valuation_ring_char Ω F y _).1 (hy β y hyo), ?_, ?_⟩ <;> rw [sub_div]
    · exact Valuation.map_sub_le _ (hv1 β) (gen_val_le_one β)
    · exact Valuation.map_sub_le _ (global_presentation_existence_conjecture_trivial β) (by rw [← valuation_invariance_under_conjugation_gen hM]; exact gen_val_le_one (S.H_dominates_image β))
  · have h := ((hloc β).2 o ho).1
    convert h using 1
    simp only [Derivation.smul_apply, Algebra.smul_def]
    ring

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
