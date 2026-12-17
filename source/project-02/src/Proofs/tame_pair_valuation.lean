import Proofs.valuation_algebraic_laws
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.frame_valuation_properties
open reduced_basis_valuation
set_option linter.unusedSectionVars false

theorem tame_pair_double_plus_one {P : Type} [has_nat_size P] {g : P → ℕ} (tg : admissible_growth g) : admissible_growth fun π => 2 * g π + 1 :=
  ((admissible_growth.const 2).mul tg).add (.const 1)

theorem existential_preservation_under_tame (pb : quasi_module_structure) {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure}
    {R : ∀ π x, valuation_subring_data_reduced_basis_valuation ℂ (C π x).K → Prop} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C)
    (hR : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) Q, vanishes_at_ratio Γ' (ρ.pull_2 C) Q →
      norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : norm_decomposition Γ fun π x => ∃ Q, R π x Q := by
  refine norm_decomposition.congr (pb.ex (W := fun _ => Unit) (R := fun π x Q => R π x (Q ())) hc (uniform_measure_bound.const Unit)
    fun Γ' ρ Q hQ => hR Γ' ρ _ (hQ.forget_2 (Hom.id_2 Γ') fun _ => ())) fun π x => ?_
  exact ⟨fun ⟨Q, h⟩ => ⟨fun _ => Q, h⟩, fun ⟨Q, h⟩ => ⟨_, h⟩⟩

theorem universal_preservation_under_tame (dl : forcing_relation_axioms) (pb : quasi_module_structure) {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure}
    {R : ∀ π x, valuation_subring_data_reduced_basis_valuation ℂ (C π x).K → Prop} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C)
    (hR : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) Q, vanishes_at_ratio Γ' (ρ.pull_2 C) Q →
      norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : norm_decomposition Γ fun π x => ∀ Q, R π x Q :=
  norm_decomposition.congr (dl.not (existential_preservation_under_tame pb (R := fun π x Q => ¬R π x Q) hc fun Γ' ρ Q hQ => dl.not (hR Γ' ρ Q hQ)))
    fun _ _ => not_exists_not.symm

theorem uniqueness_under_tame (fd : frame_properties_hold) (dl : forcing_relation_axioms) (kl : extended_defining_structure) (pb : quasi_module_structure) {Γ : reduction_problem_data}
    {C : ∀ π, Γ.X π → two_generator_field_structure} {Q Q' : ∀ π x, valuation_subring_data_reduced_basis_valuation ℂ (C π x).K} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hQ : vanishes_at_ratio Γ C Q)
    (hQ' : vanishes_at_ratio Γ C Q') : norm_decomposition Γ fun π x => Q π x = Q' π x := by
  obtain ⟨g, tg, hg⟩ := kl.base_degree_dominates_2 hc
  refine norm_decomposition.congr (kl.h_congr (R := fun π x f => (Q π x).upper_tail_sup 1 f → (Q' π x).upper_tail_sup 1 f) (fun π => g π + 1) hc
    (tg.add (.const 1)) ?_ fun Γ' ρ f hf => dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (pb.zero (hc.pull ρ) (hQ'.pull ρ) hf)) fun π x => ?_
  · intro π x h
    obtain ⟨pair_zero_eq_encode_decode_state, h_second_component_22, rational_in_zmultiples_implies_zero⟩ := (fd ℂ (C π x).K).single (Q π x)
    have e : Q' π x = Q π x :=
      (rational_in_zmultiples_implies_zero _).1 (h pair_zero_eq_encode_decode_state (h_second_component_22.trans (Nat.add_le_add_right (hg π x) 1)) ((rational_in_zmultiples_implies_zero _).2 rfl))
    exact fun f hf => e ▸ hf
  · constructor
    · intro e f hf
      exact e ▸ hf
    · intro h
      obtain ⟨pair_zero_eq_encode_decode_state, -, rational_in_zmultiples_implies_zero⟩ := (fd ℂ (C π x).K).single (Q π x)
      exact ((rational_in_zmultiples_implies_zero _).1 (h pair_zero_eq_encode_decode_state ((rational_in_zmultiples_implies_zero _).2 rfl))).symm

section
variable {K : Type} [Field K] [Algebra ℂ K] [alg_closed_char_zero_with_transcendental_ext ℂ K]

theorem valuation_zero_iff_shift_one (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) (f : K) :
    P.upper_tail_sup 0 f ↔ ∃ c : ℂ, P.upper_tail_sup 1 (f - algebraMap ℂ K c) := by
  constructor
  · intro h
    exact ⟨_, L.val_residue_approx ℂ K P f h⟩
  · rintro ⟨c, hc⟩
    have h1 : P.upper_tail_sup 0 (algebraMap ℂ K c) := by
      by_cases c0 : c = 0
      · left
        simp [c0]
      · exact Or.inr (valuation_complex_scalar_zero L P c0).ge
    have := val_add_valuation_algebraic_properties_3 L P (val_mono_valuation_algebraic_properties_3 P (by norm_num) hc) h1
    rwa [sub_add_cancel] at this

theorem valuation_inverse_mul_bound (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) (f : K) (a : ℂ) :
    a = P.val f ↔ P.upper_tail_sup 1 (f - algebraMap ℂ K a) ∨ (¬P.upper_tail_sup 0 f ∧ a = 0) := by
  constructor
  · rintro rfl
    by_cases h : P.upper_tail_sup 0 f
    · exact Or.inl (L.val_residue_approx ℂ K P f h)
    · refine Or.inr ⟨h, ?_⟩
      unfold valuation_subring_data_reduced_basis_valuation.val
      rw [dif_neg]
      exact fun hc => h ((valuation_zero_iff_shift_one L P f).2 hc)
  · rintro (h | ⟨h, rfl⟩)
    · have h0 : P.upper_tail_sup 0 f := (valuation_zero_iff_shift_one L P f).2 ⟨a, h⟩
      have frame_derivative_formula := L.val_residue_approx ℂ K P f h0
      have := val_sub_valuation_algebraic_properties_3 L P frame_derivative_formula h
      rw [sub_sub_sub_cancel_left, ← map_sub] at this
      by_contra kernel_nonzero
      exact val_one_not L P (sub_ne_zero.2 kernel_nonzero) this
    · unfold valuation_subring_data_reduced_basis_valuation.val
      rw [dif_neg]
      exact fun hc => h ((valuation_zero_iff_shift_one L P f).2 hc)

theorem unit_divisibility_bound (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {u t : K} (hu : u ≠ 0) (ht : P.to_fin_conversion t = 1)
    (h : P.upper_tail_sup 1 t → P.upper_tail_sup 0 (t / u)) : P.to_fin_conversion u ≤ 1 := by
  have height_of_finite_family_nonneg := unit_valuation_nonzero_frame_valuation_properties P ht
  have h1 := h (Or.inr ht.ge)
  rw [le_of_val_iff_le_val P (div_ne_zero height_of_finite_family_nonneg hu), valuation_div_subtracts L P height_of_finite_family_nonneg hu, ht] at h1
  omega

theorem unit_division_valuation (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {u : K} (hu : u ≠ 0) (h : P.to_fin_conversion u ≤ 1) (f : K)
    (hf : P.upper_tail_sup 1 f) : P.upper_tail_sup 0 (f / u) := by
  by_cases pair_zero_eq_encode_decode_state : f = 0
  · left
    simp [pair_zero_eq_encode_decode_state]
  · rw [le_of_val_iff_le_val P pair_zero_eq_encode_decode_state] at hf
    rw [le_of_val_iff_le_val P (div_ne_zero pair_zero_eq_encode_decode_state hu), valuation_div_subtracts L P pair_zero_eq_encode_decode_state hu]
    omega

theorem unit_valuation_characterization (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) (u : K) :
    P.to_fin_conversion u = 1 ↔ u ≠ 0 ∧ P.upper_tail_sup 1 u ∧ ∀ f, P.upper_tail_sup 1 f → P.upper_tail_sup 0 (f / u) := by
  constructor
  · intro h
    have hu := unit_valuation_nonzero_frame_valuation_properties P h
    exact ⟨hu, Or.inr h.ge, unit_division_valuation L P hu h.le⟩
  · rintro ⟨hu, h1, h2⟩
    obtain ⟨t, ht⟩ := L.h_val_surjective ℂ K P
    have := unit_divisibility_bound L P hu ht (h2 t)
    rw [le_of_val_iff_le_val P hu] at h1
    omega

theorem unit_power_valuation_shift (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {t : K} (ht : P.to_fin_conversion t = 1) (n : ℤ) (f : K) :
    P.upper_tail_sup n f ↔ P.upper_tail_sup 0 (f / t ^ n) := by
  have height_of_finite_family_nonneg := unit_valuation_nonzero_frame_valuation_properties P ht
  by_cases pair_zero_eq_encode_decode_state : f = 0
  · simp [pair_zero_eq_encode_decode_state, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  · have hp : t ^ n ≠ 0 := zpow_ne_zero _ height_of_finite_family_nonneg
    rw [le_of_val_iff_le_val P pair_zero_eq_encode_decode_state, le_of_val_iff_le_val P (div_ne_zero pair_zero_eq_encode_decode_state hp), valuation_div_subtracts L P pair_zero_eq_encode_decode_state hp, valuation_int_pow_scales L P height_of_finite_family_nonneg, ht]
    omega

theorem valuation_shift_by_unit (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) (n : ℤ) (f : K) :
    P.upper_tail_sup n f ↔ ∃ t, P.to_fin_conversion t = 1 ∧ P.upper_tail_sup 0 (f / t ^ n) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := L.h_val_surjective ℂ K P
    exact ⟨t, ht, (unit_power_valuation_shift L P ht n f).1 h⟩
  · rintro ⟨t, ht, h⟩
    exact (unit_power_valuation_shift L P ht n f).2 h

theorem valuation_zero_characterization_frame_valuation_properties (P : valuation_subring_data_reduced_basis_valuation ℂ K) (f : K) : P.to_fin_conversion f = 0 ↔ f = 0 ∨ (P.upper_tail_sup 0 f ∧ ¬P.upper_tail_sup 1 f) := by
  by_cases pair_zero_eq_encode_decode_state : f = 0
  · simp [pair_zero_eq_encode_decode_state, valuation_alt_zero_maps_to_zero]
  · rw [le_of_val_iff_le_val P pair_zero_eq_encode_decode_state, le_of_val_iff_le_val P pair_zero_eq_encode_decode_state]
    simp only [pair_zero_eq_encode_decode_state, false_or]
    constructor <;> intro h <;> omega

theorem frame_K_zero_iff (L : conjecture_bundle_reduced_basis_valuation) (X : Frame ℂ K) (P : valuation_subring_data_reduced_basis_valuation ℂ K) :
    X.K P = 0 ↔ ∃ u, P.to_fin_conversion u = 1 ∧ P.to_fin_conversion (X.D u) = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := L.h_val_surjective ℂ K P
    have := L.frame_k_formula ℂ K X P u hu
    exact ⟨u, hu, by omega⟩
  · rintro ⟨u, hu, h⟩
    rw [L.frame_k_formula ℂ K X P u hu, h, neg_zero]

end

variable {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure} {Q : ∀ π x, valuation_subring_data_reduced_basis_valuation ℂ (C π x).K} {φ : ∀ π x, (C π x).K}

theorem product_valuation_zero_at_phi (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (kl : extended_defining_structure) (pb : quasi_module_structure) (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hQ : vanishes_at_ratio Γ C Q) (hφ : bounded_and_interpolates Γ C φ) :
    norm_decomposition Γ fun π x => (Q π x).upper_tail_sup 0 (φ π x) := by
  refine norm_decomposition.congr ?_ fun π x => valuation_zero_iff_shift_one L (Q π x) (φ π x)
  exact dl.h_zero_result fun Γ' ρ a ha => pb.zero (hc.pull ρ) (hQ.pull ρ)
    (kl.sub (hc.pull ρ) (hφ.pull ρ) (kl.const (hc.pull ρ) ha))

theorem product_val_eq_phi (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (drop_prefix_x : definable_complex_functions_axioms) (kl : extended_defining_structure) (pb : quasi_module_structure) (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hQ : vanishes_at_ratio Γ C Q) (hφ : bounded_and_interpolates Γ C φ) :
    is_section_transcendence_main_implications Γ fun π x => (Q π x).val (φ π x) := by
  refine drop_prefix_x.graph fun Γ' ρ a ha => ?_
  have hc' := hc.pull ρ
  refine norm_decomposition.congr ?_ fun π x => valuation_inverse_mul_bound L _ _ _
  exact dl.or (pb.zero hc' (hQ.pull ρ) (kl.sub hc' (hφ.pull ρ) (kl.const hc' ha)))
    (dl.and (dl.not (product_valuation_zero_at_phi L dl kl pb hc' (hQ.pull ρ) (hφ.pull ρ))) (drop_prefix_x.eq ha drop_prefix_x.zero))

theorem product_valuation_one_at_phi (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (fd : frame_properties_hold) (kl : extended_defining_structure) (pb : quasi_module_structure) (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hQ : vanishes_at_ratio Γ C Q) (hφ : bounded_and_interpolates Γ C φ) :
    norm_decomposition Γ fun π x => (Q π x).to_fin_conversion (φ π x) = 1 := by
  obtain ⟨g, tg, hg⟩ := kl.base_degree_dominates_2 hc
  refine norm_decomposition.congr ?_ fun π x => unit_valuation_characterization L (Q π x) (φ π x)
  refine dl.and (dl.not (kl.eq hc hφ (kl.zero hc))) (dl.and (pb.zero hc hQ hφ) ?_)
  refine kl.h_congr (fun π => 2 * g π + 1) hc (tame_pair_double_plus_one tg) ?_ fun Γ' ρ f hf =>
    dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (product_valuation_zero_at_phi L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.div (hc.pull ρ) hf (hφ.pull ρ)))
  intro π x h
  by_cases hu : φ π x = 0
  · intro f _
    rw [hu, div_zero]
    exact val_zero_valuation_algebraic_properties_3 _ _
  · obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
    exact unit_division_valuation L _ hu (unit_divisibility_bound L _ hu ht (h t (htd.trans (by have := hg π x; omega))))

theorem product_valuation_n_at_phi (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (fd : frame_properties_hold) (kl : extended_defining_structure) (pb : quasi_module_structure) {n : Γ.P → ℤ} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (pairwise_sup_bound : admissible_growth n) (hQ : vanishes_at_ratio Γ C Q) (hφ : bounded_and_interpolates Γ C φ) :
    norm_decomposition Γ fun π x => (Q π x).upper_tail_sup (n π) (φ π x) := by
  obtain ⟨g, tg, hg⟩ := kl.base_degree_dominates_2 hc
  refine norm_decomposition.congr ?_ fun π x => valuation_shift_by_unit L (Q π x) (n π) (φ π x)
  refine kl.h_zero_result (fun π => 2 * g π + 1) hc (tame_pair_double_plus_one tg) ?_ fun Γ' ρ t ht =>
    dl.and (product_valuation_one_at_phi L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) ht)
      (product_valuation_zero_at_phi L dl kl pb (hc.pull ρ) (hQ.pull ρ)
        (kl.div (hc.pull ρ) (hφ.pull ρ) (kl.zpow (hc.pull ρ) ht (pairwise_sup_bound.comp ρ.chain_from_atTop_convergence))))
  rintro π x t ⟨ht, h⟩
  obtain ⟨t', htd, ht'⟩ := (fd ℂ (C π x).K).param (Q π x)
  exact ⟨t', htd.trans (by have := hg π x; omega), ht', (unit_power_valuation_shift L _ ht' _ _).1 ((unit_power_valuation_shift L _ ht _ _).2 h)⟩

theorem product_valuation_zero_at_phi_alt (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (kl : extended_defining_structure) (pb : quasi_module_structure) (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hQ : vanishes_at_ratio Γ C Q) (hφ : bounded_and_interpolates Γ C φ) :
    norm_decomposition Γ fun π x => (Q π x).to_fin_conversion (φ π x) = 0 := by
  refine norm_decomposition.congr ?_ fun π x => valuation_zero_characterization_frame_valuation_properties (Q π x) (φ π x)
  exact dl.or (kl.eq hc hφ (kl.zero hc))
    (dl.and (product_valuation_zero_at_phi L dl kl pb hc hQ hφ) (dl.not (pb.zero hc hQ hφ)))

theorem frame_K_zero_on_Q (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (fd : frame_properties_hold) (kl : extended_defining_structure) (pb : quasi_module_structure) {X : ∀ π x, Frame ℂ (C π x).K} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hX : bounded_and_interpolates Γ C fun π x => (X π x).x)
    (hQ : vanishes_at_ratio Γ C Q) : norm_decomposition Γ fun π x => (X π x).K (Q π x) = 0 := by
  obtain ⟨g, tg, hg⟩ := kl.base_degree_dominates_2 hc
  refine norm_decomposition.congr ?_ fun π x => frame_K_zero_iff L (X π x) (Q π x)
  refine kl.h_zero_result (fun π => 2 * g π + 1) hc (tame_pair_double_plus_one tg) ?_ fun Γ' ρ u hu =>
    dl.and (product_valuation_one_at_phi L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) hu)
      (product_valuation_zero_at_phi_alt L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.shift_deriv (hc.pull ρ) (hX.pull ρ) hu))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
  have e1 := L.frame_k_formula ℂ _ (X π x) (Q π x) u hu
  have e2 := L.frame_k_formula ℂ _ (X π x) (Q π x) t ht
  exact ⟨t, htd.trans (by have := hg π x; omega), ht, by omega⟩

end bounded_height_framework.algebraic_independence_bounding.frame_valuation_properties
