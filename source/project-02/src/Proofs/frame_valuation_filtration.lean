import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.ramification_data_hahn_series_order_ramification

open Module bounded_height_framework.reduced_basis_valuation
open scoped Classical Matrix


variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem finite_exceptions_vanishing (hC : conjecture_bundle_reduced_basis_valuation) (f : F) : {P : valuation_subring_data_reduced_basis_valuation Ω F | ¬P.upper_tail_sup 0 f}.Finite := by
  by_cases hf : f = 0
  · simp [hf, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  · exact (hC.valuation_finite_support_3 Ω F f hf).subset fun P hP h0 => hP (Or.inr h0.ge)

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem frame_element_not_in_algebraic_image (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem higher_order_vanishing (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation Ω F) {z : F} (hz : P.to_fin_conversion z = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.basis_enum z i 1 = 0 := by
  have h := (hC.partial_sum_coeff_recovery Ω F P z 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) hz
    (P.zero_base_valuation_arithmetic_laurent_series 0) (by omega) ?_).2 i (by simp; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite, ite_mul]
    omega

theorem frame_subtract_valuation_one (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (P : valuation_subring_data_reduced_basis_valuation Ω F) (hx : P.upper_tail_sup 0 X.x) (hK : X.K P = 0) :
    P.to_fin_conversion (X.x - algebraMap Ω F (P.val X.x)) = 1 := by
  set z' := X.x - algebraMap Ω F (P.val X.x) with hz'
  have norm_nonneg_z : z' ≠ 0 := sub_ne_zero.2 (frame_element_not_in_algebraic_image X _)
  have h1 : 1 ≤ P.to_fin_conversion z' := (P.val_reduction_step hC hx).resolve_left norm_nonneg_z
  by_contra kernel_nonzero
  have hz : P.to_fin_conversion P.frame_K_of_other_place = 1 := P.valuation_uniformizer_val hC.h_val_surjective
  obtain ⟨h_frame_derivative, h_valuation_power⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz
  have hDz : P.to_fin_conversion (X.D P.frame_K_of_other_place) = 0 := by omega
  obtain ⟨-, exp_nilpotent_intertiner⟩ := hC.h_derivation_coeff_formula Ω F P P.frame_K_of_other_place (X.D.restrictScalars ℤ) 0 hz (fun c => by simp)
  have e := exp_nilpotent_intertiner z' (P.to_fin_conversion z' - 1)
  have hD1 : (X.D.restrictScalars ℤ) z' = 1 := by simp [z', X.hD]
  rw [hD1, higher_order_vanishing hC P hz (by omega)] at e
  simp only [Derivation.coe_restrictScalars, hDz, Derivation.zero_apply, zero_add] at e
  have hI : Finset.Icc (0 : ℤ) (P.to_fin_conversion z' - 1 + 1 - P.to_fin_conversion z') = {0} := by
    rw [show P.to_fin_conversion z' - 1 + 1 - P.to_fin_conversion z' = 0 by ring]
    rfl
  rw [hI, Finset.sum_singleton] at e
  have c1 := (hC.coeff_nonvanishing Ω F P P.frame_K_of_other_place (X.D P.frame_K_of_other_place) hz h_frame_derivative).2
  have c2 := (hC.coeff_nonvanishing Ω F P P.frame_K_of_other_place z' hz norm_nonneg_z).2
  rw [hDz] at c1
  have matrix_divisibility_implies_subspace_preservation : ((P.to_fin_conversion z' - 1 - 0 + 1 : ℤ) : Ω) ≠ 0 := by
    have := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := Ω) (F := F)
    rw [show P.to_fin_conversion z' - 1 - 0 + 1 = P.to_fin_conversion z' by ring]
    exact_mod_cast (show P.to_fin_conversion z' ≠ 0 by omega)
  rw [show P.to_fin_conversion z' - 1 - 0 + 1 = P.to_fin_conversion z' by ring] at e matrix_divisibility_implies_subspace_preservation
  exact mul_ne_zero (mul_ne_zero c1 matrix_divisibility_implies_subspace_preservation) c2 e.symm

theorem derivation_pair_finite_exceptions (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : good_element_condition_growth_sequence_moments d a) : ∃ B : Finset (valuation_subring_data_reduced_basis_valuation Ω F), ∀ P, P ∉ B → P.upper_tail_sup 0 (a P.frame_K_of_other_place) := by
  refine ⟨(finite_exceptions_vanishing hC X.x).toFinset ∪ (finite_exceptions_vanishing hC (a X.x)).toFinset ∪ X.K.support, fun P hP => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.mem_support_iff, not_or,
    not_not] at hP
  obtain ⟨⟨hx, hax⟩, hK⟩ := hP
  have hz := frame_subtract_valuation_one hC X P hx hK
  obtain ⟨h_weyl_norm, -⟩ := hC.h_derivation_coeff_formula Ω F P _ a d hz ha
  have hmem : a (X.x - algebraMap Ω F (P.val X.x)) ∈ P.R := by
    rw [map_sub, ha, hC.valuation_ring_char]
    exact P.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hax (P.zero_algebraMap hC.trivial_on_base _)
  have embed_extended_into_augmented : P.frame_K_of_other_place ∈ P.R :=
    (hC.valuation_ring_char Ω F P _).2 (Or.inr (by rw [P.valuation_uniformizer_val hC.h_val_surjective]; omega))
  exact (hC.valuation_ring_char Ω F P _).1 (h_weyl_norm.2 hmem _ embed_extended_into_augmented)


def frame_linear_map (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (P : valuation_subring_data_reduced_basis_valuation Ω F) : F →ₗ[Ω] Ω where
  toFun := X.residue_map_abbrev P
  map_add' f g := (hC.h_frame_map_linearity Ω F X P f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, (hC.h_frame_map_linearity Ω F X P f 0 c).2, smul_eq_mul, RingHom.id_apply]

theorem frame_linear_map_apply (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (P : valuation_subring_data_reduced_basis_valuation Ω F) (f : F) : frame_linear_map hC X P f = X.residue_map_abbrev P f :=
  rfl

def prod_mk_2 (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (S : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) : F →ₗ[Ω] Dual Ω (X.R 2 0) :=
  LinearMap.mk₂ Ω (fun h (q : X.R 2 0) => ∑ P ∈ S, frame_linear_map hC X P (h * q))
    (fun h h' q => by simp [add_mul, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])
    (fun h q q' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])

theorem frame_sum_linear_map_apply (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (S : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) (h : F) (q : X.R 2 0) :
    prod_mk_2 hC X S h q = ∑ P ∈ S, X.residue_map_abbrev P (h * q) :=
  rfl

theorem divide_by_denominator_preserves_valuation (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (P : valuation_subring_data_reduced_basis_valuation Ω F) {u : F} (hu : P.upper_tail_sup 0 u) :
    P.upper_tail_sup (X.K P) (u / X.D P.frame_K_of_other_place) := by
  obtain ⟨hD0, hK⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P (P.valuation_uniformizer_val hC.h_val_surjective)
  have hi : P.upper_tail_sup (X.K P) (X.D P.frame_K_of_other_place)⁻¹ := Or.inr (by rw [P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hD0]; omega)
  simpa [div_eq_mul_inv] using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hu hi

theorem exists_nonvanishing_combination (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (S : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) {P : valuation_subring_data_reduced_basis_valuation Ω F} (hP : P ∈ S)
    {q : F} (hq : q ≠ 0) : ∃ h, ∑ Q ∈ S, X.residue_map_abbrev Q (h * q) ≠ 0 := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  set z := P.frame_K_of_other_place
  have hz : P.to_fin_conversion z = 1 := P.valuation_uniformizer_val hC.h_val_surjective
  have norm_nonneg_z : z ≠ 0 := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  obtain ⟨hD0, hK⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz
  set m : ℤ := -X.K P - 1 - P.to_fin_conversion q
  obtain ⟨h, hh⟩ := hC.weak_approximation Ω F S (fun Q => if Q = P then z ^ m else 0)
    (fun Q => if Q = P then m + 1 else -X.K Q - Q.to_fin_conversion q)
  refine ⟨h, ?_⟩
  have z_pow_ne_zero : z ^ m ≠ 0 := zpow_ne_zero _ norm_nonneg_z
  have obtain_decomp : P.to_fin_conversion (z ^ m) = m := by rw [P.valuation_int_pow_scales hM norm_nonneg_z, hz, mul_one]
  have h_bound_2 : P.to_fin_conversion h = m := by
    have e := hh P hP
    simp only [ite_true] at e
    have hsum : z ^ m + (h - z ^ m) = h := by ring
    rcases e with e | e
    · rw [sub_eq_zero] at e
      rw [e, obtain_decomp]
    · rw [← hsum, P.valuation_of_sum_dominated hC z_pow_ne_zero (by omega), obtain_decomp]
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    intro e
    rw [e, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at h_bound_2
    rcases hh P hP with e' | e'
    · simp only [ite_true, e, zero_sub, neg_eq_zero] at e'
      exact z_pow_ne_zero e'
    · simp only [ite_true, e, zero_sub, P.valuation_neg_symmetry hM, obtain_decomp] at e'
      omega
  rw [Finset.sum_eq_single P]
  · have hg : P.upper_tail_sup (-X.K P - 1) (h * q) := Or.inr (by rw [hM Ω F P h q height_bound_with_discriminant_height_and_lattice_definitions hq, h_bound_2]; omega)
    rw [hC.frame_eval_formula Ω F X P z (h * q) hz hg]
    have kernel_nonzero : h * q * z / X.D z ≠ 0 := by
      simp [height_bound_with_discriminant_height_and_lattice_definitions, hq, norm_nonneg_z, hD0]
    have add_order_eq_n : P.to_fin_conversion (h * q * z / X.D z) = 0 := by
      rw [P.valuation_div_subtracts hM (by simp [height_bound_with_discriminant_height_and_lattice_definitions, hq, norm_nonneg_z]) hD0, hM Ω F P _ _ (mul_ne_zero height_bound_with_discriminant_height_and_lattice_definitions hq) norm_nonneg_z,
        hM Ω F P h q height_bound_with_discriminant_height_and_lattice_definitions hq, h_bound_2, hz]
      omega
    exact (P.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC kernel_nonzero (Or.inr add_order_eq_n.ge)).2 add_order_eq_n
  · intro Q hQ hQP
    apply hC.frame_vanishing_2 Ω F X Q
    have e := hh Q hQ
    simp only [hQP, ite_false, sub_zero] at e
    have := Q.field_valuation_mul hM e (Or.inr le_rfl : Q.upper_tail_sup (Q.to_fin_conversion q) q)
    exact Q.val_mono_valuation_algebraic_properties_3 (le_of_eq (by ring)) this
  · intro h'
    exact absurd hP h'

theorem frame_sum_map_surjective (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) [FiniteDimensional Ω (X.R 2 0)] (S : Finset (valuation_subring_data_reduced_basis_valuation Ω F))
    {P : valuation_subring_data_reduced_basis_valuation Ω F} (hP : P ∈ S) : LinearMap.range (prod_mk_2 hC X S) = ⊤ := by
  have hW : (LinearMap.range (prod_mk_2 hC X S)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    rw [Submodule.mem_bot]
    by_contra h0
    obtain ⟨h, hh⟩ := exists_nonvanishing_combination hC X S hP (q := (q : F)) (by simpa using h0)
    exact hh (hq _ ⟨h, rfl⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (prod_mk_2 hC X S)), hW,
    Submodule.dualAnnihilator_bot]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.ramification_data_hahn_series_order_ramification

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module bounded_height_framework.reduced_basis_valuation ramification_data_hahn_series_order_ramification
open scoped Classical Matrix

theorem main_result_76 : main_implication_chain_extended_scheme_cofinal_bounds := by
  intro k valuation_extension_property_via_adjoin L Ω F _ _ _ _ _ _ t hB hg C r ξ d a moller_column_decomposition tower_degree_lower_bound hlift homomorphism_lift_via_surjection
  have hC : conjecture_bundle_reduced_basis_valuation := k.def_X
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  set X := C.X with hX
  have : FiniteDimensional Ω (X.R 2 0) := hC.h_finite_dim_7 Ω F _
  set bas := Module.finBasis Ω (X.R 2 0)
  set η : Fin (finrank Ω (X.R 2 0)) → F := fun j => (bas j : F) with hη
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F X
  set κ : Fin (finrank Ω (X.R 2 0)) → Ω := fun j => frame_deriv_sum X a (η j) with hκ
  have kappa_theta_bound : ∀ j, κ j = θ d (bas j) := fun j => hθ d a hlift (bas j)
  set S := (finite_exceptions_vanishing (Ω := Ω) hC X.x).toFinset with h_s_def_3
  have hS : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, P ∈ S ↔ X.x ∉ P.R := fun P => by
    rw [h_s_def_3, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hC.valuation_ring_char]
  obtain ⟨P₀, hP₀⟩ : ∃ P, P ∈ S := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := hC.valuation_ring_implies_base_2 Ω F X.x fun P => by
      have := h P
      rwa [hS, not_not, hC.valuation_ring_char] at this
    exact frame_element_not_in_algebraic_image X c hc
  have hypothesis_name : ∀ i, ∃ h, prod_mk_2 hC X S h = bas.coord i := fun i => by
    have : bas.coord i ∈ LinearMap.range (prod_mk_2 hC X S) := by
      rw [frame_sum_map_surjective hC X S hP₀]
      exact Submodule.mem_top
    exact this
  choose h hh using hypothesis_name
  obtain ⟨B, hb_cast_k⟩ := derivation_pair_finite_exceptions hC X hlift
  set T := S ∪ B with hT
  set h_inductive_result_2 : ValuationSubring F → Fin (finrank Ω (X.R 2 0)) → F := fun V j => if X.x ∈ V then 0 else h j
    with h_case_3
  set g : valuation_subring_data_reduced_basis_valuation Ω F → F := fun P => a P.frame_K_of_other_place / X.D P.frame_K_of_other_place - ∑ j, κ j • h_inductive_result_2 P.R j with hg'
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ P j, P ∉ S → h_inductive_result_2 P.R j = 0 := fun P j hP => by
    rw [hS, not_not] at hP
    simp [h_inductive_result_2, hP]
  have hon : ∀ P j, P ∈ S → h_inductive_result_2 P.R j = h j := fun P j hP => by
    rw [hS] at hP
    simp [h_inductive_result_2, hP]
  have h_matrix_identity_2 : ∀ q ∈ X.R 1 (-(-X.K)), ∑ P ∈ T, X.residue_map_abbrev P (g P * q) = 0 := by
    intro q hq
    have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
      simp only [Frame.R]
      congr 1
      abel
    rw [hR] at hq
    set q' : X.R 2 0 := ⟨q, hq⟩
    have upper_tail_sup_8 : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, P.upper_tail_sup (-(2 * X.K P)) q := fun P => by
      have := (hC.valuation_ring_membership Ω F _ q).1 hq P
      simpa using this
    have hsplit : ∀ P, X.residue_map_abbrev P (g P * q) = X.residue_map_abbrev P (q * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place) -
        ∑ j, κ j * X.residue_map_abbrev P (h_inductive_result_2 P.R j * q) := fun P => by
      rw [← frame_linear_map_apply hC, ← frame_linear_map_apply hC]
      have : g P * q = q * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place - ∑ j, κ j • (h_inductive_result_2 P.R j * q) := by
        simp only [g, sub_mul, Finset.sum_mul, smul_mul_assoc]
        ring
      rw [this, map_sub, map_sum]
      simp [frame_linear_map_apply]
    simp only [hsplit, Finset.sum_sub_distrib]
    have hA : ∑ P ∈ T, X.residue_map_abbrev P (q * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place) = frame_deriv_sum X a q := by
      rw [frame_deriv_sum, finsum_eq_sum_of_support_subset _ (s := T)]
      intro P hP
      by_contra wronskian_vanishing_membership
      apply hP
      apply hC.frame_vanishing_2 Ω F X P
      have h1 := P.field_valuation_mul hM (upper_tail_sup_8 P) (divide_by_denominator_preserves_valuation hC X P (hb_cast_k P fun hb => wronskian_vanishing_membership (Finset.mem_union_right _ hb)))
      rw [mul_div_assoc]
      exact P.val_mono_valuation_algebraic_properties_3 (le_of_eq (by ring)) h1
    have hB' : ∑ P ∈ T, ∑ j, κ j * X.residue_map_abbrev P (h_inductive_result_2 P.R j * q) = ∑ j, κ j * bas.repr q' j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := B)) fun P _ hP => by
        rw [house_zero_eq_zero_house_function_and_theta_polynomials P j hP, zero_mul, ← frame_linear_map_apply hC, map_zero]]
      rw [Finset.sum_congr rfl fun P hP => by rw [hon P j hP]]
      rw [← Module.Basis.coord_apply, ← hh j, frame_sum_linear_map_apply]
    rw [hA, hB', show (q : F) = (q' : F) from rfl, hθ d a hlift q']
    have e1 : θ d q' = ∑ j, bas.repr q' j * κ j := by
      conv_lhs => rw [← bas.sum_repr q']
      simp only [map_sum, map_smul, smul_eq_mul, ← kappa_theta_bound]
    rw [e1, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨f, h_exists_24, h_f_exists_6⟩ := (hC.dual_height_monotonicity_statement Ω F X (-X.K) T g).2 h_matrix_identity_2
  set a' : Derivation ℤ F F := a - f • X.D.restrictScalars ℤ with ha'
  have hlift' : good_element_condition_growth_sequence_moments d a' := fun c => by simp [a', hlift c]
  have hκ' : ∀ q : X.R 2 0, frame_deriv_sum X a' q = frame_deriv_sum X a q := fun q => by rw [hθ d a' hlift', hθ d a hlift]
  obtain ⟨k₀, hk₀⟩ := valuation_extension_property_via_adjoin.module_approximation L Ω t hB F (C.ν 3) (C.X.R 3 0) (k.flatten_triple_indexed_function L Ω F t hB hg C 3 (by norm_num)).1
  obtain ⟨A, hA⟩ := hk₀ k₀ le_rfl
  refine ⟨finrank Ω (X.R 2 0), ⟨X, a', h, κ, fun i j => ξ i (η j), A, k₀⟩, η, rfl,
    ⟨?_, ?_, ?_, ⟨d, moller_column_decomposition, tower_degree_lower_bound, hlift'⟩, fun j => (hκ' (bas j)).symm, ?_, fun _ _ => rfl, hA⟩, ?_⟩
  ·
    have : Set.range η = (X.R 2 0).subtype '' Set.range bas := Set.range_comp _ _
    rw [this, Submodule.span_image, bas.span_eq, Submodule.map_top, Submodule.range_subtype]
  · exact bas.linearIndependent.map' (X.R 2 0).subtype (Submodule.ker_subtype _)
  ·
    intro i j
    show ∑ᶠ y : valuation_subring_data_reduced_basis_valuation Ω F, X.residue_map_abbrev y (h_inductive_result_2 y.R i * η j) = _
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · rw [Finset.sum_congr rfl fun P hP => by rw [hon P i hP], ← frame_sum_linear_map_apply hC X S (h i) (bas j), hh i,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    · intro P hP
      by_contra h_weighted_homog_sum
      apply hP
      simp [house_zero_eq_zero_house_function_and_theta_polynomials P i h_weighted_homog_sum, ← frame_linear_map_apply hC]
  ·
    intro y
    obtain ⟨hD0, -⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula y (y.valuation_uniformizer_val hC.h_val_surjective)
    have he : a' y.frame_K_of_other_place / X.D y.frame_K_of_other_place - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j) = g y - f := by
      simp only [a', g, h_inductive_result_2, Derivation.coe_sub, Pi.sub_apply, Derivation.coe_smul, Pi.smul_apply,
        Derivation.coe_restrictScalars, smul_eq_mul]
      field_simp
      ring
    show y.upper_tail_sup (X.K y) (a' y.frame_K_of_other_place / X.D y.frame_K_of_other_place - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j))
    rw [he]
    by_cases hy : y ∈ T
    · have := y.val_neg_valuation_algebraic_properties_3 hM (h_exists_24 y hy)
      simpa using this
    · have hyS : y ∉ S := fun h' => hy (Finset.mem_union_left _ h')
      have h_choose_7 : y ∉ B := fun h' => hy (Finset.mem_union_right _ h')
      have hgy : g y = a y.frame_K_of_other_place / X.D y.frame_K_of_other_place := by simp [g, house_zero_eq_zero_house_function_and_theta_polynomials y _ hyS]
      have hf := h_f_exists_6 y hy
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hf
      rw [hgy]
      exact y.val_sub_valuation_algebraic_properties_3 hM hC.multiplicative_to_additive_valuation (divide_by_denominator_preserves_valuation hC X y (hb_cast_k y h_choose_7)) hf
  ·
    intro v frame_derivative_formula
    set q' : X.R 2 0 := ∑ j, v j • bas j
    have hξ : ∀ i, ξ i (q' : F) = 0 := fun i => by
      have e := congrFun frame_derivative_formula i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e
      rw [← e]
      simp only [q', Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, η]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e := homomorphism_lift_via_surjection (q' : F) q'.2 hξ
    rw [hθ d a hlift q'] at e
    simp only [q', map_sum, map_smul, smul_eq_mul, ← kappa_theta_bound] at e
    show ∑ j, κ j * v j = 0
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
