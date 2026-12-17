import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical

namespace dominated_by_weights

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem drop_vanishing {V : Type} [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) (W : Submodule Ω V)
    (h : ∀ v ∈ W, ν' v = ν v) : drop ν ν' W = 0 := by
  have hb : ∀ j, lift_to_extended_index W j ∈ W := fun j => by
    unfold lift_to_extended_index
    split_ifs
    · exact (Module.finBasis Ω W j).2
    · exact W.zero_mem
  have frame_derivative_formula : atom_2 Ω ν (lift_to_extended_index W) = atom_2 Ω ν' (lift_to_extended_index W) := by
    unfold atom_2
    congr 1
    funext g
    refine Finset.prod_congr rfl fun i _ => (h _ ?_).symm
    exact W.sum_mem fun j _ => W.smul_mem _ (hb j)
  rw [drop, frame_derivative_formula, sub_self]

theorem valuation_bound_extension_valuation_reduction_extension (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {ρ r : ℕ} (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω)
    (h_deformation : Submodule.span Ω (Set.range η) = X.R 2 0) (h_witness_3 : orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X 2 b) η)
    (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) {q : F} (hq : q ∈ X.R 2 0) (integral_valued_implies_bounded_denominator : frame_sup_norm_reduced_basis_valuation X 2 b q ≤ 1) (a : Fin r) :
    b (ξ a q) ≤ 1 := by
  rw [← h_deformation, Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨c, rfl⟩ := hq
  rw [h_witness_3 c] at integral_valued_implies_bounded_denominator
  rw [map_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_one' ((Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ j)).trans integral_valued_implies_bounded_denominator) (hξ a j)

omit [Algebra L Ω] in
theorem valuation_cokernel_trivial {S : galois_frame_structure L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : reduction_problem_data Ω F S) {ρ r : ℕ}
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (h_deformation : Submodule.span Ω (Set.range η) = X.R 2 0)
    (h_witness_3 : orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X 2 b) η) (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) : threshold_power X b M ∅ ξ = 0 := by
  have hmem : ∀ j, η j ∈ special_element_set_scheme_height_bounds_3 X b M ∅ := fun j => by
    refine ⟨h_deformation ▸ Submodule.subset_span ⟨j, rfl⟩, ?_, by simp⟩
    have := h_witness_3 (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [this]
    refine Finset.sup_le fun i _ => ?_
    split_ifs <;> simp
  have hle : ∀ v ∈ X.R 2 0, ∀ a, b (ξ a v) ≤ norm_closure b (special_element_set_scheme_height_bounds_3 X b M ∅) v := by
    intro v frame_derivative_formula a
    have kernel_nonzero : {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ special_element_set_scheme_height_bounds_3 X b M ∅) ∧
        (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}.Nonempty := by
      have hv' := frame_derivative_formula
      rw [← h_deformation, Submodule.mem_span_range_iff_exists_fun] at hv'
      obtain ⟨c, hc⟩ := hv'
      exact ⟨Finset.univ.sup fun i => b (c i), ρ, c, η, hmem,
        fun i => Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i), hc.symm⟩
    refine le_csInf kernel_nonzero ?_
    rintro s ⟨n, c, q, hq, hc, rfl⟩
    rw [map_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul' (hc i) (valuation_bound_extension_valuation_reduction_extension X b η ξ h_deformation h_witness_3 hξ (hq i).1 (hq i).2.1 a)
  unfold threshold_power
  rw [drop_vanishing _ _ _ fun v frame_derivative_formula => ?_]
  · simp
  · simp only [Pi.sup_apply]
    exact sup_eq_left.2 (Finset.sup_le fun a _ => hle v frame_derivative_formula a)


theorem reduction_property_valuation_reduction_extension (k : main_prop_structure) [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω} (ht : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F) (X : Frame Ω F)
    (b : ring_hom_data L t) {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : full_reduction_structure_axioms X b.1 M) (hn : S.count_in_N = ∅) : S.degree_parity_condition := by
  have h_le_two_s_minus_t : ∀ β, S.H_dominates_image β = β := fun β => by
    by_contra h
    have : β ∈ S.count_in_N := by
      unfold galois_frame_structure.count_in_N
      exact (Set.Finite.mem_toFinset _).2 h
    simp [hn] at this
  have hconn := k.conn L Ω F t ht hg X b S M hM
  have total_coeff_degree := k.model.degree L Ω F t ht X b S M hM.pre
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i j : S.ι, i = j := fun i j => by
    have := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [h_le_two_s_minus_t]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := this ▸ Set.mem_univ j
    exact (Set.mem_singleton_iff.1 hj).symm
  refine ⟨fun i => ?_, fun β hβ => by simp [hn] at hβ⟩
  have hsum : ∑ j, S.d j = S.d i := by
    rw [Fintype.sum_eq_single i fun j hj => absurd (house_one_le_one_house_function_and_theta_polynomials j i) hj]
  have : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
  refine ⟨by omega, fun h => by omega⟩


theorem ring_hom_preserves_pow_discriminant_height_main (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext Ω F] (P : valuation_subring_data_reduced_basis_valuation Ω F) {a : F} (ha : P.upper_tail_sup 0 a) (n : ℕ) :
    P.upper_tail_sup 0 (a ^ n) ∧ P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero =>
    refine ⟨by simpa using P.zero_algebraMap hC.trivial_on_base (1 : Ω), ?_⟩
    simpa using P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (1 : Ω)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine ⟨by simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ih.1 ha, ?_⟩
    rw [P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ih.1 ha, ih.2]

theorem valuation_neg_valuation_reduction_extension (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext Ω F] (P : valuation_subring_data_reduced_basis_valuation Ω F) {a : F} (ha : P.upper_tail_sup 0 a) :
    P.val (-a) = -P.val a := by
  apply P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
  have h := P.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.val_residue_exists hC.val_residue_approx ha)
  rw [map_neg]
  convert h using 1
  ring


theorem valuation_unit_approximation_valuation_reduction_extension (k : main_prop_structure) [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω} (ht : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F) (X : Frame Ω F)
    (b : ring_hom_data L t) {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : full_reduction_structure_axioms X b.1 M) (hB : S.degree_parity_condition) (x : valuation_subring_data_reduced_basis_valuation Ω F) :
    ∃ s ∈ X.R 3 0, frame_sup_norm_reduced_basis_valuation X 3 b.1 s ≤ 1 ∧ x.upper_tail_sup 0 (s * M.gen X (M.sp x) ^ 3) ∧
      b.1 (x.val (s * M.gen X (M.sp x) ^ 3)) = 1 := by
  have hC := k.def_X
  obtain ⟨s, hs, hsn, h1⟩ := k.discriminant_like_poly_neighborhood_homogeneous_units L Ω F t ht hg X b S M hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  simp only [Height.height_def, lattice_reduction_core.dual_coefficient_map] at h1
  have coordinate_satisfies_H : x.to_fin_conversion x.frame_K_of_other_place = 1 := x.valuation_uniformizer_val hC.h_val_surjective
  obtain ⟨hD, hK⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula x coordinate_satisfies_H
  have h_le_add : x.to_fin_conversion (M.gen X (M.sp x)) = X.K x := (k.form.triple_from_pair L Ω F t ht hg X b S M hM).2.1 _ x (Or.inl rfl)
  have hsx : x.upper_tail_sup (-(3 * X.K x)) s := by simpa using (hC.valuation_ring_membership Ω F _ s).1 hs x
  have rational_in_zmultiples_implies_zero : x.upper_tail_sup 0 (s / X.D x.frame_K_of_other_place ^ (3 : ℤ)) := by
    by_cases hs0 : s = 0
    · left; simp [hs0]
    right
    rw [x.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio hs0 (zpow_ne_zero _ hD), x.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hD]
    have := hsx.resolve_left hs0
    omega
  have height_bound_with_discriminant_height_and_lattice_definitions : x.upper_tail_sup 0 (M.gen X (M.sp x) * X.D x.frame_K_of_other_place) := by
    by_cases hg0 : M.gen X (M.sp x) = 0
    · left; simp [hg0]
    right
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x _ _ hg0 hD, h_le_add]
    omega
  have add_order_eq_n : x.to_fin_conversion (s / X.D x.frame_K_of_other_place ^ (3 : ℤ)) = 0 := by
    by_cases hf' : s / X.D x.frame_K_of_other_place ^ (3 : ℤ) = 0
    · rw [hf', valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero]
    have hle : 0 ≤ x.to_fin_conversion (s / X.D x.frame_K_of_other_place ^ (3 : ℤ)) := rational_in_zmultiples_implies_zero.resolve_left hf'
    by_contra kernel_nonzero
    have hpos : 0 < x.to_fin_conversion (s / X.D x.frame_K_of_other_place ^ (3 : ℤ)) := lt_of_le_of_ne hle (Ne.symm kernel_nonzero)
    simp only [valuation_subring_data_reduced_basis_valuation.basis_enum, hpos, ↓reduceIte, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  simp only [valuation_subring_data_reduced_basis_valuation.basis_enum, add_order_eq_n] at h1
  simp only [sub_zero, Int.toNat_zero, valuation_subring_data_reduced_basis_valuation.reduced_power, add_order_eq_n, neg_zero, zpow_zero, mul_one] at h1
  have heq : s * M.gen X (M.sp x) ^ 3 =
      s / X.D x.frame_K_of_other_place ^ (3 : ℤ) * (M.gen X (M.sp x) * X.D x.frame_K_of_other_place) ^ 3 := by
    field_simp
  have hp := ring_hom_preserves_pow_discriminant_height_main hC x height_bound_with_discriminant_height_and_lattice_definitions 3
  rw [heq]
  refine ⟨by simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio rational_in_zmultiples_implies_zero hp.1, ?_⟩
  rw [x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx rational_in_zmultiples_implies_zero hp.1, hp.2, map_mul, map_pow]
  exact h1


theorem reduction_nonvanishing (k : main_prop_structure) [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω} (ht : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F) (X : Frame Ω F)
    (b : ring_hom_data L t) {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : full_reduction_structure_axioms X b.1 M) (hB : S.degree_parity_condition) (β : S.dependent_pair_type) :
    ∃ s ∈ X.R 3 0, frame_sup_norm_reduced_basis_valuation X 3 b.1 s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0 := by
  have hC := k.def_X
  obtain ⟨-, zmod_two_2, ext_2, coord_projection_conv, -⟩ := k.form.triple_from_pair L Ω F t ht hg X b S M hM
  obtain ⟨x, hx⟩ := hM.is_match_at β
  obtain ⟨s, hs, hsn, hx0, h1⟩ := valuation_unit_approximation_valuation_reduction_extension k ht hg X b hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  have bounded_dep_constant : s * M.gen X β ^ 3 = s * M.gen X (M.sp x) ^ 3 ∨
      s * M.gen X β ^ 3 = -(s * M.gen X (M.sp x) ^ 3) := by
    rcases hx with hx | hx
    · left; rw [hx]
    · by_cases ho : S.H_dominates_image β = β
      · left; rw [hx, ho]
      · right
        have hn : β ∈ S.count_in_N := by
          unfold galois_frame_structure.count_in_N
          exact (Set.Finite.mem_toFinset _).2 ho
        rw [hx, (k.model.cond_reduced_basis_2 L Ω F t ht X b S M hM.pre β hn).1]
        ring
  have hsx : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, P.upper_tail_sup (-(3 * X.K P)) s := fun P => by
    simpa using (hC.valuation_ring_membership Ω F _ s).1 hs P
  have frame_derivative_formula : ∀ i, M.minimal_bound_implies_main X (-1) i (M.gen X β) = 1 → M.v i (s * M.gen X β ^ 3) ≤ 1 := fun i hi => by
    have hD := ((k.model.vertex L Ω F t ht X b S M hM.pre) i).2.2
    have he : s * M.gen X β ^ 3 =
        s / X.D (M.z i) ^ (3 : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ 3 := by
      rw [zpow_neg_one]
      field_simp
    unfold reduction_problem_data.minimal_bound_implies_main at hi
    rw [he, map_mul, map_pow, hi, one_pow, mul_one]
    calc M.v i (s / X.D (M.z i) ^ (3 : ℤ)) = M.minimal_bound_implies_main X 3 i s := rfl
      _ ≤ frame_sup_norm_reduced_basis_valuation X 3 b.1 s := by
        rw [coord_projection_conv 3 (by norm_num) s hs]
        exact Finset.le_sup (f := fun i => M.minimal_bound_implies_main X 3 i s) (Finset.mem_univ i)
      _ ≤ 1 := hsn
  have hO : s * M.gen X β ^ 3 ∈ M.computable_with_exp_bound β := by
    refine ⟨fun x' hx' => ?_, frame_derivative_formula _ (ext_2 β).1, frame_derivative_formula _ (ext_2 β).2.1⟩
    by_cases hg0 : M.gen X β = 0
    · left; simp [hg0]
    have h3 : x'.upper_tail_sup (3 * X.K x') (M.gen X β ^ 3) :=
      Or.inr (by rw [x'.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hg0, zmod_two_2 β x' hx']; push_cast; rfl)
    simpa using x'.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (hsx x') h3
  have house_one_le_one_house_function_and_theta_polynomials : b.1 (x.val (s * M.gen X β ^ 3)) = 1 := by
    rcases bounded_dep_constant with e | e
    · rw [e]; exact h1
    · rw [e, valuation_neg_valuation_reduction_extension hC x hx0, Valuation.map_neg]; exact h1
  intro h0
  have hlt := (hM.value β _ hO).2 x hx
  rw [h0, map_zero, sub_zero, house_one_le_one_house_function_and_theta_polynomials] at hlt
  exact lt_irrefl _ hlt


end dominated_by_weights

open dominated_by_weights in
theorem main_result_57 : prop_implication_extended_scheme_cofinal_bounds_6 := by
  intro k _ L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  have extended_model := k.local_existence_main ht
  have h_mul_le_mul_15 : ∀ (b : ring_hom_data L t) {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}, full_reduction_structure_axioms E.X b.1 M → S.degree_parity_condition →
      good_model_structure_scheme_height_bounds E.X b.1 M ∅ :=
    fun b S M hM hB => ⟨hM, Finset.empty_subset _, reduction_nonvanishing k ht hg E.X b hM hB, by simp⟩
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨S, M, hM, hB, -⟩ := k.upper_range_set_is_closed L Ω F t ht hg C b
    rw [hCX] at hM
    exact ⟨S, M, h_mul_le_mul_15 b hM hB⟩
  · have h1 := (k.nodal L Ω F t ht hg C).2.1
    have h2 := k.galois_unipotent L Ω F t ht hg C 2 (by norm_num) ρ η hE.ind fun i => by
      rw [hCX, ← hE.span]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h3 := valuation_bound_on_transcendental extended_model (Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
    refine nonempty_prop_monotone (extended_model.both _ _ h1 (extended_model.both _ _ h2 h3)) fun b ⟨hG, h_witness_3, hI⟩ => ?_
    obtain ⟨S, M, hM, hn, -⟩ := hG
    rw [hCX] at hM
    refine ⟨S, M, h_mul_le_mul_15 b hM (reduction_property_valuation_reduction_extension k ht hg E.X b hM hn), hn, ?_⟩
    have orthogonal_basis_2 : orthogonal_basis b.1 (frame_sup_norm_reduced_basis_valuation E.X 2 b.1) η := by
      simpa [derivation_interpolation_data.ν, hCX] using h_witness_3
    rw [valuation_cokernel_trivial E.X b.1 M η ξ hE.span orthogonal_basis_2 fun a j => ?_]
    rw [← hE.triple_from_pair]
    exact (hI _ (Finset.mem_image.2 ⟨(a, j), Finset.mem_univ _, rfl⟩)).1

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
