import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace Span

theorem membership_iff_integrality {F : Type} [Field F] (V : ValuationSubring F) {x : F} (hx : x ∈ V) :
    (x ≠ 0 ∧ x⁻¹ ∈ V) ↔ V.valuation x = 1 := by
  constructor
  · rintro ⟨h0, hi⟩
    have h1 := (V.valuation_le_one_iff x).2 hx
    have h2 := (V.valuation_le_one_iff x⁻¹).2 hi
    rw [map_inv₀] at h2
    have h3 : V.valuation x ≠ 0 := by simpa using h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)
  · intro h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨h0, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]

theorem unit_exists_in_ring {F ι : Type} [Field F] (V : ValuationSubring F) (s : Finset ι) (c w : ι → F)
    (hc : ∀ i ∈ s, c i ∈ V) (hw : ∀ i ∈ s, w i ∈ V) (h : V.valuation (∑ i ∈ s, c i * w i) = 1) :
    ∃ i ∈ s, V.valuation (w i) = 1 := by
  by_contra kernel_nonzero
  simp only [not_exists, not_and] at kernel_nonzero
  have hlt : V.valuation (∑ i ∈ s, c i * w i) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul]
    have h1 := (V.valuation_le_one_iff _).2 (hc i hi)
    have h2 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (hw i hi)) (kernel_nonzero i hi)
    calc V.valuation (c i) * V.valuation (w i) ≤ 1 * V.valuation (w i) := mul_le_mul' h1 le_rfl
      _ < 1 := by rwa [one_mul]
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem valuation_alt_zero_maps_to_zero {k K : Type} [Field k] [Field K] [Algebra k K] (P : valuation_subring_data_reduced_basis_valuation k K) : P.to_fin_conversion 0 = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hn : P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series 0 = 0 := by
    unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨m, hm⟩
    have hmem : m + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hm hmem
    omega
  simp [valuation_subring_data_reduced_basis_valuation.to_fin_conversion, h0, hn]

theorem frame_derivative_property {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (hC : conjecture_bundle_reduced_basis_valuation)
    (Φ : Frame k K) (P : valuation_subring_data_reduced_basis_valuation k K) {z : K} (hz : P.to_fin_conversion z = 1) :
    Φ.D z ≠ 0 ∧ P.to_fin_conversion (Φ.D z) = -Φ.K P := by
  refine ⟨fun h0 => ?_, by have := hC.frame_k_formula k K Φ P z hz; omega⟩
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    rintro c rfl
    by_cases hc : c = 0
    · subst hc
      rw [map_zero, valuation_alt_zero_maps_to_zero] at hz
      exact absurd hz (by norm_num)
    · rw [hC.trivial_on_base k K P c hc] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D', hD'⟩ := hC.exists_derivation_unit k K z hnc
  have hD := hC.derivation_scaling_value k K D' Φ.D z hD'
  have h1 := Φ.hD
  rw [hD, h0, zero_smul] at h1
  simp at h1

end Span

theorem lift_preservation_opaque_consequence : main_implication_10 := by
  intro hK hLK h_intro_var_13 L Ω F _ _ _ _ _ _ t hB X b S M hM G hG hd
  have hC : conjecture_bundle_reduced_basis_valuation := hK.def_X
  obtain ⟨-, -, -, cone_witt_cond, -, h_det_bound_2⟩ := hLK.one L Ω F t hB X b S M hM G hG
  have : FiniteDimensional Ω (bounded_element_submodule Ω (gauss_valuation_on_polynomials M G)) := hC.h_finite_dim_7 Ω F (gauss_valuation_on_polynomials M G)
  obtain ⟨r, e, h_deformation, h_witness_3⟩ := h_det_bound_2 (bounded_element_submodule Ω (gauss_valuation_on_polynomials M G)) inferInstance
  have he : ∀ k, e k ∈ phi_set_membership M G := fun k => by
    rw [cone_witt_cond]
    refine ⟨by rw [← h_deformation]; exact Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    have h1 := h_witness_3 fun j => if j = k then (1 : Ω) else 0
    have h2 : ∑ j, (if j = k then (1 : Ω) else 0) • e j = e k := by simp
    rw [h2] at h1
    rw [h1]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = k <;> simp [hj]
  have h_deg : ∀ φ ∈ phi_set_membership M G, ∃ c : Fin r → Ω, (∀ j, b.1 (c j) ≤ 1) ∧ ∑ j, c j • e j = φ := by
    intro φ hφ
    rw [cone_witt_cond] at hφ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [h_deformation]; exact hφ.1)
    refine ⟨c, fun j => ?_, hc⟩
    have h1 := h_witness_3 c
    rw [hc] at h1
    rw [h1] at hφ
    exact Finset.sup_le_iff.1 hφ.2 j (Finset.mem_univ _)
  obtain ⟨-, hR⟩ := hLK.rings L Ω F t hB X b S M hM
  have h_frac_simplify := hLK.composition_is_well_behaved L Ω F t hB X b S M hM G hG
  refine ⟨Finset.univ.image e, ?_, fun β => ?_⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    exact he k
  obtain ⟨hRb, h_reindex_inl, -, h_o_exists⟩ := hR β
  have hO : ∀ f ∈ phi_set_membership M G, f / G β ∈ M.computable_with_exp_bound β := fun f hf => hf β
  have unit_submodule_from_B : ∀ a ∈ M.computable_with_exp_bound β, M.ev β a ≠ 0 → (valuation_subring_from_beta M β).valuation a = 1 := fun a ha h => by
    obtain ⟨h0, hi⟩ := ((h_o_exists a ha).2.2.2).1 h
    exact (Span.membership_iff_integrality _ (h_o_exists a ha).1).1 ⟨h0, (h_o_exists a⁻¹ hi).1⟩
  have unit_in_subring_2 : ∀ a ∈ M.computable_with_exp_bound β, (valuation_subring_from_beta M β).valuation a = 1 → a ≠ 0 ∧ a⁻¹ ∈ M.computable_with_exp_bound β := fun a ha h => by
    obtain ⟨h0, hi⟩ := (Span.membership_iff_integrality _ (h_o_exists a ha).1).2 h
    exact ⟨h0, (h_o_exists a ha).2.2.1 hi⟩
  obtain ⟨φ, hφ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := (h_frac_simplify β).1 fun i => by have := hd i; omega
  obtain ⟨c, hc, h_dim_bound_5⟩ := h_deg φ hφ
  have hsum : φ / G β = ∑ j, algebraMap Ω F (c j) * (e j / G β) := by
    rw [← h_dim_bound_5, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
  have h_lift_vanishing := unit_submodule_from_B _ (hO φ hφ) (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact one_ne_zero)
  rw [hsum] at h_lift_vanishing
  obtain ⟨k, -, hk⟩ := Span.unit_exists_in_ring (valuation_subring_from_beta M β) Finset.univ _ _ (fun j _ => h_reindex_inl _ (hc j))
    (fun j _ => (h_o_exists _ (hO _ (he j))).1) h_lift_vanishing
  obtain ⟨transition_matrix_existence, h_bounded_dep_16⟩ := unit_in_subring_2 _ (hO _ (he k)) hk
  have h_div_le : e k ≠ 0 := (div_ne_zero_iff.1 transition_matrix_existence).1
  rw [inv_div] at h_bounded_dep_16
  refine ⟨e k, Finset.mem_image_of_mem _ (Finset.mem_univ _), h_div_le, h_bounded_dep_16, fun hβ => ?_⟩
  obtain ⟨⟨A, hA⟩, -⟩ := hK.model.split L Ω F t hB X b S M hM β
  have h_mul_closure : ∀ x ∈ M.computable_with_exp_bound β, ∀ y ∈ M.computable_with_exp_bound β, x * y ∈ M.computable_with_exp_bound β := by
    intro x hx y hy
    rw [← hA] at hx hy ⊢
    exact A.mul_mem hx hy
  have h_diff_on_exists : ∀ f ∈ phi_set_membership M G, f / e k ∈ M.computable_with_exp_bound β := fun f hf => by
    have h1 : f / e k = f / G β * (G β / e k) := by
      have := hG.ne β
      field_simp
    rw [h1]
    exact h_mul_closure _ (hO f hf) _ h_bounded_dep_16
  have h_weyl_norm : ∀ o ∈ M.computable_with_exp_bound β, M.gen X β * X.D o ∈ M.computable_with_exp_bound β := fun o ho =>
    (((h_intro_var_13 L Ω F t hB X b S M hM 0 0 (fun c => by simp) (fun c => by simp)).2 β).2 o ho).2
  obtain ⟨φ₂, hφ₂, add_order_eq_n, -⟩ := (h_frac_simplify β).2 hd
  obtain ⟨c₂, hc₂, c2_bound⟩ := h_deg φ₂ hφ₂
  have hψ : φ₂ / e k ∈ M.computable_with_exp_bound β := h_diff_on_exists _ hφ₂
  have h_w_bound : M.gen X β * X.D (φ₂ / e k) ∈ M.computable_with_exp_bound β := h_weyl_norm _ hψ
  have hw : (valuation_subring_from_beta M β).valuation (M.gen X β * X.D (φ₂ / e k)) = 1 := by
    have hV := hM.tocompatible_valuation_axioms
    have embed_extended_into_augmented := hM.par β
    obtain ⟨-, h_last_component_5, hz⟩ := hK.model.vertex L Ω F t hB X b S M hM β.1
    have injective_power_product := ((hK.loc.valuation_implication L Ω F t hB X b).1 _ _ h_last_component_5).2
    have hrd := hK.loc.derivative_reduction L Ω F t hB X b S M hM
    have independent_on_Z : ∀ a ∈ M.computable_with_exp_bound β, β.2.upper_tail_sup 0 (M.red β.1 a) := fun a ha => ((hRb a).1 (h_o_exists a ha).1).2
    have h_l1 : M.red β.1 1 = 1 := by simpa using hV.extend_valuation_algebra_map β.1 1
    have hu : e k / G β ∈ M.computable_with_exp_bound β := hO _ (he k)
    have hxy : M.red β.1 (G β / e k) * M.red β.1 (e k / G β) = 1 := by
      have h1 : G β / e k * (e k / G β) = 1 := by
        have := hG.ne β
        field_simp
      rw [← hV.cast_zmod_mul _ _ _ h_bounded_dep_16.2.1 hu.2.1, h1, h_l1]
    have hx0 : M.red β.1 (G β / e k) ≠ 0 := left_ne_zero_of_mul_eq_one hxy
    have hy0 : M.red β.1 (e k / G β) ≠ 0 := right_ne_zero_of_mul_eq_one hxy
    have obtain_result_3 : β.2.to_fin_conversion (M.red β.1 (G β / e k)) = 0 := by
      have h1 := hC.valuation_log_index_multiplicative_height_valuation_decompositio L (S.K β.1) β.2 _ _ hx0 hy0
      rw [hxy] at h1
      have h2 : β.2.to_fin_conversion (1 : S.K β.1) = 0 := by
        simpa using hC.trivial_on_base L (S.K β.1) β.2 1 one_ne_zero
      have h3 := (independent_on_Z _ h_bounded_dep_16).resolve_left hx0
      have h4 := (independent_on_Z _ hu).resolve_left hy0
      omega
    have phi_bound : M.red β.1 (φ₂ / G β) ≠ 0 := fun h => by
      rw [h, Span.valuation_alt_zero_maps_to_zero] at add_order_eq_n
      exact absurd add_order_eq_n (by norm_num)
    have h_submodule_eq_one : β.2.to_fin_conversion (M.red β.1 (φ₂ / e k)) = 1 := by
      have h1 : φ₂ / e k = φ₂ / G β * (G β / e k) := by
        have := hG.ne β
        field_simp
      rw [h1, hV.cast_zmod_mul _ _ _ (hO _ hφ₂).2.1 h_bounded_dep_16.2.1, hC.valuation_log_index_multiplicative_height_valuation_decompositio L (S.K β.1) β.2 _ _ phi_bound hx0, add_order_eq_n,
        obtain_result_3, add_zero]
    have hA1 : M.v β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) ≤ 1 := (injective_power_product _).trans hψ.2.1
    have hB1 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) ≤ 1 := (injective_power_product _).trans embed_extended_into_augmented.1.2.1
    have r_le_a_prime : M.red β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (φ₂ / e k)) := by
      simpa [reduction_problem_data.scaled_reduction] using hrd β.1 _ hψ.2.1
    have h_ih_result_3 : M.red β.1 (X.D (M.par β) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (M.par β)) := by
      simpa [reduction_problem_data.scaled_reduction] using hrd β.1 _ embed_extended_into_augmented.1.2.1
    obtain ⟨h_frame_deriv_2, derivative_property⟩ := Span.frame_derivative_property hC (S.X β.1) β.2 h_submodule_eq_one
    obtain ⟨h_deriv, h_prime_2⟩ := Span.frame_derivative_property hC (S.X β.1) β.2 embed_extended_into_augmented.2.1
    have hB0 : X.D (M.par β) ≠ 0 := fun h => h_deriv (by
      rw [← h_ih_result_3, h, zero_div]
      exact (hV.extend_valuation_zero _ 0 (by simp)).2 (by simp))
    have hgen : M.gen X β = 1 / X.D (M.par β) := by simp [reduction_problem_data.gen, hβ]
    have h_submodule_le : X.D (φ₂ / e k) / X.D (M.z β.1) =
        M.gen X β * X.D (φ₂ / e k) * (X.D (M.par β) / X.D (M.z β.1)) := by
      rw [hgen]
      field_simp
    have h_main_bound_4 : (S.X β.1).D (M.red β.1 (φ₂ / e k)) =
        M.red β.1 (M.gen X β * X.D (φ₂ / e k)) * (S.X β.1).D (M.red β.1 (M.par β)) := by
      rw [← r_le_a_prime, ← h_ih_result_3, h_submodule_le]
      exact hV.cast_zmod_mul _ _ _ h_w_bound.2.1 hB1
    have hw0 : M.red β.1 (M.gen X β * X.D (φ₂ / e k)) ≠ 0 := fun h => h_frame_deriv_2 (by rw [h_main_bound_4, h, zero_mul])
    have submodule_base_change_2 : β.2.to_fin_conversion (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) = 0 := by
      have h1 := hC.valuation_log_index_multiplicative_height_valuation_decompositio L (S.K β.1) β.2 _ _ hw0 h_deriv
      rw [← h_main_bound_4] at h1
      omega
    refine unit_submodule_from_B _ h_w_bound fun h0 => ?_
    have h1 := hC.val_residue_approx L (S.K β.1) β.2 (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) (Or.inr (by omega))
    change β.2.val (M.red β.1 _) = 0 at h0
    rw [h0, map_zero, sub_zero] at h1
    rcases h1 with h | h
    · exact hw0 h
    · omega
  have log_absnorm_sum : M.gen X β * X.D (φ₂ / e k) =
      ∑ j, algebraMap Ω F (c₂ j) * (M.gen X β * X.D (e j / e k)) := by
    rw [← c2_bound, Finset.sum_div, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_div_assoc, Derivation.map_smul, Algebra.smul_def]
    ring
  rw [log_absnorm_sum] at hw
  obtain ⟨j, -, hj⟩ := Span.unit_exists_in_ring (valuation_subring_from_beta M β) Finset.univ _ _ (fun j _ => h_reindex_inl _ (hc₂ j))
    (fun j _ => (h_o_exists _ (h_weyl_norm _ (h_diff_on_exists _ (he j)))).1) hw
  obtain ⟨hj0, term_rhfntb⟩ := unit_in_subring_2 _ (h_weyl_norm _ (h_diff_on_exists _ (he j))) hj
  exact ⟨e j, Finset.mem_image_of_mem _ (Finset.mem_univ _), right_ne_zero_of_mul hj0,
    h_weyl_norm _ (h_diff_on_exists _ (he j)), term_rhfntb⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
