import Proofs.submodule_rank_pair_property
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module

namespace pair_degree_properties

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem derivation_nonneg {D : divisor_data k F} (h : 0 ≤ D) : 0 ≤ D.degree_2 := by
  unfold divisor_data.degree_2 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => Finsupp.le_def.mp h P

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem witt_vector_single_valuation (P : valuation_subring_data_reduced_basis_valuation k F) : divisor_data.degree_2 (Finsupp.single P (1 : ℤ) : divisor_data k F) = 1 := by
  unfold divisor_data.degree_2
  exact Finsupp.sum_single_index rfl

theorem pair_degree_intermediate_value {D : divisor_data k F} (hD : 0 ≤ D) :
    ∀ n : ℕ, (n : ℤ) ≤ D.degree_2 → ∃ D' : divisor_data k F, 0 ≤ D' ∧ D' ≤ D ∧ D'.degree_2 = n := by
  classical
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, le_rfl, hD, by simp [divisor_data.degree_2]⟩
  | succ n ih =>
    intro hn
    push_cast at hn
    obtain ⟨D', h0, hle, total_coeff_degree⟩ := ih (by omega)
    obtain ⟨P, hP⟩ : ∃ P, D' P < D P := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      have q_exists : D' = D := le_antisymm hle (Finsupp.le_def.mpr hc)
      rw [q_exists] at total_coeff_degree
      omega
    refine ⟨D' + Finsupp.single P 1, ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp h0 Q
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      rw [Finsupp.single_apply]
      split_ifs <;> omega
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp hle Q
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    · rw [divisor_data.add_is_additive, total_coeff_degree, witt_vector_single_valuation]
      push_cast
      ring

end pair_degree_properties

open pair_degree_properties in
theorem pair_main_result_pair_lattice_reduction_properties_2 : lattice_axioms_implies_extension_existence := by
  intro hL k F _ _ _ _ X U c hU hdim hc
  have : FiniteDimensional k (X.R 2 0) := hL.h_finite_dim_7 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have hpos : 0 < finrank k U := by omega
  let b : Fin (finrank k U) → F := fun i => (Module.finBasis k U i : F)
  have corollary_Q : ∀ i, b i ≠ 0 := fun i h =>
    (Module.finBasis k U).ne_zero i (Subtype.ext (by simpa [b] using h))
  have h_exists_5 : ∀ i, b i ∈ U := fun i => (Module.finBasis k U i).2
  have kernel_nonzero : (Finset.univ : Finset (Fin (finrank k U))).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let φ : valuation_subring_data_reduced_basis_valuation k F → ℤ := fun P => Finset.univ.sup' kernel_nonzero fun i => -P.to_fin_conversion (b i)
  have hφ : (Function.support φ).Finite := by
    refine (Set.finite_iUnion fun i => hL.valuation_finite_support_3 k F (b i) (corollary_Q i)).subset ?_
    intro P hP
    simp only [Set.mem_iUnion]
    by_contra cubic_diophantine_bound_for_helper_fn
    have h_eval_zero_15 : ∀ i, P.to_fin_conversion (b i) = 0 := fun i => by
      by_contra h
      exact cubic_diophantine_bound_for_helper_fn ⟨i, h⟩
    apply hP
    simp only [φ, h_eval_zero_15, neg_zero, Finset.sup'_const]
  let E : divisor_data k F := divisor_data.witt_vector_curry φ
  have hE : ∀ P, E P = φ P := divisor_data.finite_support_sum_eval φ hφ
  have independent_on_Z : ∀ P i, -P.to_fin_conversion (b i) ≤ E P := fun P i => by
    rw [hE]
    exact Finset.le_sup' (fun i => -P.to_fin_conversion (b i)) (Finset.mem_univ i)
  have h_base_case_2 : ∀ P, ∃ i, E P = -P.to_fin_conversion (b i) := fun P => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' kernel_nonzero fun i => -P.to_fin_conversion (b i)
    exact ⟨i, (hE P).trans hi⟩
  have h_b_in_product : ∀ i, b i ∈ bounded_element_submodule k E := fun i => by
    rw [hL.valuation_ring_membership]
    intro P
    exact Or.inr (by have := independent_on_Z P i; omega)
  have h_subgroup_bound : U ≤ bounded_element_submodule k E := by
    intro u hu
    have h' := congrArg Subtype.val ((Module.finBasis k U).sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    rw [← h']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_b_in_product i)
  have h_divisor_bound_2 : E ≤ (2 : ℤ) • X.K := by
    rw [Finsupp.le_def]
    intro P
    obtain ⟨i, hi⟩ := h_base_case_2 P
    have hm : b i ∈ bounded_element_submodule k ((2 : ℤ) • X.K + 0) := hU (h_exists_5 i)
    have h1 := (((hL.valuation_ring_membership k F _ _).mp hm) P).resolve_left (corollary_Q i)
    simp only [add_zero] at h1
    omega
  have degree_map_preserved : ((2 : ℤ) • X.K).degree_2 = 4 * (genus_2 k F : ℤ) - 4 := by
    rw [divisor_data.divisor_smul_coeff, hL.rank_formula_3 k F X]
    ring
  have hD0 : 0 ≤ (2 : ℤ) • X.K - E := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp h_divisor_bound_2 P
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h_deg_le_e : E.degree_2 ≤ 4 * (genus_2 k F : ℤ) - 4 := by
    have := derivation_nonneg hD0
    rw [divisor_data.degree_sub, degree_map_preserved] at this
    omega
  refine ⟨E, ⟨h_subgroup_bound, fun P => ?_⟩, ?_, h_deg_le_e⟩
  · obtain ⟨i, hi⟩ := h_base_case_2 P
    exact ⟨b i, h_exists_5 i, corollary_Q i, by omega⟩
  by_contra hlt
  obtain ⟨D, h0, hle, total_coeff_degree⟩ := pair_degree_intermediate_value hD0 (c + 1) (by
    rw [divisor_data.degree_sub, degree_map_preserved]
    push_cast
    omega)
  have h_lt_two_pow_2 : E ≤ (2 : ℤ) • X.K - D := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp hle P
    simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢
    omega
  have h_u_le_range_g : U ≤ bounded_element_submodule k ((2 : ℤ) • X.K - D) := h_subgroup_bound.trans (frame_rank_monotone hL.valuation_ring_membership h_lt_two_pow_2)
  have h_degree_norm_bound : ((2 : ℤ) • X.K - D).degree_2 = 4 * (genus_2 k F : ℤ) - 4 - (c + 1) := by
    rw [divisor_data.degree_sub, degree_map_preserved, total_coeff_degree]
    push_cast
    ring
  have log_ratio_nonneg := hL.finrank_degree k F ((2 : ℤ) • X.K - D) (by rw [h_degree_norm_bound]; omega)
  have : FiniteDimensional k (bounded_element_submodule k ((2 : ℤ) • X.K - D)) := hL.h_finite_dim_7 k F _
  have hmono := Submodule.finrank_mono h_u_le_range_g
  rw [h_degree_norm_bound] at log_ratio_nonneg
  have : (finrank k U : ℤ) ≤ finrank k (bounded_element_submodule k ((2 : ℤ) • X.K - D)) := by exact_mod_cast hmono
  omega

end bounded_height_framework.reduced_basis_valuation.Pair
