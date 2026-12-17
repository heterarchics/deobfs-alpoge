import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace is_orthogonal_all_levels

open IsLocalRing

theorem residue_subfield (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : matrix_filtration_data M) :
    Γ.ρ '' {f | f.1 ∈ (algebraMap M.F M.K).range} ⊆ (algebraMap M.residue_field_field_extension_valuation Γ.L).range := by
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  have hO : ∀ b : M.O, algebraMap M.F M.K (algebraMap M.O M.F b) = algebraMap M.O M.K b :=
    fun b => (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm
  have h_main_bound_3 : ∀ (b : M.O) (f : Γ.V), f.1 = algebraMap M.O M.K b →
      Γ.ρ f = algebraMap M.residue_field_field_extension_valuation Γ.L (residue M.O b) := by
    intro b f hf
    rw [← Γ.const b]
    exact congrArg Γ.ρ (Subtype.ext hf)
  by_cases ha0 : a = 0
  · exact ⟨residue M.O 0, (h_main_bound_3 0 f (by rw [← ha, ha0, map_zero, map_zero])).symm⟩
  have hV : ValuationRing M.O := inferInstance
  rcases ValuationRing.isInteger_or_isInteger M.O a with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨residue M.O b, (h_main_bound_3 b f (by rw [← ha, ← hb, hO])).symm⟩
  · by_cases hu : IsUnit b
    · refine ⟨residue M.O ↑hu.unit⁻¹, (h_main_bound_3 _ f ?_).symm⟩
      rw [← ha, ← hO]
      congr 1
      rw [map_units_inv, IsUnit.unit_spec, hb, inv_inv]
    · exfalso
      have hm : residue M.O b = 0 := (residue_eq_zero_iff b).2 hu
      let f' : Γ.V := ⟨algebraMap M.O M.K b, Γ.base b⟩
      have h1 : f * f' = 1 := by
        apply Subtype.ext
        change f.1 * algebraMap M.O M.K b = 1
        rw [← ha, ← hO, hb, ← map_mul, mul_inv_cancel₀ ha0, map_one]
      have h2 := congrArg Γ.ρ h1
      rw [map_mul, map_one, h_main_bound_3 b f' rfl, hm, map_zero, mul_zero] at h2
      exact zero_ne_one h2

end is_orthogonal_all_levels

theorem ten_hypothesis_implication_chain_e : long_implication_chain_e := by
  intro _ hFG h_conjugation h_product_bound_7 hDL h_gen_result h_one_le_prod h_intro_bound h_total_deg_zero bound_result M Γ g hg
  have h_apply := h_total_deg_zero M Γ
  obtain ⟨g', hg'⟩ : ∃ g', transcendental_growth_condition M.residue_field_field_extension_valuation Γ.L g' :=
    ⟨_, ((hFG M.residue_field_field_extension_valuation Γ.L).1 _).2 ⟨h_apply, rfl⟩⟩
  have hle := bound_result M Γ g g' hg hg'
  have trans_ext_val_eq : transcendental_extension_field_extension_valuation M.residue_field_field_extension_valuation Γ.L := h_apply.1
  have h_transcendental_ext : transcendental_extension_field_extension_valuation M.F M.K := M.function.1
  have hnr : ∀ {k L : Type} [Field k] [Field L] [Algebra k L] (x : L), Transcendental k x →
      x ∉ (algebraMap k L).range := fun x hx ⟨c, hc⟩ => hx (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨⟨ψ, hψ⟩, h_le_add⟩ := hg
  obtain ⟨h_tendsto, term_rcfefj, h_psi_exists_2⟩ := h_le_add ψ hψ
  obtain ⟨Z⟩ := h_one_le_prod M Γ ψ h_tendsto
  obtain ⟨hsum, degree_bound_eq_2⟩ := h_intro_bound M Γ ψ Z h_tendsto
  have := term_rcfefj
  have hn : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  set n := Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K with n_def
  have hS : Z.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨e, y, he, specialization_transfer_preservation_polynomial_evaluation_and_n, h_directed, second_component_2⟩ := h_conjugation M.residue_field_field_extension_valuation Γ.L trans_ext_val_eq h_apply _ _ Z.divisor hS
  rw [hsum] at h_directed
  obtain ⟨height_bound_implications, hN1⟩ := Filter.eventually_atTop.1 h_psi_exists_2
  obtain ⟨-, -, h_eventually_dual_zero⟩ := hg'.2 y (hnr y specialization_transfer_preservation_polynomial_evaluation_and_n)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 h_eventually_dual_zero
  set d := Module.finrank (IntermediateField.adjoin M.residue_field_field_extension_valuation {y}) Γ.L with d_finrank
  set m := height_bound_implications + N2 + 1 with hm
  have hm0 : 0 < m := by omega
  have hA := hN1 (e * m) (by nlinarith)
  have hB := hN2 m (by omega)
  obtain ⟨finite_dim_extend, -, -⟩ := h_product_bound_7 M.F M.K h_transcendental_ext ψ (e * m) h_tendsto
  obtain ⟨h_specialization, h_pow_in_l, -⟩ := h_product_bound_7 M.residue_field_field_extension_valuation Γ.L trans_ext_val_eq y m specialization_transfer_preservation_polynomial_evaluation_and_n
  obtain ⟨E', h_exists_field, extension_data⟩ := h_gen_result M Γ _ finite_dim_extend
  have h_subfield_gen : E' ≤ integral_pair_set M.residue_field_field_extension_valuation y m := by
    intro x hx
    have hx' : x ∈ (E' : Set Γ.L) := hx
    rw [h_exists_field] at hx'
    obtain ⟨f, hf, rfl⟩ := hx'
    rw [second_component_2]
    exact degree_bound_eq_2 (e * m) f hf
  have hAB := Submodule.finrank_mono h_subfield_gen
  have hd : m * d ≤ e * m * n := by
    calc m * d ≤ m * (e * n) := Nat.mul_le_mul_left _ h_directed
      _ = e * m * n := by ring
  have hgg : g = g' := by omega
  have iterated_deriv_eq : m * d = e * m * n := by omega
  refine ⟨hgg ▸ hg', ?_⟩
  have q_exists : E' = integral_pair_set M.residue_field_field_extension_valuation y m := Submodule.eq_of_le_of_finrank_eq h_subfield_gen (by omega)
  have integrality_result : y ^ m ∈ integral_pair_set M.residue_field_field_extension_valuation y m := by
    refine Submodule.subset_span ⟨?_, ?_⟩
    · have hmem : y ^ m ∈ Algebra.adjoin M.residue_field_field_extension_valuation {y} :=
        Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton y)) m
      exact isIntegral_algebraMap (R := Algebra.adjoin M.residue_field_field_extension_valuation {y}) (A := Γ.L)
        (x := ⟨y ^ m, hmem⟩)
    · rw [div_self (pow_ne_zero _ specialization_transfer_preservation_polynomial_evaluation_and_n.ne_zero)]
      exact isIntegral_one
  rw [← q_exists] at integrality_result
  have h_mem_set_2 : y ^ m ∈ (E' : Set Γ.L) := integrality_result
  rw [h_exists_field] at h_mem_set_2
  obtain ⟨φ, h_phi_in_field, hφ⟩ := h_mem_set_2
  have hφt : Transcendental M.residue_field_field_extension_valuation (Γ.ρ φ) := hφ ▸ specialization_transfer_preservation_polynomial_evaluation_and_n.pow hm0
  obtain ⟨h_phi_le_s, hfd⟩ := hDL M.F M.K M.residue_field_field_extension_valuation Γ.L Γ.V Γ.ρ φ Γ.surjective_cover (is_orthogonal_all_levels.residue_subfield M Γ) hφt
  obtain ⟨-, h_property_3, -⟩ := h_le_add φ.1 (hnr _ h_phi_le_s)
  have h1 := (hfd h_property_3).2
  have h2 := (h_product_bound_7 M.F M.K h_transcendental_ext ψ (e * m) h_tendsto).2.2 φ.1 h_phi_in_field h_phi_le_s
  have h3 := h_pow_in_l hm0
  rw [← hφ] at h3
  rw [← n_def] at h2
  exact ⟨φ, hφt, le_antisymm h1 (h2.trans (h3.trans iterated_deriv_eq).ge)⟩

end bounded_height_framework.smooth_proper_integral_curve
