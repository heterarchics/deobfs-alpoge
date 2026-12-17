import Proofs.norm_preserving_shift
import Proofs.sym2_matrix_quadratic_forms
import Proofs.height_bound_computability
import Proofs.gauss_sum_vanishing
import Proofs.analytic_height_inequality
import Proofs.theta_lattice_quasi_periodicity
import Proofs.factorial_pi_bound
import Proofs.sym2_bilinear_summability

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix

open multivariable_power_series_bounds Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem reduction_set_properties_matrix_quadratic_forms_2.divisibility_conclusion (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (hA : reduction_implies_equivalence) (hC : theta_nonvanishing_matrix_quadratic_forms_4) (hB : theta_growth_bound)
    (hE : theta_spanning_condition) (h : reduction_set_properties_matrix_quadratic_forms_2 N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    height_comparison_bound_matrix_quadratic_forms_2 g N M (auxiliary_height_coefficient (auxiliary_total_count g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine height_bound_from_period_matrix_condition hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β sym_implies hχ hα hu hw => ?_
  have ha : congruent_mod_lattice_matrix_quadratic_forms_2 M (scaled_lattice_vector_matrix_quadratic_forms_2 M l) 0 := congruence_zero_iff_lattice.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := finite_spanning_set_for hP hM h₂ hN ha χ
  have red : ∀ Ω, symmetric_positive_definite_imaginary Ω → ∃ s ξ, scaled_symmetric_matrix M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      auxiliary_finset N M (scaled_lattice_vector_matrix_quadratic_forms_2 M l) χ (truncation_submodule Ω) = c • auxiliary_finset N M (scaled_lattice_vector_matrix_quadratic_forms_2 M l) χ ((δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix M ξ)) := fun Ω sym_implies => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω sym_implies
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' sym_implies st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := sym2_to_matrix_surjective hM (h.symm_implies _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.symm_implies _ hF) ▸ h₃.proportional_under_isomorphism hP sym_implies (h.symm_implies _ hF)⟩
  have back : ∀ s Ω', symmetric_positive_definite_imaginary Ω' → ∃ Ω, symmetric_positive_definite_imaginary Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      auxiliary_finset N M (scaled_lattice_vector_matrix_quadratic_forms_2 M l) χ ((δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_2 Ω') = c • auxiliary_finset N M (scaled_lattice_vector_matrix_quadratic_forms_2 M l) χ (truncation_submodule Ω) := fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.proportional_under_isomorphism (N := N) (a := scaled_lattice_vector_matrix_quadratic_forms_2 M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (extended_index_type_matrix_quadratic_forms_2 g N M) S (auxiliary_total_count g M R) :=
    { domain := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}
      reduced := {ξ | scaled_symmetric_matrix M ξ ∈ F}
      value := fun s ξ => auxiliary_finset N M (scaled_lattice_vector_matrix_quadratic_forms_2 M l) χ ((δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix M ξ))
      pos := by unfold auxiliary_total_count; positivity
      sym2_card_le_succ_sq := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      finite_cardinality_bound_twist_data_group_structure := card.trans (by unfold auxiliary_total_count; omega)
      isOpen := positive_def_set_is_open
      isPreconnected := positive_def_set_is_preconnected
      h_reduced_subset := fun ξ hξ => h.symm_implies _ hξ
      floor_scaled_value_in_interval := fun ξ hξ t ht => positive_def_preserved_under_imag_shift hξ ht
      bounded_by_system_construction := fun s i => (divisor_character_sum_vanishing hP hE hM h₂ hN ha i).mono (by unfold auxiliary_total_count; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.proportional_under_isomorphism (N := N) (a := scaled_lattice_vector_matrix_quadratic_forms_2 M l) (χ := χ) hP h₁ h₃
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective hM h₃.1
        exact ⟨index_map_x, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', index_map_x, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', index_map_x, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.imaginary_part_bound _ hξ).shift hR (B := auxiliary_total_count g M R) (by unfold auxiliary_total_count; omega) ht
        refine ⟨k.sign_of_bool (by positivity), fun s => (norm_upper_bound_matrix_quadratic_forms hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.norm_lower_bound_matrix_quadratic_forms (a := scaled_lattice_vector_matrix_quadratic_forms_2 M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (aux_power_bound_g_M_R g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ linear_times_four_times_four_pow_g_plus_one g * aux_power_bound_g_M_R g M R ≤ auxiliary_total_count g M R by unfold auxiliary_total_count; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ auxiliary_total_count g M R := by unfold auxiliary_total_count; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω sym_implies
  refine height_inequality_bound_multivariable_power_series_bounds_3 _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.symm_implies _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤ (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have of_target : ∀ᶠ t : ℂ in 𝓝 0, symmetric_positive_definite_imaginary (scaled_symmetric_matrix M (ξ + t • v)) :=
      line.continuousAt.eventually (positive_def_set_is_open.mem_nhds (by simpa using h.symm_implies _ hξ))
    refine sym2_to_matrix_injective hM (h.symmetric_perturbation_is_zero (a := scaled_lattice_vector_matrix_quadratic_forms_2 M l) (χ := χ) (γ := δ s) (c := c)
      hP hM h₂ hN hξ (operator_symmetry v)
      (by simpa only [operator_linearity_matrix_quadratic_forms] using of_target) (fun b => ?_)
      (h.nonvanishing_of_nested_component hP hA hC hM h₂ hN (h.symm_implies _ hξ)) fun j => by simp only [← operator_linearity_matrix_quadratic_forms]; exact hd j)
    have cone_eval_polynomial_analytic := (hE g M b none).choose_spec.1.analytic_on_h_congruence positive_def_set_is_open _ of_target.self_of_nhds
    refine (cone_eval_polynomial_analytic.differentiableAt.comp 0 line).congr_of_eventuallyEq (of_target.mono fun t ht => ?_)
    simp only [← operator_linearity_matrix_quadratic_forms, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.trace_imaginary_part_upper_bound (a := scaled_lattice_vector_matrix_quadratic_forms_2 M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, preimage_of_compact_is_compact_matrix_quadratic_forms_3 hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.nonvanishing_of_nested_component hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem computable_good_parameters_exist : computable_good_parameters := by
  obtain ⟨N, R, h₁, h₂, h⟩ := residue_map_polynomial_hom
  refine ⟨N, fun g M => auxiliary_height_coefficient (auxiliary_total_count g M (R g)), h₁, computability_instance.comp
    (computable_composition_of_three_functions Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.period_lattice_property theta_quasi_periodicity_holds reduction_implies_equivalence_holds h₃, fun M hM hN =>
    hF.divisibility_conclusion theta_quasi_periodicity_holds reduction_implies_equivalence_holds theta_nonvanishing_holds derivation_nilpotence_bounded_matrix_quadratic_forms tangent_approximation_property_main h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end matrix_quadratic_forms
