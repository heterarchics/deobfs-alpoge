import Proofs.frame_filtration_existence
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.frame_valuation_properties
open reduced_basis_valuation
set_option linter.unusedSectionVars false

theorem finitely_supported_sum_over_roots {K : Type} [Field K] [Algebra ℂ K] {f : K} {m : ℕ} (Qs : Fin m → valuation_subring_data_reduced_basis_valuation ℂ K)
    (hinj : ∀ i j, Qs i = Qs j → i = j) (hz : ∀ P, P.upper_tail_sup 1 f ↔ ∃ i, Qs i = P) (ψ : valuation_subring_data_reduced_basis_valuation ℂ K → ℂ) :
    ∑ᶠ (y) (_ : y.upper_tail_sup 1 f), ψ y = ∑ i, ψ (Qs i) := by
  have hS : {y : valuation_subring_data_reduced_basis_valuation ℂ K | y.upper_tail_sup 1 f} = Set.range Qs := Set.ext hz
  have hi : Function.Injective Qs := by
    intro i j h
    exact hinj i j h
  calc ∑ᶠ (y) (_ : y.upper_tail_sup 1 f), ψ y = ∑ᶠ y ∈ {y : valuation_subring_data_reduced_basis_valuation ℂ K | y.upper_tail_sup 1 f}, ψ y := rfl
    _ = ∑ᶠ y ∈ Set.range Qs, ψ y := by rw [hS]
    _ = ∑ᶠ i, ψ (Qs i) := finsum_mem_range hi
    _ = ∑ i, ψ (Qs i) := finsum_eq_sum_of_fintype _

theorem root_sum_characterization (pl : height_axioms_hold_transcendence_main_implications) {K : Type} [Field K] [Algebra ℂ K] [alg_closed_char_zero_with_transcendental_ext ℂ K] {f : K} {e : ℕ}
    (hf : f ≠ 0) (he : element_degree_as_nat ℂ f ≤ e) (ψ : valuation_subring_data_reduced_basis_valuation ℂ K → ℂ) (a : ℂ) :
    a = ∑ᶠ (y) (_ : y.upper_tail_sup 1 f), ψ y ↔ ∃ m ≤ e, ∃ Qs : Fin m → valuation_subring_data_reduced_basis_valuation ℂ K,
      (∀ i j, Qs i = Qs j → i = j) ∧ (∀ P, P.upper_tail_sup 1 f ↔ ∃ i, Qs i = P) ∧ a = ∑ i, ψ (Qs i) := by
  constructor
  · rintro rfl
    obtain ⟨hfin, hcard, -⟩ := (pl ℂ K).zeros f hf
    have hz : ∀ P, P.upper_tail_sup 1 f ↔ ∃ i, (hfin.toFinset.equivFin.symm i : valuation_subring_data_reduced_basis_valuation ℂ K) = P := by
      intro P
      constructor
      · intro hP
        exact ⟨hfin.toFinset.equivFin ⟨P, hfin.mem_toFinset.2 hP⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2
    have hinj : ∀ i j, (hfin.toFinset.equivFin.symm i : valuation_subring_data_reduced_basis_valuation ℂ K) = hfin.toFinset.equivFin.symm j →
        i = j := fun i j h => hfin.toFinset.equivFin.symm.injective (Subtype.ext h)
    have hm : hfin.toFinset.card ≤ e := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard.trans he
    exact ⟨_, hm, _, hinj, hz, finitely_supported_sum_over_roots _ hinj hz ψ⟩
  · rintro ⟨m, -, Qs, hinj, hz, rfl⟩
    exact (finitely_supported_sum_over_roots Qs hinj hz ψ).symm

variable {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure} {φ : ∀ π x, (C π x).K}

theorem valuation_bound_by_exponent (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (pl : height_axioms_hold_transcendence_main_implications) (fd : frame_properties_hold) (kl : extended_defining_structure)
    (pb : quasi_module_structure) {e : Γ.P → ℕ} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (cartan_element_bracket_action : admissible_growth e) (hφ : bounded_and_interpolates Γ C φ) :
    norm_decomposition Γ fun π x => element_degree_as_nat ℂ (φ π x) ≤ e π := by
  refine norm_decomposition.congr ?_ fun π x => (pl ℂ (C π x).K).list (φ π x) (e π)
  refine pb.ex (W := fun π => Fin (e π)) hc (uniform_measure_bound.fin cartan_element_bracket_action) fun Γ' ρ Qs hQs => ?_
  refine universal_preservation_under_tame dl pb (hc.pull ρ) fun Γ'' ρ' P hP => ?_
  refine dl.h_def_8 (uniform_measure_bound.fin (cartan_element_bracket_action.comp (ρ'.trans ρ).chain_from_atTop_convergence)).finite_witness_for_adjoin fun h_45 h_rho_properties A => ?_
  refine dl.and (dl.h_defs_field (uniform_measure_bound.fin (cartan_element_bracket_action.comp ((h_rho_properties.trans ρ').trans ρ).chain_from_atTop_convergence)) fun h_fin_bound h_rho_property i =>
    dl.imp (dl.pure _) (uniqueness_under_tame fd dl kl pb ((hc.pull ρ).pull ((h_rho_property.trans h_rho_properties).trans ρ'))
      (hQs.forget_2 ((h_rho_property.trans h_rho_properties).trans ρ') i) (hP.pull (h_rho_property.trans h_rho_properties)))) ?_
  exact product_valuation_n_at_phi L dl fd kl pb ((hc.pull ρ).pull (h_rho_properties.trans ρ'))
    (admissible_growth.int_neg (admissible_growth.nat_coe_int (admissible_growth.weight_dominate (cartan_element_bracket_action.comp ((h_rho_properties.trans ρ').trans ρ).chain_from_atTop_convergence)
      fun π => (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))))
    (hP.pull h_rho_properties) ((hφ.pull ρ).pull (h_rho_properties.trans ρ'))

theorem equivariant_root_sum_property (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (drop_prefix_x : definable_complex_functions_axioms) (pl : height_axioms_hold_transcendence_main_implications) (fd : frame_properties_hold)
    (kl : extended_defining_structure) (pb : quasi_module_structure) {ψ : ∀ π x, valuation_subring_data_reduced_basis_valuation ℂ (C π x).K → ℂ} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hφ : bounded_and_interpolates Γ C φ)
    (h0 : ∀ π x, φ π x ≠ 0)
    (hψ : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) Q, vanishes_at_ratio Γ' (ρ.pull_2 C) Q →
      is_section_transcendence_main_implications Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    is_section_transcendence_main_implications Γ fun π x => ∑ᶠ (y : valuation_subring_data_reduced_basis_valuation ℂ (C π x).K) (_ : y.upper_tail_sup 1 (φ π x)), ψ π x y := by
  obtain ⟨e, cartan_element_bracket_action, he⟩ := hφ.1
  refine drop_prefix_x.graph fun Γ' ρ a ha => ?_
  refine norm_decomposition.congr ?_ fun π x => root_sum_characterization pl (h0 _ _) (he _ _) _ (a π x)
  refine dl.bracket_action_comp (cartan_element_bracket_action.comp ρ.chain_from_atTop_convergence) fun h_rho_eq_on_g2 rho_eq_s_on_G2 m tm => ?_
  have norm_inv_two_complex_le_one := hc.pull (rho_eq_s_on_G2.trans ρ)
  refine pb.ex (W := fun π => Fin (m π)) norm_inv_two_complex_le_one (uniform_measure_bound.fin tm) fun h_45 h_rho_properties Qs hQs => ?_
  have hc3 := norm_inv_two_complex_le_one.pull h_rho_properties
  refine dl.and ?_ (dl.and ?_ ?_)
  · refine dl.h_defs_field (uniform_measure_bound.fin (tm.comp h_rho_properties.chain_from_atTop_convergence)) fun h_fin_bound h_rho_property i => ?_
    refine dl.h_defs_field (uniform_measure_bound.fin (tm.comp (h_rho_property.trans h_rho_properties).chain_from_atTop_convergence)) fun h_index_2 schwarz_approx j => ?_
    exact dl.imp (uniqueness_under_tame fd dl kl pb (hc3.pull (schwarz_approx.trans h_rho_property)) (hQs.forget_2 (schwarz_approx.trans h_rho_property) fun π => i (schwarz_approx.par π))
      (hQs.forget_2 (schwarz_approx.trans h_rho_property) j)) (dl.pure _)
  · refine universal_preservation_under_tame dl pb hc3 fun h_fin_bound h_rho_property P hP => ?_
    exact dl.iff (pb.zero (hc3.pull h_rho_property) hP ((hφ.pull (rho_eq_s_on_G2.trans ρ)).pull (h_rho_property.trans h_rho_properties)))
      (dl.h_def_8 (uniform_measure_bound.fin (tm.comp (h_rho_property.trans h_rho_properties).chain_from_atTop_convergence)) fun h_index_2 schwarz_approx i =>
        uniqueness_under_tame fd dl kl pb (hc3.pull (schwarz_approx.trans h_rho_property)) (hQs.forget_2 (schwarz_approx.trans h_rho_property) i) (hP.pull schwarz_approx))
  · exact drop_prefix_x.eq (ha.pull (h_rho_properties.trans rho_eq_s_on_G2))
      (drop_prefix_x.sum (admissible_growth.weight_dominate (tm.comp h_rho_properties.chain_from_atTop_convergence) fun π => (Finset.card_univ.trans (Fintype.card_fin _)).le)
        fun h_fin_bound h_rho_property i _ => hψ h_fin_bound (((h_rho_property.trans h_rho_properties).trans rho_eq_s_on_G2).trans ρ) _ (hQs.forget_2 h_rho_property i))

end bounded_height_framework.algebraic_independence_bounding.frame_valuation_properties
