import Proofs.tame_pair_valuation
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.frame_valuation_properties
open reduced_basis_valuation Module
set_option linter.unusedSectionVars false

section
variable {K : Type} [Field K] [Algebra ℂ K] [alg_closed_char_zero_with_transcendental_ext ℂ K]

theorem frame_denominator_nonzero (L : conjecture_bundle_reduced_basis_valuation) (X : Frame ℂ K) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {u : K} (hu : P.to_fin_conversion u = 1) :
    X.D u ≠ 0 := by
  intro h0
  obtain ⟨D, hD⟩ := L.exists_derivation_unit ℂ K u (frame_element_membership L P hu)
  have e := L.derivation_scaling_value ℂ K D X.D u hD
  have h1 := X.hD
  rw [e, h0, zero_smul] at h1
  simp at h1

theorem frame_divisibility_independent_of_root (L : conjecture_bundle_reduced_basis_valuation) (X : Frame ℂ K) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {u t : K} (hu : P.to_fin_conversion u = 1)
    (ht : P.to_fin_conversion t = 1) (w : ℕ) (φ : K) : P.upper_tail_sup 0 (φ / X.D u ^ w) ↔ P.upper_tail_sup 0 (φ / X.D t ^ w) := by
  by_cases phi_is_nonzero : φ = 0
  · simp [phi_is_nonzero, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  · have du := pow_ne_zero w (frame_denominator_nonzero L X P hu)
    have dt := pow_ne_zero w (frame_denominator_nonzero L X P ht)
    have e : P.to_fin_conversion (X.D u) = P.to_fin_conversion (X.D t) := by
      have := L.frame_k_formula ℂ K X P u hu
      have := L.frame_k_formula ℂ K X P t ht
      omega
    rw [le_of_val_iff_le_val P (div_ne_zero phi_is_nonzero du), le_of_val_iff_le_val P (div_ne_zero phi_is_nonzero dt), valuation_div_subtracts L P phi_is_nonzero du,
      valuation_div_subtracts L P phi_is_nonzero dt, valuation_nat_pow_scales L P (frame_denominator_nonzero L X P hu), valuation_nat_pow_scales L P (frame_denominator_nonzero L X P ht), e]

theorem frame_existence_bounded_degree (L : conjecture_bundle_reduced_basis_valuation) (fd : frame_properties_hold) : ∃ X : Frame ℂ K, element_degree_as_nat ℂ X.x ≤ 2 * genus_2 ℂ K + 1 := by
  have := L.infinitely_many_valuations_2 ℂ K
  obtain ⟨P⟩ : Nonempty (valuation_subring_data_reduced_basis_valuation ℂ K) := inferInstance
  obtain ⟨t, htd, ht⟩ := (fd ℂ K).param P
  obtain ⟨D, hD⟩ := L.exists_derivation_unit ℂ K t (frame_element_membership L P ht)
  exact ⟨⟨t, D, hD⟩, htd⟩

theorem frame_linear_independent_basis (L : conjecture_bundle_reduced_basis_valuation) (fd : frame_properties_hold) (X : Frame ℂ K) {g : ℕ} (hg : genus_2 ℂ K = g) :
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧
      Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  rw [Nat.cast_one]
  have : FiniteDimensional ℂ (X.R 1 0) := L.h_finite_dim_7 ℂ K _
  have hr : finrank ℂ (X.R 1 0) = g := ((fd ℂ K).rank X).trans hg
  refine ⟨fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K),
    (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).linearIndependent.map' (X.R 1 0).subtype
      (Submodule.ker_subtype _), ?_⟩
  have e : Set.range (fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K)) =
      (X.R 1 0).subtype '' Set.range (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr) := by
    rw [← Set.range_comp]
    rfl
  rw [e, Submodule.span_image, (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem frame_dimension_equivalence (L : conjecture_bundle_reduced_basis_valuation) (fd : frame_properties_hold) (g : ℕ) : genus_2 ℂ K = g ↔ ∃ X : Frame ℂ K,
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧ Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  constructor
  · intro hg
    obtain ⟨X, -⟩ := frame_existence_bounded_degree L fd (K := K)
    exact ⟨X, frame_linear_independent_basis L fd X hg⟩
  · rintro ⟨X, φ, hi, hs⟩
    rw [Nat.cast_one] at hs
    rw [← (fd ℂ K).rank X, ← hs, finrank_span_eq_card hi, Fintype.card_fin]

end

theorem span_iff_membership {K : Type} [Field K] [Algebra ℂ K] {J : Type} (v : J → K) (M : Submodule ℂ K) :
    Submodule.span ℂ (Set.range v) = M ↔
      (∀ j, v j ∈ M) ∧ ∀ f, f ∈ M → f ∈ Submodule.span ℂ (Set.range v) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun f hf => ?_⟩
    · rw [← h]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [h]
      exact hf
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 h1)) fun f hf => h2 f hf

variable {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure} {φ : ∀ π x, (C π x).K}

theorem fiberwise_membership_in_frame_component (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (fd : frame_properties_hold) (kl : extended_defining_structure) (pb : quasi_module_structure)
    {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C)
    (hX : bounded_and_interpolates Γ C fun π x => (X π x).x) (level_weight : admissible_growth w) (hφ : bounded_and_interpolates Γ C φ) :
    norm_decomposition Γ fun π x => φ π x ∈ (X π x).R (w π) 0 := by
  obtain ⟨g, tg, hg⟩ := kl.base_degree_dominates_2 hc
  refine norm_decomposition.congr ?_ fun π x => (fd ℂ _).mem (X π x) (w π) (φ π x)
  refine universal_preservation_under_tame dl pb hc fun Γ' ρ P hP => ?_
  have hc' := hc.pull ρ
  refine kl.h_zero_result (fun π => 2 * g (ρ.par π) + 1) hc' ((tame_pair_double_plus_one tg).comp ρ.chain_from_atTop_convergence) ?_ fun Γ'' ρ' u hu =>
    dl.and (product_valuation_one_at_phi L dl fd kl pb (hc'.pull ρ') (hP.pull ρ') hu)
      (product_valuation_zero_at_phi L dl kl pb (hc'.pull ρ') (hP.pull ρ') (kl.div (hc'.pull ρ') ((hφ.pull ρ).pull ρ')
        (kl.pow (hc'.pull ρ') (kl.shift_deriv (hc'.pull ρ') ((hX.pull ρ).pull ρ') hu)
          ((level_weight.comp ρ.chain_from_atTop_convergence).comp ρ'.chain_from_atTop_convergence))))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ _).param (P π x)
  have hg' : genus_2 ℂ (ρ.pull_2 C π x).K ≤ g (ρ.par π) := hg (ρ.par π) (ρ.pt x)
  exact ⟨t, htd.trans (by omega), ht, (frame_divisibility_independent_of_root L _ _ hu ht _ _).1 h⟩

theorem fiberwise_span_equals_frame_component (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (fd : frame_properties_hold) (kl : extended_defining_structure) (pb : quasi_module_structure)
    {J : Γ.P → Type} {φ' : ∀ π x, J π → (C π x).K} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ}
    (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hX : bounded_and_interpolates Γ C fun π x => (X π x).x) (level_weight : admissible_growth w) (left_kernel_of_one_minus_eps : uniform_measure_bound J)
    (hφ : bounded_and_interpolates_with_type Γ C J φ') :
    norm_decomposition Γ fun π x => Submodule.span ℂ (Set.range (φ' π x)) = (X π x).R (w π) 0 := by
  obtain ⟨ex, unique_teichmuller_lift, hex⟩ := hX.1
  obtain ⟨g, tg, hg⟩ := kl.base_degree_dominates_2 hc
  refine norm_decomposition.congr ?_ fun π x => span_iff_membership (φ' π x) ((X π x).R (w π) 0)
  refine dl.and (dl.h_defs_field left_kernel_of_one_minus_eps fun Γ' ρ j =>
    fiberwise_membership_in_frame_component L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (level_weight.comp ρ.chain_from_atTop_convergence) (hφ.forget_2 ρ j)) ?_
  refine kl.h_congr (fun π => w π * (2 * g π + 2 * ex π)) hc
    (level_weight.mul (((admissible_growth.const 2).mul tg).add ((admissible_growth.const 2).mul unique_teichmuller_lift))) ?_ fun Γ' ρ f hf =>
      dl.imp (fiberwise_membership_in_frame_component L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (level_weight.comp ρ.chain_from_atTop_convergence) hf)
        (kl.span (hc.pull ρ) (left_kernel_of_one_minus_eps.comp ρ.chain_from_atTop_convergence) (hφ.pull ρ) hf)
  intro π x h f hf
  exact h f (((fd ℂ _).form (X π x) (w π) f hf).trans
    (Nat.mul_le_mul_left _ (by have := hg π x; have : element_degree_as_nat ℂ (X π x).x ≤ ex π := hex π x; omega))) hf

theorem fiberwise_dimension_equality (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (fd : frame_properties_hold) (kl : extended_defining_structure) (pb : quasi_module_structure)
    {g : Γ.P → ℕ} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (h_chain_tails_3 : admissible_growth g) : norm_decomposition Γ fun π x => genus_2 ℂ (C π x).K = g π := by
  obtain ⟨gb, h_gb_property, hgb⟩ := kl.base_degree_dominates_2 hc
  refine norm_decomposition.congr ?_ fun π x => frame_dimension_equivalence L fd (g π)
  refine kl.h_fn_construction (fun π => 2 * gb π + 1) hc (tame_pair_double_plus_one h_gb_property) ?_ fun Γ' ρ X hX => ?_
  · rintro π x X ⟨φ, hi, hs⟩
    have hgen := (frame_dimension_equivalence L fd (g π)).2 ⟨X, φ, hi, hs⟩
    obtain ⟨X', hX'⟩ := frame_existence_bounded_degree L fd (K := (C π x).K)
    exact ⟨X', hX'.trans (by have := hgb π x; omega), frame_linear_independent_basis L fd X' hgen⟩
  · obtain ⟨ex, unique_teichmuller_lift, hex⟩ := hX.1
    have hc' := hc.pull ρ
    refine kl.ex (W := fun π => Fin (g (ρ.par π))) (fun π => 2 * gb (ρ.par π) + 2 * ex π) hc'
      ((((admissible_growth.const 2).mul h_gb_property).comp ρ.chain_from_atTop_convergence).add ((admissible_growth.const 2).mul unique_teichmuller_lift)) ?_ fun Γ'' ρ' φ hφ =>
        dl.and (kl.indep (hc'.pull ρ') (uniform_measure_bound.fin ((h_chain_tails_3.comp ρ.chain_from_atTop_convergence).comp ρ'.chain_from_atTop_convergence)) hφ)
          (fiberwise_span_equals_frame_component L dl fd kl pb (w := fun _ => 1) (hc'.pull ρ') (hX.pull ρ') (.const 1)
            (uniform_measure_bound.fin ((h_chain_tails_3.comp ρ.chain_from_atTop_convergence).comp ρ'.chain_from_atTop_convergence)) hφ)
    rintro π x φ ⟨hi, hs⟩
    refine ⟨φ, fun j => ?_, hi, hs⟩
    have hj : φ j ∈ (X π x).R ((1 : ℕ) : ℤ) 0 := by
      rw [← hs]
      exact Submodule.subset_span ⟨j, rfl⟩
    have := (fd ℂ _).form (X π x) 1 (φ j) hj
    have : genus_2 ℂ (ρ.pull_2 C π x).K ≤ gb (ρ.par π) := hgb (ρ.par π) (ρ.pt x)
    have : element_degree_as_nat ℂ (X π x).x ≤ ex π := hex π x
    omega

end bounded_height_framework.algebraic_independence_bounding.frame_valuation_properties
