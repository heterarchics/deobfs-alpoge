module
public import Proofs.product_entropy_bounds
public import Proofs.valuation_algebraic_laws
public import Proofs.entropy_pushforward_measure
public import Proofs.fiber_sum_cardinality_bound
public import Proofs.sigma_measure_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measure_subadditivity_height_spectrum
open Finset NumberField IsDedekindDomain valuation_algebraic_properties_2
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem measure_subadditivity_with_event {Ω : Type} (μ : finitely_supported_weighted_measure Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (E F : Ω → Prop) :
    μ.measure_of_event E ≤ μ.measure_of_event (fun ω => E ω ∧ F ω) + μ.measure_of_event (fun ω => ¬ F ω) := by
  unfold finitely_supported_weighted_measure.measure_of_event
  rw [← sum_filter_add_sum_filter_not (μ.supp.filter E) F, filter_filter, filter_filter]
  refine add_le_add (le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)) (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, hω.2.2⟩

theorem product_measure_projection {Ω : Type} (A' B C s : Finset Ω) (hs : s ⊆ A') (hB : B.Nonempty) (hC : C.Nonempty) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A' ×ˢ B ×ˢ C)).measure_of_event (fun ω => ω.1 ∈ s) = #s / #A' := by
  have hf : ((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) = s ×ˢ (B ×ˢ C) := by
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨_, hb, hc⟩, ha⟩; exact ⟨ha, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩; exact ⟨⟨hs ha, hb, hc⟩, ha⟩
  have h0 : (#(B ×ˢ C) : ℝ) ≠ 0 := by exact_mod_cast (hB.product hC).card_pos.ne'
  have h2 : ((#((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) : ℕ) : ℝ) = #s * #(B ×ˢ C) := by
    rw [hf, card_product]; push_cast; ring
  rw [entropy_and_uniform_measure.uniform_measure_of_set]
  calc _ = (#s * #(B ×ˢ C) : ℝ) / #(A' ×ˢ B ×ˢ C) := by congr 1; convert h2 using 3; ext; simp
    _ = _ := by rw [card_product (s := A')]; push_cast; rw [mul_div_mul_right _ _ h0]

theorem cardinality_bound_via_filter {B C : Finset K} {σ : galois_descent_data_galois_descent_heights K} (R₀ : ℕ) (hB : B.Nonempty) {a : K}
    (ha : a ∉ σ.option_condition B C R₀) (h_succ_le_pow_two : a ∈ σ.A') :
    (#C : ℝ) ≤ 2 * #(C.filter fun c => R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C a c) := by
  have hb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.fiber_count_sigma_approximation_and_partition C a p.2 < R₀)) := by
    intro h; exact ha (mem_filter.2 ⟨h_succ_le_pow_two, h⟩)
  have hf : ((B ×ˢ C).filter fun p => σ.fiber_count_sigma_approximation_and_partition C a p.2 < R₀) = B ×ˢ C.filter fun c => σ.fiber_count_sigma_approximation_and_partition C a c < R₀ := by
    ext ⟨b, c⟩
    simp only [mem_filter, mem_product]
    tauto
  rw [hf, card_product] at hb
  have hsplit := card_filter_add_card_filter_not (s := C) (fun c => σ.fiber_count_sigma_approximation_and_partition C a c < R₀)
  have hpos := hB.card_pos
  have : #(C.filter fun c => σ.fiber_count_sigma_approximation_and_partition C a c < R₀) * 2 < #C := by
    by_contra hc; push Not at hc
    exact hb (by nlinarith)
  have heq : (C.filter fun c => ¬ σ.fiber_count_sigma_approximation_and_partition C a c < R₀) = C.filter fun c => R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C a c := by
    ext c; simp
  rw [heq] at hsplit
  have : #C ≤ 2 * #(C.filter fun c => R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C a c) := by omega
  exact_mod_cast this

theorem height_spectrum_bound_measure_subadditivity_height_spectrum {ε κ : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : galois_descent_data_galois_descent_heights K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.bad_partition_condition P A B C ε κ R₀)
    (q : HeightOneSpectrum (𝓞 K)) (k : ℤ)
    (h1 : κ < ((σ.C_measure_equals B C).indicator_embed fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)).measure_of_event
      fun p => p.1.1 - p.2.1 ∉ valuation_add_subgroup_valuation_algebraic_properties_2 q k) :
    κ / 4 ≤ ((σ.C_measure_equals B C).indicator_embed fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)).measure_of_event
      fun x => x.1.1 - x.2.1 ∉ valuation_add_subgroup_valuation_algebraic_properties_2 q k ∧ R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C x.1.1 x.1.2.2 := by
  have hμ := sigma_measure_properties.sigma_pair_has_property hst.1.2.1 hB hC
  set ν := (σ.C_measure_equals B C).indicator_embed fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1) with hν
  have remaining_component_2 := sigma_measure_properties.measure_nonneg_on_pair (σ.C_measure_equals B C) hμ fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)
  let good : K → Prop := fun a => a ∈ σ.A' ∧ a ∉ σ.option_condition B C R₀
  have hg0 := fiber_sum_cardinality.cardinality_bound_via_good_filter σ.A' B C (fun p : K × K => (p.1 + p.2, reduce_element P σ.n p.1))
    (fun a (_ : K) a' (_ : K) => a - a' ∉ valuation_add_subgroup_valuation_algebraic_properties_2 q k) (fun a c => R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C a c) good
    (fun a ha => by
      have h := cardinality_bound_via_filter R₀ hB ha.2 ha.1
      convert h using 4
      ext; simp)
  have hg : ν.measure_of_event (fun x => x.1.1 - x.2.1 ∉ valuation_add_subgroup_valuation_algebraic_properties_2 q k ∧ good x.1.1) ≤
      2 * ν.measure_of_event (fun x => x.1.1 - x.2.1 ∉ valuation_add_subgroup_valuation_algebraic_properties_2 q k ∧ R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C x.1.1 x.1.2.2) := hg0
  have hsplit := measure_subadditivity_with_event ν remaining_component_2 (fun x => x.1.1 - x.2.1 ∉ valuation_add_subgroup_valuation_algebraic_properties_2 q k) (fun x => good x.1.1)
  have ht_result : ν.measure_of_event (fun x => ¬ good x.1.1) ≤ #(σ.option_condition B C R₀) / #σ.A' := by
    rw [hν, entropy_and_uniform_measure.map_measure_fst_probability (σ.C_measure_equals B C) _ hμ (fun ω => ¬ good ω.1)]
    rw [← product_measure_projection σ.A' B C (σ.option_condition B C R₀) (filter_subset _ _) hB hC]
    refine sigma_measure_properties.measure_monotone_on_support _ hμ.1 fun ω hω h => ?_
    have h_omega_ge_half : ω.1 ∈ σ.A' := by simpa [galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, mem_product] using (mem_product.1 hω).1
    by_contra hb
    exact h ⟨h_omega_ge_half, hb⟩
  have hA : (0 : ℝ) < #σ.A' := by exact_mod_cast hst.1.2.1.card_pos
  have hlt : (#(σ.option_condition B C R₀) : ℝ) / #σ.A' < κ / 2 := by
    rw [div_lt_iff₀ hA]; exact hst.2.2.1
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measure_subadditivity_height_spectrum
