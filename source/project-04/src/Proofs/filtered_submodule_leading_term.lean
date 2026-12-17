import Proofs.derivations_tau_algebraicity
import Proofs.leading_term_properties

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.filtered_submodule_leading_term_transcendence
open MvPowerSeries Set

section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {τ : F →ₐ[k] MvPowerSeries σ F}

theorem coeff_map_membership {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : linear_combination_tau τ u c ∈ poly_degree_bound_structure τ U := by
  refine ⟨Fintype.card ι, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact h _
  · exact ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * map (algebraMap F K) (τ (c i))).symm

theorem power_series_product_module {U U' : Submodule k K} {s s' : MvPowerSeries σ K} (h : s ∈ poly_degree_bound_structure τ (U : Set K)) (h' : s' ∈ poly_degree_bound_structure τ (U' : Set K)) :
    s * s' ∈ poly_degree_bound_structure τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨n', u', c', hu', rfl⟩ := h'
  have e : linear_combination_tau τ u c * linear_combination_tau τ u' c' = linear_combination_tau τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [linear_combination_tau, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact coeff_map_membership _ _ fun p => Submodule.mul_mem_mul (hu ⟨_, rfl⟩) (hu' ⟨_, rfl⟩)

theorem one_in_unit_filtered_set : (1 : MvPowerSeries σ K) ∈ poly_degree_bound_structure τ ((1 : Submodule k K) : Set K) := by
  have e : (1 : MvPowerSeries σ K) = linear_combination_tau τ (fun _ : Unit => (1 : K)) fun _ => 1 := by simp [linear_combination_tau]
  rw [e]
  exact coeff_map_membership _ _ fun _ => Submodule.one_le.1 le_rfl

theorem finite_product_in_power_filtered_set {ι : Type} (T : Finset ι) {U : Submodule k K} {s : ι → MvPowerSeries σ K} (h : ∀ i, s i ∈ poly_degree_bound_structure τ (U : Set K)) :
    ∏ i ∈ T, s i ∈ poly_degree_bound_structure τ ((U ^ T.card :) : Set K) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, pow_zero]; exact one_in_unit_filtered_set
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']; exact power_series_product_module (h a) ih

theorem derivation_coefficient_formula_filtered_submodule_leading_term_transcendence [Fintype σ] [DecidableEq σ] {t : σ → F} {D : σ → Derivation k F F} (T : has_derivations_and_tau t D τ) {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) (i : σ) (α : σ →₀ ℕ) :
    coeff α (linear_combination_tau τ u fun j => D i (c j)) = (α i + 1) * coeff (α + Finsupp.single i 1) (linear_combination_tau τ u c) := by
  simp only [linear_combination_tau, map_sum, coeff_C_mul, coeff_map, T.shift_deriv, Finset.mul_sum, map_mul, map_add, map_natCast, map_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end

theorem product_sum {K ι : Type} [Field K] {q : ℕ} (T : Finset ι) {s : ι → MvPowerSeries (Fin q) K} {γ : ι → Fin q →₀ ℕ} (h : ∀ i, is_leading_term_filtered_submodule_leading_term_transcendence (s i) (γ i)) :
    is_leading_term_filtered_submodule_leading_term_transcendence (∏ i ∈ T, s i) (∑ i ∈ T, γ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one_leading_term
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (h a).mul ih

theorem instance_filtered_submodule_leading_term_transcendence : derivation_approximation_framework.spectral_character_approximation := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U T _
  haveI := char_zero_extension k K
  have low : IsLowerSet (minimal_support_exponents τ (U : Set K)) := by
    refine quadratic_integral_bound ?_
    rintro γ i ⟨_, ⟨n, u, c, hu, rfl⟩, h⟩
    exact ⟨_, ⟨n, u, fun j => D i (c j), hu, rfl⟩, is_leading_term_filtered_submodule_leading_term_transcendence.shift_deriv h (derivation_coefficient_formula_filtered_submodule_leading_term_transcendence T u c i)⟩
  refine ⟨low, fun s hs h0 => ?_, fun B N hB hN => ?_⟩
  · obtain ⟨γ, h⟩ := exists_leading_term h0
    exact ⟨γ, ⟨s, hs, h⟩, h.order⟩
  have embed_single_coord : ∀ i, ∃ s ∈ poly_degree_bound_structure τ (U : Set K), is_leading_term_filtered_submodule_leading_term_transcendence s (Finsupp.single i N) := by
    intro i
    obtain ⟨γ, hγ, l⟩ := pigeonhole_large_coordinate hB hN i
    exact low (Finsupp.single_le_iff.2 l) hγ
  choose s hs hl using embed_single_coord
  have L := product_sum Finset.univ hl
  have S := finite_product_in_power_filtered_set Finset.univ hs
  rw [Finset.card_univ, Fintype.card_fin] at S
  obtain ⟨ω, hω, hw⟩ := degLex_separated_by_positive_weight (∑ i : Fin q, Finsupp.single i N)
  refine ⟨Fin q, inferInstance, inferInstance, t, D, τ, ω, _, T, fun i => ⟨hω i, ?_⟩, _, S, L.1, fun γ' kernel_nonzero h => hw γ' ?_⟩
  · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  · exact lt_of_le_of_ne (L.2 γ' h) fun e => kernel_nonzero (toDegLex.injective e).symm

end derivation_approximation_framework.filtered_submodule_leading_term_transcendence
