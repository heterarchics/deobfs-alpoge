module
public import Proofs.finite_measure_entropy
public import Proofs.valuation_algebraic_laws

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.valuation_basis_relations
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K)

theorem valuation_order_comparison_valuation_basis_relations {n n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n ≤ n') {a a' : K}
    (h : reduce_element P n' a = reduce_element P n' a') : reduce_element P n a = reduce_element P n a' := by
  funext q
  by_cases hq : q ∈ P
  · rw [valuation_algebraic_properties_2.neighborhood_eq_iff q n a a' hq]
    have h' := congrFun h q
    rw [valuation_algebraic_properties_2.neighborhood_eq_iff q n' a a' hq] at h'
    exact valuation_algebraic_properties_2.valuation_subgroup_antitone q (hn q) h'
  · simp [reduce_element, hq]

theorem sigma_subset_preserves_relation (σ : galois_descent_data_galois_descent_heights K) (hσ : σ.valid_basis_conditions P A C) {A'' : Finset K} (hA : A'' ⊆ σ.A') (kernel_nonzero : A''.Nonempty)
    {n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n') :
    (⟨A'', n', σ.lam, σ.mu, σ.F⟩ : galois_descent_data_galois_descent_heights K).valid_basis_conditions P A C := by
  obtain ⟨hsub, _, hF, hF₂, h_iterated_bounds⟩ := hσ
  refine ⟨hA.trans hsub, kernel_nonzero, fun a ha a' ha' c hc c' hc' => hF a (hA ha) a' (hA ha') c hc c' hc',
    fun a ha a' ha' c hc c' hc' => hF₂ a (hA ha) a' (hA ha') c hc c' hc', fun a ha a' ha' c hc h => ?_⟩
  exact h_iterated_bounds a (hA ha) a' (hA ha') c hc (valuation_order_comparison_valuation_basis_relations P hn h)

theorem sigma_n_increment_relation (σ : galois_descent_data_galois_descent_heights K) (hσ : σ.valid_basis_conditions P A C) (q : HeightOneSpectrum (𝓞 K)) (τ₂ : galois_descent_data_galois_descent_heights K)
    (h₂ : τ₂.A' = ∅) (hn₂ : σ.n ≤ τ₂.n) (hl₂ : τ₂.lam ≤ σ.lam) (hm₂ : τ₂.mu ≤ σ.mu) (hF₂ : τ₂.F ≤ σ.F) :
    galois_descent_data_galois_descent_heights.matrix_reduction_relation P A C σ ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ τ₂ := by
  have hle : σ.n ≤ Function.update σ.n q (σ.n q + 1) := by
    intro q'
    by_cases hq : q' = q
    · subst hq
      simp
    · simp [Function.update_of_ne hq]
  refine ⟨sigma_subset_preserves_relation P A C σ hσ subset_rfl hσ.2.1 hle, Or.inl h₂, by simp [h₂], by simp [h₂], ?_⟩
  intro τ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨hle, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨hn₂, hl₂, hm₂, hF₂⟩

theorem sigma_partition_relation (σ : galois_descent_data_galois_descent_heights K) (hσ : σ.valid_basis_conditions P A C) {A₁ : Finset K} (hA : A₁ ⊆ σ.A') (kernel_nonzero : A₁.Nonempty)
    {n₁ : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n₁) :
    galois_descent_data_galois_descent_heights.matrix_reduction_relation P A C σ ⟨A₁, n₁, σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩ := by
  refine ⟨sigma_subset_preserves_relation P A C σ hσ hA kernel_nonzero hn, ?_, disjoint_sdiff, union_sdiff_of_subset hA, ?_⟩
  · rcases (σ.A' \ A₁).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (sigma_subset_preserves_relation P A C σ hσ sdiff_subset h le_rfl)
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨hn, le_rfl, le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.valuation_basis_relations
