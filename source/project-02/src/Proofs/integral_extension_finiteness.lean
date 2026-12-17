import Proofs.hahn_series_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A B : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ}

theorem proper_flat_cover_structure.f_is_additive (product_gaussian_measure : subalgebra_genus_properties) (hA : order_gap_property A γ) (hB : proper_flat_cover_structure A B) :
    A ≤ B ∧ IsIntegrallyClosed B ∧ ∃ γ', order_gap_property B γ' := by
  obtain ⟨B', γ', h₁, h₂, h₃, h₄, -⟩ := (product_gaussian_measure.2 A γ hA).2.2.2
  obtain rfl : B' = B := SetLike.ext fun y => (h₁ y).trans (hB y).symm
  exact ⟨h₂, h₄, γ', h₃⟩

theorem monic_discriminant_and_inclusion.monic_factorization_in_integral_extension (dl : monic_discriminant_and_inclusion) {γ' : ℕ} (hA : order_gap_property A γ) (hB : order_gap_property B γ') (i : A ≤ B)
    (hk : 0 < k)
    {φ f : A} (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) {D : ℂ[X]} (hD : D.Monic) (hd : discriminant_divisibility_discriminant_fiber_algebra k φ D) :
    ∃ D' η : ℂ[X], D'.Monic ∧ discriminant_divisibility_discriminant_fiber_algebra k (Subalgebra.inclusion i φ) D' ∧ η.Monic ∧ D = D' * η ^ 2 ∧
      γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨D', ⟨h₁, h₂⟩, -⟩ := (dl B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).1
  obtain ⟨η, h⟩ := (dl A γ k φ f hA hk hφ hf).2.2.2 B γ' i D D' hB hD h₁ hd h₂
  exact ⟨D', η, h₁, h₂, h⟩

theorem finite_integral_extension (product_gaussian_measure : subalgebra_genus_properties) (fl : discriminant_and_separability) (dl : monic_discriminant_and_inclusion) (hA : order_gap_property A γ) (hB : proper_flat_cover_structure A B) :
    (vanishing_hom_set A B).Finite := by
  obtain ⟨i, -, γ', hB'⟩ := hB.f_is_additive product_gaussian_measure hA
  obtain ⟨φ, hφA, hφ⟩ := (product_gaussian_measure.2 A γ hA).1 (2 * γ + 1) (by omega)
  obtain ⟨f, hfA, hf⟩ := (product_gaussian_measure.2 A γ hA).1 (2 * γ + 1 + 1) (by omega)
  have hk : 0 < 2 * γ + 1 := by omega
  obtain ⟨D, ⟨hD, hd⟩, -⟩ := (dl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).1
  obtain ⟨-, η, -, -, hη, -, -, h⟩ := dl.monic_factorization_in_integral_extension hA hB' i hk (φ := ⟨φ, hφA⟩) (f := ⟨f, hfA⟩) hφ hf hD hd
  refine ((η.finite_setOfPred_isRoot hη.ne_zero).biUnion fun T _ =>
    (fl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).2.2.1 T).subset fun x hx => ?_
  refine mem_biUnion (x := x ⟨φ, hφA⟩) ?_ rfl
  have h0 := hx (aeval (⟨φ, hφA⟩ : A) η) fun z hz => by rw [aeval_coe_eq]; exact h z hz
  rwa [alg_hom_aeval_eval_discriminant_fiber_algebra] at h0

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
