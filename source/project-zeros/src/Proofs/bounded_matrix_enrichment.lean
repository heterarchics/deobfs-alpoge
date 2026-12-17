module
public import Proofs.weighted_sum_sieve_data
public import Proofs.field_energy_height_bound
public import Proofs.field_enrichment_weight_exchange
public import Proofs.rat_integral_functional
public import Proofs.norm_transfer_embedding
import Proofs.zmod_outer_measure
import Proofs.measure_convolution_sieve

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace bounded_matrix_enrichment

theorem outer_measure_subadditivity_bounded_matrix_enrichment {A B C : product_finite_type → Prop} {a c : ℝ} (h : ∀ o, A o → B o ∨ C o) (hB : probability_x B ≤ a)
    (hC : probability_x C ≤ c) : probability_x A ≤ a + c :=
  (additive_combinatorics_sieve.monotone_additive_combinatorics_sieve_4 h).trans ((additive_combinatorics_sieve.uniform_zmod_outer_measure.outer_measure_union_le_add B C).trans (add_le_add hB hC))

theorem integer_entry_bounded_lift (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upper_unipotent_matrix_field_valuation_galois ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩
  · exact ⟨-c, by simp [upper_unipotent_matrix_field_valuation_galois], by simp⟩
  · exact ⟨0, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩
  · exact ⟨1, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩

theorem house_of_integer_bounded_matrix_enrichment (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def mk_bounded_matrix (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (cN : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k)
    (hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.finite_step_range_condition (D.z v)) (hk : 1 ≤ k) :
    w.matrix_family_structure k where
  tomatrix_step_function_data_structure := D
  parameterized_level_map v := upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := integer_entry_bounded_lift (L := L) (cN v) i l
    rw [hx, house_of_integer_bounded_matrix_enrichment]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

theorem core_map_invariance (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    norm_from_origin (fibonacci_map_zmod_p (P : ℕ) C Z r) = norm_from_origin (limit_of_frobenius_twists (P : ℕ) (C.map (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)))
      (fun s => (w.core P).core_morphism_map (Z (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) s))) (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) r)) := by
  rw [← ((w.core P).embedding_preserves_gram_and_norm (fibonacci_map_zmod_p (P : ℕ) C Z r) 0).2]
  unfold fibonacci_map_zmod_p Core.core_morphism_map
  rw [commorphism_preserves_weighted_sum]

open Classical in
theorem mem_characterization_bounded_matrix_enrichment {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L}
    {α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)} (h : α ∈ field_enrichment_set A₀ j approximation_step_frobenius_approximation_convergence) :
    (∃ γ ∈ A₀, α.1 = some γ) ∨ (α.1 = some (.inr j) ∧ α.2 ≠ approximation_step_frobenius_approximation_convergence) := by
  unfold field_enrichment_set at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.1 (Finset.mem_product.1 h).1
    exact Or.inl ⟨γ, hγ, he.symm⟩
  · obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨rfl, (Finset.mem_filter.1 hτ₂).2⟩

theorem none_not_mem {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁)
    (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) : ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) ∉ field_enrichment_set A₀ j approximation_step_frobenius_approximation_convergence := fun h => by
  rcases mem_characterization_bounded_matrix_enrichment h with ⟨γ, -, he⟩ | ⟨he, -⟩ <;> simp at he

theorem inr_j_not_mem {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁}
    (h_is_integral_2 : .inr j ∉ A₀) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) :
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) ∉ field_enrichment_set A₀ j approximation_step_frobenius_approximation_convergence := fun h => by
  rcases mem_characterization_bounded_matrix_enrichment h with ⟨γ, hγ, he⟩ | ⟨-, hl⟩
  · exact h_is_integral_2 (Option.some_injective _ he ▸ hγ)
  · exact hl rfl

end bounded_matrix_enrichment

end additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
