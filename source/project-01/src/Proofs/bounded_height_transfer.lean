module
public import Proofs.hilbert_nullstellensatz_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.graded_valuation_witt_vectors bounded_height_framework_2.V.integral_over_ideal
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence)
open bounded_height_framework_2.V.height_bound_framework_2 (local_chart_data_spectral_sl2_analytic)
open bounded_height_framework_2.height_bound_implications.Core (cone_data_transcendence_cone_existence)
open Fintype (card)

def algebraic_independence_extension_auxiliary_vanishing_and_main_results_2 : Prop := extension_field_existence → ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : pointed_stalk_hom K F), local_chart_data_spectral_sl2_analytic z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧ (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧ AlgebraicIndependent F (x' ∘ e)

def nonvanishing_polynomial_degree_bound : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ] (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), bounded_height_number_field_conditions g q → subst c q ≠ 0 → aeval t (subst c q) = 0 →
    height_bound_exists_diophantine_approximation_framework_2 g ((g + 1) * (1 + ∑ k, ht (c k))) t

def bounded_height_transfer_property (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K) (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → bounded_height_number_field_conditions g θ → bounded_univariate_poly_of_mv g W →
  bounded_univariate_poly_of_mv g B → (∀ l, bounded_univariate_poly_of_mv g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) → (∀ l, x l ≠ 0) →
  (∀ f, bounded_height_number_field_conditions g (num f) ∧ bounded_height_number_field_conditions g (den f) ∧ ring_hom_from_pq (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    ring_hom_from_pq (algebraMap F K ∘ c) x (den f) ≠ 0) →
  poly_eval_via_split_hom (algebraMap F K ∘ c) (x ∘ e) (ring_hom_from_pq (algebraMap F K ∘ c) x θ) W = 0 →
  separable_polynomial_condition (algebraMap F K ∘ c) (x ∘ e) (ring_hom_from_pq (algebraMap F K ∘ c) x θ) W →
  poly_eval_via_split_hom (algebraMap F K ∘ c) (x ∘ e) (ring_hom_from_pq (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, poly_eval_via_split_hom (algebraMap F K ∘ c) (x ∘ e) (ring_hom_from_pq (algebraMap F K ∘ c) x θ) B * x l =
    poly_eval_via_split_hom (algebraMap F K ∘ c) (x ∘ e) (ring_hom_from_pq (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : cone_data_transcendence_cone_existence γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      good_hypotheses (G^[4] g) 𝓜 (kernel_eval_hom c) ∧ 𝓜.W = W ∧
      frame_structure_ideal_saturation_main_theorems 𝓜 (algebraMap F K ∘ c) (x ∘ e) (ring_hom_from_pq (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (kernel_eval_hom c) c'' →
        frame_structure_ideal_saturation_main_theorems 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (ring_hom_from_pq c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * ring_hom_from_pq c'' (v' ∘ co) (den f) = ring_hom_from_pq c'' (v' ∘ co) (num f)) ∧
          ∀ h, ring_hom_from_pq (algebraMap F K ∘ c) x h = 0 → ring_hom_from_pq c'' (v' ∘ co) h = 0

def main_conjecture_statement_auxiliary_vanishing_and_main_results : Prop := ideal_preservation_property → valuation_transfer_property_polynomial_eliminability → ∀ a G, dominates_tower a G → resultant_height_bounds_3 G → bounded_height_transfer_property G

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
