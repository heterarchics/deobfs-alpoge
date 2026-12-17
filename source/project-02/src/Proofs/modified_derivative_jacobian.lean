module
public import Proofs.diophantine_auxiliary_estimate
public import Proofs.hilbert_nullstellensatz_extension
public import Proofs.dual_derivations_transcendence_2
public import Proofs.noether_schwartz_fiber

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.adelic_transcendence_setup (weighted_norm_adelic_transcendence_setup)
open Fintype (card)

structure structure_submodule_embedding_data (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace structure_submodule_embedding_data
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def has_nat_size (g : ℕ) : Prop := card γ ≤ g ∧ bounded_univariate_poly_of_mv g 𝒮.W ∧ bounded_univariate_poly_of_mv g 𝒮.B ∧ (∀ l, bounded_univariate_poly_of_mv g (𝒮.A l)) ∧
  ∀ i, bounded_height_number_field_structure g (ρ i)

def mv_polynomial_var_image (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S := poly_eval_via_split_hom c t ϑ (𝒮.A l) / poly_eval_via_split_hom c t ϑ 𝒮.B

def analytic_extension_into_cone (t : Fin s → S) (ϑ : S) : Prop := poly_eval_via_split_hom c t ϑ 𝒮.W = 0 ∧ poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧
  ∀ l, 𝒮.mv_polynomial_var_image c t ϑ l ≠ 0

def ratio_mod_p (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * poly_eval_via_split_hom c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - poly_eval_via_split_hom c t ϑ (Polynomial.derivative f) * d 𝒮.W / poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W)

def mv_polynomial_log_derivative (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.ratio_mod_p c t ϑ z (𝒮.A l) / poly_eval_via_split_hom c t ϑ (𝒮.A l) - 𝒮.ratio_mod_p c t ϑ z 𝒮.B / poly_eval_via_split_hom c t ϑ 𝒮.B

def reindexed_matrix_det (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

def good_hypotheses (e : Fin s ↪ σ) : Prop := ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
  𝒮.analytic_extension_into_cone (algebraMap S S' ∘ c) t ϑ → (∀ i, aeval (𝒮.mv_polynomial_var_image (algebraMap S S' ∘ c) t ϑ) (ρ i) = 0) ∧
    ∀ j, 𝒮.mv_polynomial_var_image (algebraMap S S' ∘ c) t ϑ (.inl (e j)) = t j

def pderivative_vanishing_condition (t : Fin s → S) (ϑ : S) (z : γ → S) : Prop := ∀ i, ∑ l, aeval (𝒮.mv_polynomial_var_image c t ϑ) (pderiv l (ρ i)) *
  (𝒮.mv_polynomial_var_image c t ϑ l * 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim z 0) l) = 0

def basis_decomposition_data (t : Fin s → S) (ϑ : S) (z : Fin r' → γ → S) : Prop := ∀ v : σ → S, ∃ (y : Fin s → S) (y' : Fin r' → S),
  ∀ i, v i = 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i)

def integral_dependence_condition (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (h_total_degree_bound_4 : S) :
    Prop := (∀ b I l k, (q b I l k).totalDegree ≤ n) ∧ 𝒮.analytic_extension_into_cone c t₀ h_total_degree_bound_4 ∧ 𝒮.basis_decomposition_data c t₀ h_total_degree_bound_4 z ∧
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap S S' ∘ c
    𝒮.analytic_extension_into_cone c' t ϑ → ∀ b, 𝒮.pderivative_vanishing_condition ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.reindexed_matrix_det c' t ϑ I ≠ 0 →
      let v := 𝒮.mv_polynomial_log_derivative c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
      (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
        ∑ k, aeval (fun I' => 𝒮.reindexed_matrix_det c' t ϑ I' / 𝒮.reindexed_matrix_det c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end structure_submodule_embedding_data

variable (a : ℕ) (G : ℕ → ℕ)

def restrict_degree_bounds : Prop := ∀ (g s : ℕ) (κ K ι : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] [Finite ι]
  (t : Option (Fin s) → K) (W den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ)
  (f : Option ι → K), s ≤ a → W ≠ 0 → W.totalDegree ≤ g → aeval t W = 0 → den.totalDegree ≤ g → aeval t den ≠ 0 →
  (∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) → AlgebraicIndependent κ (t ∘ some) →
  IsIntegral (Algebra.adjoin κ (Set.range (f ∘ some))) (f none) → ∃ q : Polynomial (MvPolynomial ι κ), q.Monic ∧
    q.natDegree ≤ G g ∧ (∀ k, (q.coeff k).totalDegree ≤ G g) ∧ q.eval₂ (aeval (f ∘ some)).toRingHom (f none) = 0

def existence_of_integral_dependence_data : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (s r g : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ (e : Fin s ↪ σ) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), card σ + r ≤ a →
  𝒮.has_nat_size ρ g → 𝒮.good_hypotheses ρ c e → 𝒮.analytic_extension_into_cone c t ϑ → AlgebraicIndependent ℚ (𝒮.mv_polynomial_var_image c t ϑ ∘ .inl) →
    ∃ (z : Fin (card σ) → γ → Ω), ∃ q t₀ h_total_degree_bound_4, 𝒮.integral_dependence_condition ρ c (G g) z q t₀ h_total_degree_bound_4

def parameterization_transfer : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r n g : ℕ)
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ, s ≤ card σ → (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.has_nat_size ρ g →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ G g ∧ (∀ i, bounded_height_number_field_structure (G g) (Y i)) ∧
    ∀ (S : Type) [Field S] [CharZero S] (c : γ → S),
      (∀ (z : Fin (card σ) → γ → S) q t₀ h_total_degree_bound_4, 𝒮.integral_dependence_condition ρ c n z q t₀ h_total_degree_bound_4 → option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz Y c) ∧
      ∀ y : ι → S, (∀ i, aeval (Sum.elim c y) (Y i) = 0) → ∃ (z : Fin (card σ) → γ → S), ∃ q t₀ h_total_degree_bound_4,
        𝒮.integral_dependence_condition ρ c n z q t₀ h_total_degree_bound_4 ∧ (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)

def definability_of_solution_set : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ
  (e : Fin s ↪ σ), card σ + r ≤ a → 𝒮.has_nat_size ρ g → ∃ (κ : Type) (_ : Fintype κ) (V : κ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ),
    (∀ i, bounded_height_number_field_structure (G g) (V i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (x : σ → S) (c : γ → S) (ϑ : S),
      (∃ y, ∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (V i) = 0) ↔
        𝒮.good_hypotheses ρ c e ∧ 𝒮.analytic_extension_into_cone c (x ∘ e) ϑ ∧ 𝒮.mv_polynomial_var_image c (x ∘ e) ϑ ∘ .inl = x

def height_bound_for_integer_solutions : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E]
  (s r n N : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ h_total_degree_bound_4,
  𝒮.integral_dependence_condition ρ (algebraMap ℚ E ∘ c) n z q t₀ h_total_degree_bound_4 → Module.finrank ℚ E ≤ N → y.card ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
    ∃ (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ), 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ (N + 2) ^ 6 * h ∧
      (∀ b k, ht (z' b k : ℚ) ≤ (N + 2) ^ 6 * h) ∧ 𝒮.basis_decomposition_data (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_4 (fun b k => (z' b k : E)) ∧
      ∀ (t : Fin s → ℚ) (ϑ : ℚ), 𝒮.analytic_extension_into_cone c t ϑ → ∀ b, 𝒮.pderivative_vanishing_condition ρ c t ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.reindexed_matrix_det c t ϑ I ≠ 0 → (∀ I', weighted_norm_adelic_transcendence_setup w (𝒮.reindexed_matrix_det c t ϑ I') ≤ weighted_norm_adelic_transcendence_setup w (𝒮.reindexed_matrix_det c t ϑ I)) →
        (∀ j, 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          weighted_norm_adelic_transcendence_setup w (m₀ * 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (fun k => z' b k) v) l) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def main_height_dichotomy : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (g : ℕ) (x : σ ⊕ Fin r → ℚ) V A
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a → (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.has_nat_size g → 𝓛.solution_point_data x V A →
  let t := fun i => x (.inl (𝓛.e i))
  height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * 𝓛.log_height_with_one) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : structure_submodule_embedding_data γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ),
    𝒮.has_nat_size ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * 𝓛.log_height_with_one) ∧ 𝒮.good_hypotheses ρ c 𝓛.e ∧ 𝒮.analytic_extension_into_cone c t ϑ ∧ 𝒮.mv_polynomial_var_image c t ϑ = x ∧
    bounded_rational_expression (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin 𝓛.s → E) (h_total_degree_bound_4 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.analytic_extension_into_cone (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_4 →
      𝒮.basis_decomposition_data (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_4 (fun b k => (z b k : E)) →
        height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * (𝓛.log_height_with_one + |h|)) t ∨ 𝒮.basis_decomposition_data c t ϑ fun b k => (z b k : ℚ)

def goal_from_growth_number_field_approximation_and_witt_vectors_2 : Prop := option_elimination_reduction.noether_lemma_statement → has_nat_size.monic_polynomial_from_mvp →
  ∀ a G G', matrix_reduction_step a G G' → restrict_degree_bounds a G'
def goal_from_growth_number_field_approximation_and_witt_vectors_3 : Prop := derivation_logarithmic_matrix.valuation_subring_separation_derivation_logarithmic_matrix → derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 →
  ∀ a G G', matrix_reduction_step a G G' → restrict_degree_bounds a G → existence_of_integral_dependence_data a G'
def goal_transfer_and_definability : Prop := ∀ a G G', matrix_reduction_step a G G' → parameterization_transfer a G' ∧ definability_of_solution_set a G'
def schanuel_height_main : Prop := height_bound_framework_2.recursive_height_bound_chain.extension_field_existence → ∀ a G G', matrix_reduction_step a G G' → height_bound_from_witness G →
  jacobian_determinant_valuation_bounds a G → existence_monic_witness a G → resultant_height_bounds_2 G → main_height_dichotomy a G'
def number_field_height_bound : Prop := option_elimination_reduction.transcendence_height_bounds → option_elimination_reduction.diophantine_vanishing → height_bound_for_integer_solutions → ∀ a G G', matrix_reduction_step a G G' →
  main_height_dichotomy a G → existence_of_integral_dependence_data a G → parameterization_transfer a G → definability_of_solution_set a G →
  iterate_growth_bounds_3 a G' fun g => 2 ^ G' g

end bounded_height_framework.V.four_distinct_indices
