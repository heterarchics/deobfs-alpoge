import Proofs.witt_vector_polynomial

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Defs
variable (p : ℕ) [Fact p.Prime]
def fermat_quotient_sum : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  (WittVector.teichmuller p (X 0 : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) + WittVector.teichmuller p (X 1)).coeff 1
variable {p} {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
def witt_cross_product (x y : WittVector p S) : S := x.coeff 0 ^ p * y.coeff 1 - y.coeff 0 ^ p * x.coeff 1
def witt_bilinear_form (B A : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (x y : WittVector p S) : S :=
  aeval ![x.coeff 0, y.coeff 0] B * witt_cross_product x y + x.coeff 0 ^ p * y.coeff 0 ^ p * aeval ![x.coeff 0, y.coeff 0] A
def degree_constraint (B A : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : Prop :=
  ∃ δ : ℕ, B.IsHomogeneous δ ∧ A.IsHomogeneous δ ∧ p ≤ 2 * δ + 1 ∧ 2 * δ ≤ p + 1
variable (p) in
def flat_submodule_sup {ι σ 𝒲 : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ) (D : ℕ)
    (E : ℝ) (V : 𝒲 → ℝ) : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 D ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))
end Defs

abbrev combinatorial_data_structure (r : ℕ) : Type := Fin 3 × Bool × Fin (r ^ 2) × Fin (r ^ 3 + 1) ⊕ Fin 3
abbrev move_type (r : ℕ) : Type := Fin 2 ⊕ combinatorial_data_structure r × Fin 5
namespace combinatorial_data_structure
variable {r : ℕ} (f : combinatorial_data_structure r)
def build_frame : Fin 3 := f.elim (·.1) id
def shift : Bool := f.elim (·.2.1) fun _ => false
def e : ℕ := f.elim (fun x => x.2.2.1 + 1) fun _ => 1
def k : ℕ := f.elim (fun x => x.2.2.2) fun _ => r
def masked_perturbed_ratio_flat_main_constructions : Fin 5 → ℕ := f.elim (fun _ => ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7]) fun _ => ![1, 2, r + 2, 7, 7]
def var_inr (i : Fin 5) : MvPolynomial (move_type r) ℤ := X (.inr (f, i))
def fst_3 : MvPolynomial (move_type r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)] f.build_frame
def snd : MvPolynomial (move_type r) ℤ := ![X (.inl 1), X (.inl 0), X (.inl 0)] f.build_frame
def stdBasis_x : MvPolynomial (move_type r) ℤ := if f.shift then f.var_inr 3 else 1
def top : MvPolynomial (move_type r) ℤ := if f.shift then f.var_inr 3 * f.fst_3 - f.var_inr 4 * f.snd else f.fst_3
def constraint_vector : MvPolynomial (move_type r) ℤ :=
  (f.var_inr 2 * f.top) ^ f.e - f.var_inr 0 ^ f.k * (f.var_inr 1 * (f.stdBasis_x * f.snd)) ^ f.e
def submodule_2 : Fin 6 → MvPolynomial (move_type r) ℤ := ![f.fst_3, f.snd, f.top, f.var_inr 0, f.var_inr 1, f.var_inr 2]
def weight_tuple : Fin 6 → ℕ := ![1, 1, if f.shift then 8 else 1, f.masked_perturbed_ratio_flat_main_constructions 0, f.masked_perturbed_ratio_flat_main_constructions 1, f.masked_perturbed_ratio_flat_main_constructions 2]
def lead : MvPolynomial (move_type r) ℤ := f.stdBasis_x ^ 2 * f.var_inr 2 ^ f.e * f.top ^ (f.e - 1)
def height_bound_flat_polynomial_setup : ℕ := (if f.shift then 14 else 0) + f.e * f.masked_perturbed_ratio_flat_main_constructions 2 + (f.e - 1) * f.weight_tuple 2
def weight_sum_flat_polynomial_setup (o : Fin 6 → ℝ) : ℝ := f.e * o 5 + (f.e - 1) * o 2
structure weight_constraint (o : Fin 6 → ℝ) (G : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ o s
  least : o 1 ≤ o 0 ∧ o 1 ≤ o 2 ∧ (f.shift = false → o 2 = o 0)
  rel : f.e * (o 5 + o 2) = f.k * o 3 + f.e * (o 4 + o 1)
  modified_energy_functional : G + o 3 ≤ o 2 + o 1 ∧ G + o 4 ≤ o 2 + o 1 ∧ G + o 5 ≤ o 2 + o 1 ∧ (f.shift = true → G ≤ 2 * o 1)
end combinatorial_data_structure
def masked_perturbed_ratio_flat_main_constructions (r : ℕ) : move_type r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.masked_perturbed_ratio_flat_main_constructions x.2
def flat_degree_bound (r : ℕ) : ℕ := 8 * (r + 1) ^ 3

def flat_witt_polynomial_identities : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (fermat_quotient_sum p).IsHomogeneous p ∧
  ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x y : WittVector p S),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (fermat_quotient_sum p) ∧
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 ∧ (-x).coeff 1 = -x.coeff 1
def coprimality_divisibility_property : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (B A : Fin 2 → MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (c : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), c ≠ 0 ∧
  (∀ i, degree_constraint (B i) (A i) ∧ (X 0 + X 1) ^ p ∣ X 1 ^ p * A i - B i * fermat_quotient_sum p) ∧
  B 1 * A 0 - B 0 * A 1 = C c * (X 0 + X 1) ^ p
def construction_data_structure_matrix_quadratic_forms : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ B A : Fin 2 → Fin 3 → MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
  (∀ i v, degree_constraint (B i v) (A i v)) ∧ (∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (a b : WittVector p S) i v,
    witt_bilinear_form (B i v) (A i v) (![a, b, a + b] v) (![b, a, a] v) = witt_bilinear_form (B i 0) (A i 0) a b) ∧
  ∀ a b : witt_vector_over_Zp p, IsUnit (a * b * (a + b)) → ∃ i, witt_bilinear_form (B i 0) (A i 0) a b ≠ 0
def flat_filtration_submodules : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι κ 𝒲 : Type) (w : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
  (g : Fin 6 → MvPolynomial ι ℤ) (m : Fin 6 → ℕ) (o : 𝒲 → Fin 6 → ℝ) (D T k E' : ℕ) (E : ℝ) (V : 𝒲 → ℝ)
  (Λ : MvPolynomial ι ℤ) (P : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) (use : Finset (Fin 6 → Fin (T * D + 1))), (∀ v s, 0 ≤ o v s) →
  (∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) → def_witt_coeff_power p 2 Λ * P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 D →
  def_witt_coeff_power p 2 Λ * P ∈ flat_submodule_sup p w g m o D E V ⊔ symbol_ideal_submodule p 2 D ρ → T * E ≤ E' → 3 * T * D + 12 ≤ k →
  (∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) →
  compatible_extension p 2 k ρ w (Λ ^ T) (fun ψ => ∏ s, g s ^ (ψ s : ℕ)) (fun ψ => ∑ s, (ψ s : ℕ) * m s) use E' (P ^ T)
def cone_replacement_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (f : combinatorial_data_structure r) (𝒲 : Type) (o : 𝒲 → Fin 6 → ℝ) (G : 𝒲 → ℝ)
  (B A : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), p ≠ 2 → f.e < p → degree_constraint B A → (∀ v, f.weight_constraint (o v) (G v)) →
  witt_bilinear_form B A (symbol p 2 f.fst_3) (symbol p 2 f.snd) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 3 ∧
  def_witt_coeff_power p 2 f.lead * witt_bilinear_form B A (symbol p 2 f.fst_3) (symbol p 2 f.snd) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (flat_degree_bound r) ⊓
    (flat_submodule_sup p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o (flat_degree_bound r) (f.height_bound_flat_polynomial_setup + 5 / 2 + 1 / (2 * p))
      (fun v => f.weight_sum_flat_polynomial_setup (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔ symbol_ideal_submodule p 2 (flat_degree_bound r) combinatorial_data_structure.constraint_vector)
def weight_degree_coverage : Prop := ∀ (r T k : ℕ) (f : combinatorial_data_structure r), 0 < T → 50 * T * flat_degree_bound r ≤ k →
  (∀ l, 0 < masked_perturbed_ratio_flat_main_constructions r l ∧ masked_perturbed_ratio_flat_main_constructions r l ≤ k) ∧ (∃ D, period_matrix_structure k (masked_perturbed_ratio_flat_main_constructions r) f.constraint_vector D) ∧
  period_matrix_structure k (masked_perturbed_ratio_flat_main_constructions r) (f.lead ^ T) (T * f.height_bound_flat_polynomial_setup) ∧
  (∀ s, (f.submodule_2 s).totalDegree ≤ 2 ∧ (f.submodule_2 s).IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) (f.weight_tuple s)) ∧
  ∀ ψ : Fin 6 → Fin (T * flat_degree_bound r + 1),
    period_matrix_structure k (masked_perturbed_ratio_flat_main_constructions r) (∏ s, f.submodule_2 s ^ (ψ s : ℕ)) (∑ s, (ψ s : ℕ) * f.weight_tuple s)

def homogeneity_implies_coprimality : Prop := flat_witt_polynomial_identities → coprimality_divisibility_property
def hermitian_matrix_identities : Prop := flat_witt_polynomial_identities → coprimality_divisibility_property → construction_data_structure_matrix_quadratic_forms
def height_power_bounds : Prop := flat_witt_polynomial_identities → cone_replacement_property

end bounded_height_framework.Flat.paired_orthogonality
