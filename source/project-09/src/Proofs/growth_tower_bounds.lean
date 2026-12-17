import Proofs.auxiliary_polynomial_height

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings

def grow_function (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
def iterate_grow (e : ℕ → ℕ) (n j : ℕ) : ℕ := (grow_function e)^[j] n
def sup_over_iterates (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun j => B (iterate_grow e n j) d
def tower_exp_bound_height_bound_growth_functions (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
def shifted_poly_bound_height_bound_growth_functions (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
def power_tower_base (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
def power_tower_exp (q m : ℕ) : ℕ := (power_tower_base q m + 1) ^ (2 * q)
def ratio_mod_p (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * tower_exp_bound_height_bound_growth_functions (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) (shifted_poly_bound_height_bound_growth_functions n)) + shifted_poly_bound_height_bound_growth_functions n + 1 + 8 * (n + 1) ^ 3 +
    power_tower_exp 3 (n + 2) * (n + 1)
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := sup_over_iterates e B (shifted_poly_bound_height_bound_growth_functions n) d

end bounded_height_framework.decomposition_data_divisor_weight_renamings

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open NumberField Height MvPolynomial Module elimination_height_bounds

open Classical in
def weighted_minor_determinant {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t, if I t ∈ Λ then x (J t) / x (I t) else 1

def main_height_bound_statement_height_bound_growth_functions_2 (zero_and_unit_vectors : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L] [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), zero_and_unit_vectors ∨ Λ = ∅ → Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, choice_admissibility β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ choice_admissibility (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
          weighted_minor_determinant Λ x v p.1.1 p.1.2) ≤
          ∑ s, log_height_by_label β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, log_height_by_label β x b + defect_sum_over_finite_places β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def empty_set_weighted_determinant : Prop := ∀ e C, growth_valuation_discriminant_bounds e C → main_height_bound_statement_height_bound_growth_functions_2 False Set.univ e C C

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

structure galois_descent_data_galois_descent_heights (β : τ → Bool) (x : τ → F) (n : ℕ) where
  D : Finset τ
  R : τ → MvPolynomial τ ℤ
  small : ∀ l ∈ D, choice_admissibility β n (R l)
  zero : ∀ l ∈ D, aeval x (R l) = 0
  jacobian : (Matrix.of fun i j : D => aeval x (pderiv j.1 (R i.1))).det ≠ 0
  base : ∀ l ∈ D, β l = true → ∀ l' ∈ (R l).vars, β l' = true

def galois_descent_data_galois_descent_heights.Dual {β : τ → Bool} {x : τ → F} {n : ℕ} (S : galois_descent_data_galois_descent_heights β x n) (v : τ → τ → F) : Prop :=
  ∀ s ∉ S.D, (∀ t ∉ S.D, v s t = if s = t then 1 else 0) ∧ ∀ i ∈ S.D, ∑ l, v s l * aeval x (pderiv l (S.R i)) = 0
end State

def dual_exists : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n : ℕ)
  (S : galois_descent_data_galois_descent_heights β x n), ∃ v, S.Dual v

def dual_support_property : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n : ℕ)
  (S : galois_descent_data_galois_descent_heights β x n) (v : τ → τ → F), S.Dual v → (∀ s ∉ S.D, β s = false → ∀ l, β l = true → v s l = 0) ∧
    ∀ l, β l = false → x l = ∑ s ∈ Finset.univ.filter (fun s => s ∉ S.D ∧ β s = false), x s * v s l

def auxiliary_system_extend : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n n' : ℕ)
  (S : galois_descent_data_galois_descent_heights β x n) (v : τ → τ → F) (H : MvPolynomial τ ℤ) (s : τ), S.Dual v → n ≤ n' → choice_admissibility β n' H → aeval x H = 0 →
    s ∉ S.D → ∑ l, v s l * aeval x (pderiv l H) ≠ 0 → (β s = true → ∀ l ∈ H.vars, β l = true) →
    ∃ S' : galois_descent_data_galois_descent_heights β x n', S'.D = insert s S.D

def derivative_nonvanishing_step_height_bound_growth_functions : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool) (x : τ → F)
  (e : ℕ) (H : MvPolynomial τ ℤ), H ≠ 0 → choice_admissibility β e H → aeval x H = 0 →
    ∃ (H' : MvPolynomial τ ℤ) (s : τ), s ∈ H.vars ∧ H'.vars ⊆ H.vars ∧ choice_admissibility β ((e + 1) ^ (e + 1)) H' ∧ aeval x H' = 0 ∧
      aeval x (pderiv s H') ≠ 0 ∧ (β s = true → ∀ l ∈ H'.vars, β l = true)

def relative_height_bound_statement : Prop := ∀ zero_and_unit_vectors 𝒟 e B C, main_height_bound_statement_height_bound_growth_functions_2 zero_and_unit_vectors 𝒟 e B C →
  ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [NumberField F] (β : τ → Bool) (x : τ → F) (n : ℕ)
    (S : galois_descent_data_galois_descent_heights β x n) (v : τ → τ → F) (Λ : Set τ), S.Dual v → zero_and_unit_vectors ∨ Λ = ∅ → Fintype.card τ ≤ n → finrank ℚ F ∈ 𝒟 →
    (∀ l ∈ Λ, x l ≠ 0) →
    (∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ choice_admissibility β (e n) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0) ∨
      logHeight (fun p : {p : ({s // s ∉ S.D} → τ) × ({s // s ∉ S.D} → τ) //
          β ∘ p.1 = β ∘ Subtype.val ∧ β ∘ p.2 = β ∘ Subtype.val} => weighted_minor_determinant Λ x (fun s => v s.1) p.1.1 p.1.2) ≤
        ∑ s : {s // s ∉ S.D}, log_height_by_label β x (β s.1) + (1 / (n + 1) : ℝ) * ∑ b, log_height_by_label β x b + defect_sum_over_finite_places β Λ x +
          B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def auxiliary_log_height_bound {τ F : Type} [Field F] [NumberField F] {q : ℕ} (Λ : Set τ) (z : τ → F) (y : Fin q → τ → F) : ℝ :=
  logHeight fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) => weighted_minor_determinant Λ z (Fin.cons z y) p.1 p.2

def dual_basis_reindex_sum_decomposition : Prop := dual_support_property → ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
  [Field F] [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n)
  (v : κ ⊕ τ → κ ⊕ τ → F) (Λ : Set τ), S.Dual v → z ≠ 0 →
    ∃ (q : ℕ) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}), z (s 0) ≠ 0 ∧
      LinearIndependent F (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) ∧
      auxiliary_log_height_bound Λ z (fun j : Fin q => v (.inr (s j.succ)) ∘ .inr) ≤
        logHeight (fun p : {p : ({s // s ∉ S.D} → κ ⊕ τ) × ({s // s ∉ S.D} → κ ⊕ τ) //
          Sum.isLeft ∘ p.1 = Sum.isLeft ∘ Subtype.val ∧ Sum.isLeft ∘ p.2 = Sum.isLeft ∘ Subtype.val} =>
            weighted_minor_determinant (Sum.inr '' Λ) (Sum.elim c z) (fun s => v s.1) p.1.1 p.1.2)

def submatrix_determinant_properties : Prop := ∀ (μ ν F : Type) [Fintype μ] [Fintype ν] [Field F] (M : Matrix μ ν F),
  Fintype.card μ < Fintype.card ν → ∃ (r : ℕ) (u : ν → F), r ≤ Fintype.card μ ∧ u ≠ 0 ∧ M.mulVec u = 0 ∧
    ∀ j, u j = 0 ∨ ∃ (a : Fin r → μ) (b : Fin r → ν), u j = (M.submatrix a b).det ∨ u j = -(M.submatrix a b).det

def option_poly_coefficient_lemmas : Prop := ∀ (ν F : Type) [Fintype ν] [DecidableEq ν] [Field F] (f : ν → MvPolynomial ν F)
  (g : MvPolynomial ν F) (x : ν → F) (P : MvPolynomial ν (Polynomial F)), P ≠ 0 → (∀ i, eval x (f i) = 0) →
    (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 → eval₂ (Polynomial.aeval g).toRingHom f P = 0 →
    ∃ α, P.coeff α ≠ 0 ∧ (P.coeff α).eval (eval x g) = 0

def nonarchimedean_coefficient_bounds : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F] [NumberField F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (s : τ), Fintype.card (κ ⊕ τ) ≤ n → z s ≠ 0 →
    (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → logHeight z ≤ tower_exp_bound_height_bound_growth_functions n * (logHeight c + finrank ℚ F)
def combined_implication_chain_height_bound_growth_functions_2 : Prop := submatrix_determinant_properties → option_poly_coefficient_lemmas → nonarchimedean_coefficient_bounds

def main_height_bound_statement_height_bound_growth_functions_3 (zero_and_unit_vectors : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (z : τ → F), finrank ℚ F ∈ 𝒟 → zero_and_unit_vectors ∨ Λ = ∅ → Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 →
    (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) → (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) →
      logHeight z ≤ tower_exp_bound_height_bound_growth_functions (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) (shifted_poly_bound_height_bound_growth_functions n)) * (log_height_of_polynomial_family ρ + finrank ℚ F) ∨
      ∃ (q : ℕ) (y : Fin q → τ → F), 0 < q ∧ (∀ j, busemann_retraction_structure ρ z (y j)) ∧
        LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) ∧
        auxiliary_log_height_bound Λ z y ≤ (q + 1 + 1 / (n + 1) : ℝ) * logHeight z + (shifted_poly_bound_height_bound_growth_functions n + 1) * log_height_of_polynomial_family ρ +
          defect_sum_over_finite_places (fun _ => ()) Λ z + lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + lift e C n (finrank ℚ F)
def main_result_from_premises : Prop := dual_exists → dual_support_property → auxiliary_system_extend → derivative_nonvanishing_step_height_bound_growth_functions → relative_height_bound_statement → dual_basis_reindex_sum_decomposition → nonarchimedean_coefficient_bounds →
  ∀ zero_and_unit_vectors 𝒟 e B C, main_height_bound_statement_height_bound_growth_functions_2 zero_and_unit_vectors 𝒟 e B C → main_height_bound_statement_height_bound_growth_functions_3 zero_and_unit_vectors 𝒟 e B C

def main_development : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F),
  Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.auxiliary_polynomial_properties ρ z →
    (∀ j, busemann_retraction_structure ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    (q + 1 + q * s.k / s.m : ℝ) * logHeight z ≤
      auxiliary_log_height_bound Λ z y + q / s.m * log_height_of_polynomial_family s.σ + 8 * (n + 1) ^ 3 * finrank ℚ F

def homogeneous_ideal_membership_height_bound_growth_functions : Prop := ∀ (q m : ℕ) (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin q) K),
  (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
  ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous (power_tower_base q m) → g ∈ Ideal.span (Set.range f)
def homogeneous_evaluation_height_bound : Prop := ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (f : ι → MvPolynomial (Fin q) F),
  (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) → ∀ x : Fin q → F,
    m * logHeight x ≤ logHeight (fun a => eval x (f a)) + power_tower_exp q m * (log_height_of_polynomial_family f + finrank ℚ F)
def ideal_to_height_implication : Prop := homogeneous_ideal_membership_height_bound_growth_functions → homogeneous_evaluation_height_bound
def three_variable_height_bound : Prop := ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
  (z : Fin 3 → F) (q : ℕ) (y : Fin q → Fin 3 → F), G.IsHomogeneous N → non_degeneracy_on_finset Λ G → (∀ l ∈ Λ, z l ≠ 0) →
    eval z G = 0 → 0 < q → (∀ j, busemann_retraction_structure (fun _ : Unit => G) z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) → q = 1 ∧
      (N - 1 + Λ.card : ℝ) * logHeight z ≤ auxiliary_log_height_bound (Λ : Set (Fin 3)) z y +
        (power_tower_exp 3 (N + 2) * (N + 1) : ℕ) * (log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F)
def evaluation_to_three_variable_implication_height_bound_growth_functions_2 : Prop := homogeneous_evaluation_height_bound → three_variable_height_bound

def matrix_side_implication : Prop := main_development → three_variable_height_bound → ∀ zero_and_unit_vectors 𝒟 e B C, main_height_bound_statement_height_bound_growth_functions_3 zero_and_unit_vectors 𝒟 e B C →
  main_height_inequality_hypothesis zero_and_unit_vectors 𝒟 (ratio_mod_p e) (lift e B) (lift e C) ∧ generalized_height_bound_height_bound_growth_functions zero_and_unit_vectors 𝒟 (ratio_mod_p e) (lift e B) (lift e C)
def computability_of_parameters : Prop := ∀ e C, Computable e → Computable₂ C → Computable (ratio_mod_p e) ∧ Computable₂ (lift e C)

end bounded_height_framework.decomposition_data_divisor_weight_renamings
