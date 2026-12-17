module
public import Proofs.witt_filtration_poly

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial NumberField

def artin_hasse_identity : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R] (a b : R),
    (p : R) * fermat_quotient_sum p a b = a ^ p + b ^ p - (a + b) ^ p

def artin_schreier_axioms_prop : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R],
    (∀ (S : Type) [CommRing S] (f : R →+* S) (a b : R), f (fermat_quotient_sum p a b) = fermat_quotient_sum p (f a) (f b)) ∧
    (∀ a b : R, fermat_quotient_sum p a b = fermat_quotient_sum p b a) ∧
    (∀ c a b : R, fermat_quotient_sum p (c * a) (c * b) = c ^ p * fermat_quotient_sum p a b) ∧
    (∀ r b s : R, fermat_quotient_sum p r b + fermat_quotient_sum p s (r + b) = fermat_quotient_sum p s r + fermat_quotient_sum p (s + r) b) ∧
    ∀ b d : R, (fermat_quotient_sum p (X - C b) (C d)).natDegree ≤ p

def artin_hasse_properties_from_identity_polynomial_filtration_monotone_multiplicative_group_2 : Prop := artin_hasse_identity → artin_schreier_axioms_prop

def witt_vector_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (x y : WittVector p R),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + fermat_quotient_sum p (x.coeff 0) (y.coeff 0) ∧
      (x * y).coeff 1 =
        x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1

def witt_coefficients_from_artin_hasse_identity : Prop := artin_hasse_identity → witt_vector_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_2

def witt_vector_artin_hasse_difference_formula_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (b ρ : WittVector p k), ρ.coeff 0 ≠ 0 →
    witt_polynomial_from_coefficients p (b + ρ) - witt_polynomial_from_coefficients p b = C (ρ.coeff 0 ^ p) *
      (C (witt_vector_tate_ratio p ρ) + (fermat_quotient_sum p (X - 1 : k[X]) 1).comp (C (ρ.coeff 0)⁻¹ * (X - C (b.coeff 0))))

def difference_formula_from_coefficient_properties : Prop := artin_schreier_axioms_prop → witt_vector_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_2 → witt_vector_artin_hasse_difference_formula_polynomial_filtration_monotone_multiplicative_group_2

def witt_vector_unit_factorization_coefficient_identity_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (u y y' ρ : WittVector p k)
    (m n : ℕ), u.coeff 0 ≠ 0 → ρ * u ^ m = u ^ n * y → y * y' = u →
      u.coeff 0 ^ p * witt_vector_tate_ratio p ρ = ((n : k) - m) * u.coeff 1 + y'.coeff 0 ^ p * y.coeff 1

def unit_factorization_from_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_2 : Prop := witt_vector_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_2 → witt_vector_unit_factorization_coefficient_identity_polynomial_filtration_monotone_multiplicative_group_2

def filtration_level_closure_properties_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A),
    (∀ (n : ℕ) (z : ℤ), (z : A) ∈ F.level n) ∧
    (∀ (m j : ℕ) (a : A), a ∈ F.level m → a ^ j ∈ F.level (j * m)) ∧
    ∀ (α : Type) (s : Finset α) (f : α → A) (e : α → ℕ), (∀ i ∈ s, f i ∈ F.level (e i)) →
      ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i)

def polynomial_filtration_monotone_multiplicative_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A),
    Monotone (filtered_polynomial_submodule F) ∧ (1 : A[X]) ∈ filtered_polynomial_submodule F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ filtered_polynomial_submodule F m → H ∈ filtered_polynomial_submodule F n →
        G * H ∈ filtered_polynomial_submodule F (m + n)

def polynomial_filtration_evaluation_division_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A),
    (X : A[X]) ∈ filtered_polynomial_submodule F 1 ∧
    (∀ (n : ℕ) (a : A), a ∈ F.level n → C a ∈ filtered_polynomial_submodule F n) ∧
    (∀ (n : ℕ) (G : ℤ[X]), G.natDegree ≤ n → G.map (Int.castRingHom A) ∈ filtered_polynomial_submodule F n) ∧
    (∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ filtered_polynomial_submodule F n → G.eval b ∈ F.level n) ∧
    ∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ filtered_polynomial_submodule F n →
      G /ₘ (X - C b) ∈ filtered_polynomial_submodule F n

def polynomial_filtration_from_level_closure_polynomial_filtration_monotone_multiplicative_group_2 : Prop := filtration_level_closure_properties_polynomial_filtration_monotone_multiplicative_group_2 → polynomial_filtration_evaluation_division_polynomial_filtration_monotone_multiplicative_group_2

def product_divisibility_property_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A) (α : Type)
    (s : Finset α) (b ν : α → A) (Q : A[X]) (r e e' : ℕ), s.card ≤ r → Q ∈ filtered_polynomial_submodule F e →
    (∀ i ∈ s, ν i ∈ F.level e') → (∀ i ∈ s, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ filtered_polynomial_submodule F (r * (e + e')), (∏ i ∈ s, (X - C (b i))) ∣ 1 - V * Q

def product_divisibility_implication_polynomial_filtration_monotone_multiplicative_group_2 : Prop := polynomial_filtration_monotone_multiplicative_polynomial_filtration_monotone_multiplicative_group_2 → polynomial_filtration_evaluation_division_polynomial_filtration_monotone_multiplicative_group_2 → product_divisibility_property_polynomial_filtration_monotone_multiplicative_group_2

def power_divisibility_property_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [CharP k p] [CommRing A] [Algebra k A]
    (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A) (P Q V : A[X]) (c e : ℕ), V ∈ filtered_polynomial_submodule F c →
    Q ∈ filtered_polynomial_submodule F e → P ∣ 1 - V * Q →
      ∃ V' ∈ filtered_polynomial_submodule F (4 * p * (c + e)), P ^ (p + 1) ∣ 1 - V' * Q ^ (p + 1)

def power_divisibility_implication : Prop := filtration_level_closure_properties_polynomial_filtration_monotone_multiplicative_group_2 → polynomial_filtration_monotone_multiplicative_polynomial_filtration_monotone_multiplicative_group_2 → polynomial_filtration_evaluation_division_polynomial_filtration_monotone_multiplicative_group_2 → power_divisibility_property_polynomial_filtration_monotone_multiplicative_group_2

def level_bound_recurrence_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (k B : Type) [CommRing k] [CommRing B] [Algebra k B] (G : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k B) (σ : Type)
    [Fintype σ] [DecidableEq σ] (n : σ → ℕ) (χ : σ → ℕ → B) (τ : (σ → ℕ) → B) (c₀ c₁ : ℕ),
    (∀ c i, i < n c → χ c i ∈ G.level c₀) →
    (∀ (β : σ → ℕ) (c : σ), τ (β + Pi.single c (n c)) =
      -∑ i ∈ Finset.range (n c), χ c i * τ (β + Pi.single c i)) →
    (∀ β : σ → ℕ, (∀ c, β c < n c) → τ β ∈ G.level c₁) →
      ∀ β : σ → ℕ, τ β ∈ G.level (c₁ + c₀ * ∑ c, β c)

def resultant_level_and_ring_hom : Prop :=
  (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A) (L : List A)
    (G : A[X]) (n : ℕ), (∀ b ∈ L, b ∈ F.level 1) → G ∈ filtered_polynomial_submodule F n →
      iterated_polynomial_modular_eval L G ∈ F.level n) ∧
  ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (L : List A) (G : A[X]),
    f (iterated_polynomial_modular_eval L G) = iterated_polynomial_modular_eval (L.map f) (G.map f)

def resultant_properties_implication : Prop := polynomial_filtration_evaluation_division_polynomial_filtration_monotone_multiplicative_group_2 → resultant_level_and_ring_hom

def residue_map_product_formula : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    residue_map_transcendental k R x B → ∀ L : List k, L ≠ [] → (∀ b ∈ L, b ∈ B) →
      R (L.map fun b => x - algebraMap k K b).prod⁻¹ = if L.length = 1 then 1 else 0

def residue_map_polynomial_formula : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    residue_map_transcendental k R x B → ∀ (L : List k) (G : k[X]), (∀ b ∈ L, b ∈ B) →
      R (aeval x G / aeval x (product_of_linear_factors L)) = iterated_polynomial_modular_eval L G

def residue_polynomial_formula_implication : Prop := residue_map_product_formula → residue_map_polynomial_formula

def residue_map_with_coprime_factor : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    residue_map_transcendental k R x B → ∀ (L : List k) (G V Q : k[X]), (∀ b ∈ L, b ∈ B) →
      (∀ b ∈ B, Q.eval b ≠ 0) → product_of_linear_factors L ∣ 1 - V * Q →
        R (aeval x G / (aeval x (product_of_linear_factors L) * aeval x Q)) = iterated_polynomial_modular_eval L (G * V)

def residue_coprime_formula_implication_polynomial_filtration_monotone_multiplicative_group_2 : Prop := residue_map_polynomial_formula → residue_map_with_coprime_factor

def residue_transfer_property : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ι : Type) (res : k → K →ₗ[k] k) (t : K),
    (∀ c, residue_map_transcendental k (res c) t {c}) → ∀ (a : ι → k) (s : Finset ι) (b ρ : k),
      Set.InjOn a s → ρ ≠ 0 →
        residue_map_transcendental k (ρ⁻¹ • ∑ i ∈ s, res (a i)) ((t - algebraMap k K b) / algebraMap k K ρ)
          ((fun i => (a i - b) / ρ) '' s)

def absolute_value_separation_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      ultrametric_partition_property v a (Fintype.card ι) ∧ (IsNonarchimedean v → ultrametric_partition_property v a 1)

def nonarchimedean_vandermonde_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L) (infinite_place_coefficient_data κ : ℝ), Function.Injective a → infinite_place_coefficient_data ≤ κ → ultrametric_partition_property v a infinite_place_coefficient_data →
    (∀ x y : L, v y ≤ infinite_place_coefficient_data * v x → v (x + y) ≤ κ * v x) →
      ∀ i, recursive_splitting_tree (bounded_cross_ratio_set v a κ) Finset.univ i

def nonarchimedean_vandermonde_bound_special : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a → IsNonarchimedean v →
      ∀ i, recursive_splitting_tree (bounded_cross_ratio_set v a 1) Finset.univ i

def injective_absolute_value_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      ∀ i, recursive_splitting_tree (bounded_cross_ratio_set v a (Fintype.card ι + 1)) Finset.univ i

def witt_vector_ring_properties : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r : ι × ι × ι × ι → R)
      (T : Finset ι) (i j l : ι), (branch_polynomial_from_map r T i j l).map f = branch_polynomial_from_map (f ∘ r) T i j l) ∧
    (∀ (k : Type) [Field k] (a : ι → k) (T : Finset ι) (i j l l' : ι), Function.Injective a →
      i ≠ j → i ∈ T → l ≠ l' →
        (branch_polynomial_from_map (cross_ratio_quadruple a) T i j l').eval (cross_ratio_quadruple a (l, i, j, i)) *
          (if l' ∈ T then cross_ratio_quadruple a (j, i, l, l') else cross_ratio_quadruple a (l', i, l', l)) = 1) ∧
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (a : ι → k) (T : Finset ι) (i j l : ι)
      (t : K), Function.Injective a → i ≠ j → i ∈ T →
        aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
            (branch_polynomial_from_map (cross_ratio_quadruple a) T i j l) =
          if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
          else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i)) ∧
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A)
      (r : ι × ι × ι × ι → A) (T : Finset ι) (i j l : ι),
      (l ∈ T → r (l, i, j, i) ∈ F.level 1) → (l ∉ T → r (j, i, l, i) ∈ F.level 1) →
        branch_polynomial_from_map r T i j l ∈ filtered_polynomial_submodule F 2

def main_witt_vector_theorem_polynomial_filtration_monotone_multiplicative_group : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (ι : Type) [Fintype ι]
    [DecidableEq ι] (Ω : Type) (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k (Ω → k)) (a : ι → Ω → WittVector p k)
    (K : Ω → Type) [∀ ω, Field (K ω)] [∀ ω, Algebra k (K ω)] (t H : ∀ ω, K ω)
    (res : ∀ ω, k → K ω →ₗ[k] k) (ub : Ω → k) (Q : Set (ι × ι × ι × ι)) (n : ℕ),
    (∀ ω, Function.Injective fun l => (a l ω).coeff 0) →
    (∀ ω c, residue_map_transcendental k (res ω c) (t ω) {c}) →
    (∀ q ∈ Q, (fun ω => cross_ratio_quadruple (fun l => (a l ω).coeff 0) q) ∈ F.level 1) →
    ub ∈ F.level p →
    (∀ i j, i ≠ j → (fun ω => ub ω * witt_vector_tate_ratio p (a j ω - a i ω)) ∈ F.level (2 * p)) →
    (∀ T i j, reduction_problem_data Q T i j → ∃ G ∈ filtered_polynomial_submodule F n, ∀ ω,
      H ω * algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0) ^ (p + 1) *
          aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
              algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
            (teichmuller_polynomial (cross_ratio_quadruple fun l => (a l ω).coeff 0) T i j) ^ (p + 1) =
        aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
            algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
          (G.map (Pi.evalRingHom (fun _ => k) ω))) →
    ∀ T i, recursive_splitting_tree Q T i →
      (fun ω => ub ω * ∑ l ∈ T, res ω ((a l ω).coeff 0)
          (H ω * aeval (t ω) (witt_polynomial_from_coefficients p (a l ω) - witt_polynomial_from_coefficients p (a i ω)))) ∈
        F.level (n + (20 * Fintype.card ι ^ 2 + 3) * p)

def main_theorem_hypotheses_chain_polynomial_filtration_monotone_multiplicative_group : Prop :=
  artin_schreier_axioms_prop → witt_vector_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_2 → witt_vector_artin_hasse_difference_formula_polynomial_filtration_monotone_multiplicative_group_2 → filtration_level_closure_properties_polynomial_filtration_monotone_multiplicative_group_2 → polynomial_filtration_monotone_multiplicative_polynomial_filtration_monotone_multiplicative_group_2 →
    polynomial_filtration_evaluation_division_polynomial_filtration_monotone_multiplicative_group_2 → product_divisibility_property_polynomial_filtration_monotone_multiplicative_group_2 → power_divisibility_property_polynomial_filtration_monotone_multiplicative_group_2 → resultant_level_and_ring_hom → residue_map_with_coprime_factor →
      residue_transfer_property → witt_vector_ring_properties → main_witt_vector_theorem_polynomial_filtration_monotone_multiplicative_group

def number_field_log_identity_polynomial_filtration_monotone_multiplicative_group_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (U q : ℕ), 0 < U → 0 < q →
    -(∑ v : InfinitePlace F, v.mult * Real.log (v ((U : F) / q)) +
        ∑ᶠ w : FinitePlace F, Real.log (w (1 / (U : F)))) =
      Module.finrank ℚ F * (Real.log q - 2 * Real.log U)

def log_bound_integer_exponent : Prop :=
  ∀ (s x : ℝ) (R : ℕ), 0 < s → s < 1 → 0 < x → |Real.log x| ≤ R * |Real.log s| →
    ∃ e : ℤ, |e| ≤ R ∧ s ≤ x * s ^ (-e) ∧ x * s ^ (-e) ≤ 1

def number_field_height_bound_polynomial_filtration_monotone_multiplicative_group : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (μ : Type) [Fintype μ] (x : μ → F)
    (S : Finset (FinitePlace F)) (C₁ J : ℝ) (R n : ℕ), 0 < R → 0 < n → (∀ m, x m ≠ 0) →
    (∀ m, Height.logHeight₁ (x m) ≤ C₁ * J) →
    ∃ U : ℕ, 0 < U ∧ n ∣ U ∧
      (∀ w ∈ S, w (U : F) < 1 ∧ ∀ m, |Real.log (w (x m))| ≤ R * |Real.log (w (U : F))|) ∧
      (∀ v : InfinitePlace F, 1 < v (U : F) ∧
        ∀ m, |Real.log (v (x m))| ≤ R * Real.log (v (U : F))) ∧
      Real.log U ≤ 2 * Fintype.card μ * C₁ * J / R +
        ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + Real.log n + Real.log 3

def exponential_power_bound_polynomial_filtration_monotone_multiplicative_group : Prop :=
  ∀ (k : ℕ) (lam δ J : ℝ), 0 < k → 0 < δ → 0 ≤ J → Real.exp (δ * J) ≤ lam →
    ∃ q : ℕ, 1 ≤ q ∧ lam ≤ (q : ℝ) ^ (2 * k) ∧ (q : ℝ) ^ (2 * k) ≤ 4 ^ k * lam ∧
      δ * J / (2 * k) ≤ Real.log q ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → Real.exp (C₀ * J) ≤ (q : ℝ) ^ ⌈2 * k * C₀ / δ⌉₊

def exponential_power_bound_large : Prop :=
  ∀ (k : ℕ) (δ J : ℝ), 0 < k → 4 * k * Real.log 2 ≤ δ * J →
    ∃ q : ℕ, 2 ≤ q ∧ Real.exp (δ * J / (4 * k)) ≤ q ∧ (q : ℝ) ^ (2 * k) ≤ Real.exp (δ * J) ∧
      Real.exp (δ * J) ≤ (q : ℝ) ^ (4 * k)

def combined_exponential_bounds_polynomial_filtration_monotone_multiplicative_group : Prop := exponential_power_bound_polynomial_filtration_monotone_multiplicative_group ∧ exponential_power_bound_large

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
