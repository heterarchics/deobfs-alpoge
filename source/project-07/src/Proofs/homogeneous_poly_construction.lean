module
public import Proofs.nth_power_locus_density
public import Proofs.ranked_field_transcendence

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_bound_conjectures

open NumberField Height IsDedekindDomain Real Module MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.effective_nullstellensatz_projective.good_hypothesis

def fin_incl_low {k n : ℕ} (j : Fin (k + 1)) : Fin (k + n + 1) := ⟨j, by omega⟩

def fin_incl_high {k n : ℕ} (i : Fin n) : Fin (k + n + 1) := ⟨k + 1 + i, by omega⟩

def fin_sum_couple {A : Type} {k n : ℕ} (ρ : Fin (k + 1) → A) (x : Fin n → A) : Fin (k + n + 1) → A := fun i =>
  if h : (i : ℕ) < k + 1 then ρ ⟨i, h⟩ else x ⟨i - (k + 1), by have := i.isLt; omega⟩

def mv_poly_var_selector {k n : ℕ} (a : Fin (k + 2)) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  Fin.cases 0 (fun j => X (fin_incl_low j)) a

def strict_upper_pairs (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter fun p => p.1 < p.2

def constructed_homogeneous_poly (k n : ℕ) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  (∏ j : Fin (k + 1), X (fin_incl_low j)) * (∏ p ∈ strict_upper_pairs k, (X (fin_incl_low p.1) - X (fin_incl_low p.2))) *
    ∏ i : Fin n, ∏ a : Fin (k + 2), (X (fin_incl_high i) - mv_poly_var_selector a)

def homogeneous_degree_formula (k n : ℕ) : ℕ := (k + 1) + (strict_upper_pairs k).card + n * (k + 2)

theorem constructed_poly_is_homogeneous_height_bound_conjectures_2 (k n : ℕ) : (constructed_homogeneous_poly k n).IsHomogeneous (homogeneous_degree_formula k n) := by
  have h_linear_map_3 : ∀ (i : Fin n) (a : Fin (k + 2)),
      (X (fin_incl_high i) - mv_poly_var_selector a : MvPolynomial (Fin (k + n + 1)) ℤ).IsHomogeneous 1 := by
    intro i a
    refine (isHomogeneous_X _ _).sub ?_
    cases a using Fin.cases with
    | zero => exact isHomogeneous_zero _ _ _
    | succ j => exact isHomogeneous_X _ _
  have h1 := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 1))) (fun j => X (fin_incl_low j)) (fun _ => 1)
    (fun j _ => isHomogeneous_X (R := ℤ) (fin_incl_low (n := n) j))
  have h2 := IsHomogeneous.prod (strict_upper_pairs k) (fun p => (X (fin_incl_low p.1) - X (fin_incl_low p.2) :
    MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => 1) (fun p _ => (isHomogeneous_X _ _).sub (isHomogeneous_X _ _))
  have h3 := IsHomogeneous.prod (Finset.univ : Finset (Fin n)) (fun i => ∏ a : Fin (k + 2),
    (X (fin_incl_high i) - mv_poly_var_selector a : MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => k + 2)
    (fun i _ => by
      simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) _ (fun _ => 1) (fun a _ => h_linear_map_3 i a))
  have := (h1.mul h2).mul h3
  simpa [constructed_homogeneous_poly, homogeneous_degree_formula, mul_comm] using this

def pair_instance_from_quotient_data {k n : ℕ} (Q : ranked_field_data (k + n)) {d : ℕ} (shift_deriv : Basis (Fin d) Q.K (Derivation ℚ Q.K Q.K))
    (hg : aeval Q.x (constructed_homogeneous_poly k n) ≠ 0) : Pair where
  K := Q.K
  M := k + n
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  adjoin_eq_top_2 := Q.adjoin_eq_top_2
  n := d
  shift_deriv := shift_deriv
  r := 1
  g := fun _ => constructed_homogeneous_poly k n
  deg := fun _ => homogeneous_degree_formula k n
  homogeneous := fun _ => constructed_poly_is_homogeneous_height_bound_conjectures_2 k n
  proper := ⟨0, hg⟩

def zassenhaus_height_bound_statement : Prop :=
  ∀ (k n e : ℕ) (ε : ℝ), 0 < ε → ∀ P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ), P₀.IsPrime → X 0 - 1 ∈ P₀ →
    (∀ j, X j ∉ P₀) → (∀ j l, j ≠ l → X j - X l ∉ P₀) →
    ∃ (q : MvPolynomial (Fin (k + n + 1)) ℚ) (C : ℝ), q ∉ Ideal.map (rename (fin_incl_low (n := n))) P₀ ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
        (∀ G ∈ P₀, aeval ρ G = 0) → ∀ x : Fin n → L, aeval (fin_sum_couple ρ x) q ≠ 0 →
          ∑ i, log_height_of_inverses ρ (x i) ≤ sum_of_weights_over_set (separating_valuations_height_bound_conjectures_2 ρ ∪ ⋃ i, nonvanishing_set_of_rho ρ (x i)) +
            ε * logHeight (fin_sum_couple ρ x) + log |(discr L : ℝ)| + e * C

end bounded_height_framework.height_bound_conjectures
