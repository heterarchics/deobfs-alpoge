import Proofs.transcendental_derivation_data

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

def pred_preserved_by_derivative (P : (𝓞 K)[X][X]) : (𝓞 K)[X][X] := P.sum fun j p => monomial j (derivative p)

def operator_on_polynomial_ring (M : auxiliary_data_structure_house_gauss_norm_bounds K δ Λ) (e c k : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  (e : (𝓞 K)[X][X]) * C M.R * (C M.Δ * pred_preserved_by_derivative A - pred_preserved_by_derivative M.g * M.B * derivative A -
    ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) + (c : (𝓞 K)[X][X]) * C
        (derivative M.R) * C M.Δ * A

def iterate_step_operator (M : auxiliary_data_structure_house_gauss_norm_bounds K δ Λ) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) : (𝓞 K)[X][X] :=
  (l.foldl (fun q p => (operator_on_polynomial_ring M p.1 p.2 q.2 q.1, q.2 + 1)) (A, k)).1

def double_iterate_step_operator (M : auxiliary_data_structure_house_gauss_norm_bounds K δ Λ) (N m : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  iterate_step_operator M ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
