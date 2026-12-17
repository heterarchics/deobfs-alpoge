import Proofs.transcendence_valuation_bounds

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

def partial_derivative_wrt_second_var (P : (𝓞 K)[X][X]) : (𝓞 K)[X][X] := P.sum fun j p => monomial j (derivative p)

def step_operator (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (e c k : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  (e : (𝓞 K)[X][X]) * C M.R * (C M.Δ * partial_derivative_wrt_second_var A - partial_derivative_wrt_second_var M.g * M.B * derivative A -
    ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) + (c : (𝓞 K)[X][X]) * C (derivative M.R) * C M.Δ * A

def iterate_step_operator (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) : (𝓞 K)[X][X] :=
  (l.foldl (fun q p => (step_operator M p.1 p.2 q.2 q.1, q.2 + 1)) (A, k)).1

def double_iterate_step_operator (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (N m : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  iterate_step_operator M ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0

end bounded_height_framework.height_bound_transcendence
