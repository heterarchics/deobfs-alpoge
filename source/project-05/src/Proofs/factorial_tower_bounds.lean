module
public import Proofs.kfree_integer_counting

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

def factorial_power_bound_computable_height_bound_parameters (r H : ℕ) : ℕ := (2 * r).factorial * (r * H + 1) ^ (2 * r)

def factorial_power_bound_to_k (r H k : ℕ) : ℕ := (factorial_power_bound_computable_height_bound_parameters r H * H) ^ k

def tower_bound_computable_height_bound_parameters (r M : ℕ) : ℕ := (r + 1) ^ ((r + 1) ^ M)

def tower_times_linear (r H N : ℕ) : ℕ := tower_bound_computable_height_bound_parameters 2 (4 * r * N) * ((r + 1) * (H + 1))

def composite_bound_computable_height_bound_parameters (r H k N Cb : ℕ) : ℕ :=
  r + tower_times_linear r H N * (Cb + 5 * (factorial_power_bound_to_k r H 2 * tower_bound_computable_height_bound_parameters r 100)) +
    5 * (factorial_power_bound_to_k r H k * tower_bound_computable_height_bound_parameters r 100)

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
