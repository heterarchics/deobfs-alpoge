import Proofs.witt_vector_reduction
import Proofs.assignment_weight_existence

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting relative_rank_complement)

section section_name_54
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → witt_vector_over_Zp p)

def atom_to_submodule : move_type ι V → Submodule (probabilistic_independence_bounds.alg_closure p) (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.alg_closure p) N)
  | .t z T θ => (comap_submodule_graded_ideal_witt_constructions dep _ (y z) (indicator_function_graded_ideal_witt_constructions T) (θ * N)).comap (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.alg_closure p) N).subtype
  | .c ω γ => (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.alg_closure p) N).subtype

def term_to_submodule : galois_setting (move_type ι V) → Submodule (probabilistic_independence_bounds.alg_closure p) (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.alg_closure p) N)
  | .atom a => atom_to_submodule p dep N y a
  | .sup x x' => term_to_submodule x ⊓ term_to_submodule x'
  | .inf x x' => term_to_submodule x ⊔ term_to_submodule x'

def normalized_rank_ratio (x x' : galois_setting (move_type ι V)) : ℝ :=
  ((Module.finrank (probabilistic_independence_bounds.alg_closure p) (term_to_submodule p dep N y x') : ℝ) -
    Module.finrank (probabilistic_independence_bounds.alg_closure p) (term_to_submodule p dep N y x ⊓ term_to_submodule p dep N y x' : Submodule _ _)) /
    Module.finrank (probabilistic_independence_bounds.alg_closure p) (filtration_dual p dep (probabilistic_independence_bounds.alg_closure p) N)

def element_in_term_submodule (w : galois_setting (move_type ι V)) (Q : computable_with_exp_bound (probabilistic_independence_bounds.alg_closure p) dep) : Prop :=
  ∃ h : Q ∈ filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.alg_closure p) N, (⟨Q, h⟩ : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.alg_closure p) N) ∈ term_to_submodule p dep N y w
end section_name_54

def wit_vector_polynomial_eval (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) :
    valuation_ring_structure p κ (computable_with_exp_bound (probabilistic_independence_bounds.alg_closure p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.alg_closure p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def truncated_witt_component (n : ℕ) (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) :
    generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k) → compatible_norm_map_structure ι κ Unit s → witt_vector_over_Zp p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : witt_vector_over_Zp p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : witt_vector_over_Zp p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : witt_vector_over_Zp p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : witt_vector_over_Zp p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def coordinate_ratio (n : ℕ) (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (v : generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)) : compatible_norm_map_structure ι κ Unit s → witt_vector_over_Zp p :=
  valuation_ring_structure.iterated_frobenius (fun l => n - node_weight_hilbert_nullstellensatz_core ι κ Unit n s l) (truncated_witt_component (s := s) (k := k) n z ρ pl v)
end values

section simple_implication_b
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def truncated_oval_component (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k) → compatible_norm_map_structure ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def truncated_exponent_component (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k) → compatible_norm_map_structure ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end simple_implication_b

end bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3
