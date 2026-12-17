import Proofs.witt_vector_reduction
import Proofs.assignment_weight_existence

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section section_name_82
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → witt_vector_over_Zp p)

def atom_to_submodule : move_type ι V → Submodule (probabilistic_independence_bounds.positive_valuation_set p) (forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N)
  | .t z T θ => (comap_submodule_graded_ideal_witt_constructions dep _ (y z) (coefficients_small_mod_p T) (θ * N)).comap (forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N).subtype
  | .c ω γ => (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N).subtype

def term_to_submodule : boolean_formula (move_type ι V) → Submodule (probabilistic_independence_bounds.positive_valuation_set p) (forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N)
  | .atom a => atom_to_submodule p dep N y a
  | .sup x x' => term_to_submodule x ⊓ term_to_submodule x'
  | .inf x x' => term_to_submodule x ⊔ term_to_submodule x'

def normalized_rank_ratio (x x' : boolean_formula (move_type ι V)) : ℝ :=
  ((Module.finrank (probabilistic_independence_bounds.positive_valuation_set p) (term_to_submodule p dep N y x') : ℝ) -
    Module.finrank (probabilistic_independence_bounds.positive_valuation_set p) (term_to_submodule p dep N y x ⊓ term_to_submodule p dep N y x' : Submodule _ _)) /
    Module.finrank (probabilistic_independence_bounds.positive_valuation_set p) (filtration_dual p dep (probabilistic_independence_bounds.positive_valuation_set p) N)

def element_in_term_submodule (w : boolean_formula (move_type ι V)) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) dep) : Prop :=
  ∃ h : Q ∈ forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N, (⟨Q, h⟩ : forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N) ∈ term_to_submodule p dep N y w
end section_name_82

def wit_vector_polynomial_eval (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) :
    triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.positive_valuation_set p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def truncated_witt_component (n : ℕ) (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) :
    lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ Unit s → witt_vector_over_Zp p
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

def dual_truncated_witt_component (n : ℕ) (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (v : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k)) : structure_equiv_lift ι κ Unit s → witt_vector_over_Zp p :=
  triplet_structure.main_conclusion_under_induction (fun l => n - node_weight_hilbert_nullstellensatz_core ι κ Unit n s l) (truncated_witt_component (s := s) (k := k) n z ρ pl v)
end values

section simple_implication_b
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def truncated_oval_component (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ Unit s → 𝓞 F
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
def truncated_exponent_component (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end simple_implication_b

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
