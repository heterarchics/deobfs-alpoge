import Proofs.fredholm_trace_pair
import Proofs.frame_derivative_root
import Proofs.indexed_family_valuation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped NNReal Classical

section step_function_structure_matrix_step_filtration_foundations
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def dual_coefficient_map (n : ℤ) (z : F) (P : valuation_subring_data_reduced_basis_valuation k F) (i : ℤ) (q : F) : k := P.basis_enum z i (q / X.D z ^ n)

def twisted_derivation_apply_lattice_reduction_core (n : ℤ) (a : Derivation ℤ F F) (q : F) : F := a q + n * X.D (a X.x) * q

def node_image (f : F) : Derivation ℤ F F := f • X.D.restrictScalars ℤ

def valuation_height_bounds_2 (a : Derivation ℤ F F) (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) (z : valuation_subring_data_reduced_basis_valuation k F → F) (N : ℕ) : Prop :=
  (∀ P ∈ D, P.to_fin_conversion (z P) = 1 ∧ P.upper_tail_sup (1 - N) (a (z P))) ∧ ∀ P ∉ D, P.upper_tail_sup 0 (a P.frame_K_of_other_place)

def divisor_chart_data (n : ℤ) (P : valuation_subring_data_reduced_basis_valuation k F) (z : F) (e : ℕ → F) : Prop :=
  ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧ ∀ i, dual_coefficient_map X n z P (neg_index_shift i) (e j) = if i = j then 1 else 0

def main_system_property_lattice_reduction_core (n : ℤ) (a : Derivation ℤ F F) (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) (z : valuation_subring_data_reduced_basis_valuation k F → F) (N : ℕ)
    (e : valuation_subring_data_reduced_basis_valuation k F → ℕ → F) (q : Fin r → F) (τ : k) : Prop :=
  trace_decomposition_lattice_reduction_core (fun P => dual_coefficient_map X n (z P) P) (twisted_derivation_apply_lattice_reduction_core X n a) n (fun P => P.basis_enum (z P) 1 (a (z P))) D N e q τ

def compatibility_condition_extension_data_boundedness (n : ℤ) (a : Derivation ℤ F F) (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) (z : valuation_subring_data_reduced_basis_valuation k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, divisor_chart_data X n P (z P) (e P)) ∧ main_system_property_lattice_reduction_core X n a D z N e q τ

end step_function_structure_matrix_step_filtration_foundations

section counting_bound_axioms
variable {L ι : Type} [Field L] (S : galois_frame_structure L) {r : ℕ}

def indexed_twisted_derivation (n : ℤ) (f q : ∀ i, S.K i) : ∀ i, S.K i := fun i => twisted_derivation_apply_lattice_reduction_core (S.X i) n (node_image (S.X i) (f i)) (q i)

def lifted_polynomial_evaluation (n : ℤ) (z : ∀ β : S.dependent_pair_type, S.K β.1) (β : S.dependent_pair_type) (i : ℤ) (q : ∀ i, S.K i) : L :=
  dual_coefficient_map (S.X β.1) n (z β) β.2 i (q β.1)

def degree_limsup_at_epsilon (f : ∀ i, S.K i) (z : ∀ β : S.dependent_pair_type, S.K β.1) (β : S.dependent_pair_type) : L := β.2.basis_enum (z β) 1 (f β.1 * (S.X β.1).D (z β))

def injective_covering_map (π : ι → S.dependent_pair_type) (D : Finset ι) : Prop :=
  Set.InjOn π D ∧ (∀ x ∈ D, π x ∉ S.count_in_N) ∧ ∀ i, ∃ x ∈ D, (π x).1 = i

def structured_root_derivation_condition (f : ∀ i, S.K i) (π : ι → S.dependent_pair_type) (D : Finset ι) (z : ∀ β : S.dependent_pair_type, S.K β.1) (N : ℕ) : Prop :=
  ∀ β : S.dependent_pair_type, β.2.to_fin_conversion (z β) = 1 ∧
    β.2.upper_tail_sup (if β ∈ D.image π then 1 - N else if β ∈ S.count_in_N then 1 else 0) (f β.1 * (S.X β.1).D (z β))

def structured_dual_basis_condition (n : ℤ) (β : S.dependent_pair_type) (z : ∀ β : S.dependent_pair_type, S.K β.1) (e : ℕ → ∀ i, S.K i) : Prop :=
  ∀ j : ℕ, e j ∈ S.poly_degree_bound_structure n (Pi.single β.1 (Finsupp.single β.2 ((j : ℤ) + 1))) ∧
    ∀ i, lifted_polynomial_evaluation S n z β (neg_index_shift i) (e j) = if i = j then 1 else 0

def structured_main_system (n : ℤ) (f : ∀ i, S.K i) (π : ι → S.dependent_pair_type) (D : Finset ι) (z : ∀ β : S.dependent_pair_type, S.K β.1) (N : ℕ)
    (e : ι → ℕ → ∀ i, S.K i) (q : Fin r → ∀ i, S.K i) (τ : L) : Prop :=
  trace_decomposition_lattice_reduction_core (fun x => lifted_polynomial_evaluation S n z (π x)) (indexed_twisted_derivation S n f) n (fun x => degree_limsup_at_epsilon S f z (π x)) D N e q τ

end counting_bound_axioms

section Model
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : galois_frame_structure L} (M : reduction_problem_data Ω F S)

def reduced_coordinate (x : valuation_subring_data_reduced_basis_valuation Ω F) : F := M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))

def reduction_map_lattice_reduction_core (β : S.dependent_pair_type) : S.K β.1 := M.red β.1 (M.par β)

def lifted_derivation_action_lattice_reduction_core_3 (a : Derivation ℤ F F) (i : S.ι) : S.K i := M.red i (a (M.z i))

def parallelism_condition (β : S.dependent_pair_type) (c : Ω) : Prop := M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c

def valuation_log_bounded (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c, b (d c) ≤ b c

variable (L) in
def Flat (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c : L, b (d (algebraMap L Ω c)) < 1

structure Integral (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) (D : Finset (valuation_subring_data_reduced_basis_valuation Ω F))
    (N : ℕ) : Prop where
  log : valuation_log_bounded b d
  lift : good_element_condition_growth_sequence_moments d a
  marks : injective_covering_map S M.sp D
  norm_bound_term : valuation_height_bounds_2 a D (reduced_coordinate M) N
  size : ∀ i, M.v i (a (M.z i)) ≤ 1

def witt_congruence_pair (b : Valuation Ω ℝ≥0) (c : Ω) (l : L) : Prop := b (c - algebraMap L Ω l) < 1

def tau_rho_condition {t : Ω} (b : ring_hom_data L t) (τ : Ω) (ρ : ℚ) : Prop := (neg_log (b.1 t) = -1 → b.1 (-t * τ - ρ) < 1) ∧
  ∀ c : L, neg_log (b.1 (t - algebraMap L Ω c)) = 1 → b.1 ((t - algebraMap L Ω c) * τ - ρ) < 1

end Model

def valuation_transcendence_main (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F), p k F X

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
