module
public import Proofs.modular_assignment_setup
public import Proofs.iterate_average_gap
public import Proofs.frobenius_twist_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

structure matrix_data_structure_field_galois_approximation (A : matroid_structure_entropy_decomposition_determinant_3) (Hn : ℕ) (t₀ lam σ : ℝ) where
  k : ℕ
  parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  det_eq : ∀ v, (parameterized_level_map v).det = 1
  reduced_matrix_construction : Pairwise fun v v' : Fin k => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 ≠ parameterized_level_map v 0 1 * parameterized_level_map v' 0 0
  sup_le : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn
  k_t_eq_lam : (k : ℝ) * t₀ = lam
  ring_component_def : Fin k → path_x pair_index_type_entropy_decomposition_determinant
  path_index : Fin k → path_x pair_index_type_entropy_decomposition_determinant
  plus : ∀ v, (ring_component_def v).exact_normal_structure ∧ (path_index v).exact_normal_structure
  ball_bounds : ∀ v, p_adic_norm_formula (A.F (ring_component_def v)) ≤ σ ∧ p_adic_norm_formula (A.F (path_index v)) ≤ σ
  read : ∀ v, parameterized_level_map v 0 1 ≠ 0

namespace matrix_data_structure_field_galois_approximation
variable {A : matroid_structure_entropy_decomposition_determinant_3} {Hn : ℕ} {t₀ lam σ : ℝ} (D : matrix_data_structure_field_galois_approximation A Hn t₀ lam σ)

open Classical in
def negated_fin_embedding (P : Nat.Primes) (v : Fin D.k) : OnePoint (algebraic_closure_zmod P) :=
  if ((D.parameterized_level_map v 0 0 : ℤ) : algebraic_closure_zmod P) = 0 then OnePoint.infty
  else ((-((D.parameterized_level_map v 0 1 : ℤ) : algebraic_closure_zmod P) / ((D.parameterized_level_map v 0 0 : ℤ) : algebraic_closure_zmod P) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))

def good_function_structure_probabilistic_independence_bounds (P : Nat.Primes) : Prop :=
  Function.Injective (D.negated_fin_embedding P) ∧ ∀ v, D.negated_fin_embedding P v ≠ ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))

open Classical in
def sieve_vector_construction (P : Nat.Primes) (W : admissible_structure_entropy_decomposition_determinant (algebraic_closure_zmod P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (D.negated_fin_embedding P))
    (fun x => if h : ∃ v, D.negated_fin_embedding P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.ring_component_def h.choose)) ⊞₂ W.F (D.path_index h.choose)) else 0)
    ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))

end matrix_data_structure_field_galois_approximation

def scaled_error_bound_gamma (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (iterate_step_gap_bounds.scaled_error_bound_gamma (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def error_bound_no_gamma (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (iterate_step_gap_bounds.error_bound_no_gamma e (fun j => (om j μ : ℝ)) i).toNNReal

def scaled_length (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (iterate_step_gap_bounds.scaled_length (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def fold_list (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => (iterate_step_gap_bounds.fold_list (γ μ) e N i).toNNReal

open Classical in
def active_positive_weighted_pair (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (V : Fin 2 → saturation_set → ℤ) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, decreasing_truncated_sequence_prop i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → matrix_data_structure_field_galois_approximation w.A Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).good_function_structure_probabilistic_independence_bounds P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment (delta_i S) E V ∧
        (∑ θ, if (D θ).good_function_structure_probabilistic_independence_bounds P then
            dist ((D θ).sieve_vector_construction P (w.A.res P) (w.cone_module_from_family P n ![om, om] E)) (w.cone_module_from_family P n ![scaled_error_bound_gamma γ e om, error_bound_no_gamma e om] E)
          else 0) / Fintype.card Θ ≤ o

def averaging_step (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G : ℝ) (n : ℕ) (V : Fin 2 → saturation_set → ℤ) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), decreasing_truncated_sequence_prop n a → decreasing_truncated_sequence_prop n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.approximation_with_fixed_radius ω S n (fun _ => ![a, c]) V B e →
      w.approximation_with_fixed_radius ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V (B + S ^ 30)
        (e + 2 / S)

def galois_twist_property (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G : ℝ) (n : ℕ) (V : Fin 2 → saturation_set → ℤ) (q : ℕ) [NeZero q] : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), decreasing_truncated_sequence_prop n a → decreasing_truncated_sequence_prop n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.approximation_with_fixed_radius ω S n (fun _ => ![a, c]) V B e →
      w.compatibility_condition_extension_data_boundedness ω S n (fun _ _ => a) (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def field_condition_prop (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (V : Fin 2 → saturation_set → ℤ) (q : ℕ) [NeZero q] (lattice_reindexing_linear_maps : ℕ) : Prop :=
  (∃ U : saturation_set → ZMod q, proper_analytic_action_data U ∧ V 0 = inv_apply_2 U) ∧
    (∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g (V 0) = (fun o => V 0 o + (lattice_reindexing_linear_maps : ℤ) * V 1 o) ∧ loc_action g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ¬ (P : ℕ) ∣ lattice_reindexing_linear_maps ∧
      ∃ E : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment (delta_i S) E V ∧ Indep (E 1) (pair_height_add (V 0) (E 0))

end additive_combinatorics_sieve
