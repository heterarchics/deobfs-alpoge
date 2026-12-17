module
public import Proofs.zmod_lattice_rank
public import Proofs.expression_tree_distance_bounds
public import Proofs.frobenius_lift_filtration

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def negation_vector (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

inductive move_type (ι V : Type)
  | t (z : V) (T : Finset ι) (θ : ℝ)
  | c (ω : ι → ℝ≥0) (γ : ℝ)
namespace move_type
variable {ι V : Type}
def valid_encoding_structure_conditional_midpoint_protocol (k : ℕ) : move_type ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
def stabilized_up_to_n (A : Set V) : move_type ι V → Prop
  | .t z _ _ => z ∈ A
  | .c _ _ => True
end move_type

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def scaled_tuple : move_type ι V → Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N)
  | .t z T θ => dual_annihilator_of_submodule p dep _ N (comap_submodule_graded_ideal_witt_constructions dep _ (int_to_witt_vector p _ (y z)) (indicator_function_graded_ideal_witt_constructions T) (θ * N))
  | .c ω γ => dual_annihilator_of_submodule p dep _ N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def height_data_distance (x x' : boolean_formula (move_type ι V)) : ℝ :=
  relative_rank_complement (x.eval (scaled_tuple p dep N y)) (x'.eval (scaled_tuple p dep N y)) / Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N)
end

structure rule_entry (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : boolean_formula (move_type ι V)
structure rule_2 (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pl : List (rule_entry ι V)
def rule_2.S {ι V : Type} (r : rule_2 ι V) : boolean_formula (move_type ι V) := .atom (.t r.z r.T r.θ)
def rule_2.K {ι V : Type} (o : V) (r : rule_2 ι V) : boolean_formula (move_type ι V) :=
  .supList (.atom (.c r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.t o {f.ϖ} (f.g + r.θ)))

structure problem_data : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (rule_2 ι V)
attribute [instance] problem_data.fin problem_data.dec
namespace problem_data
variable (T : problem_data)
structure problem_valid : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => module_map_teichmuller.unitary_approximation_setup.expression_node_count (r.K T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules, r.S.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol T.k) ∧ (r.K T.o).holds_free_lattice_evaluation (fun a => a.valid_encoding_structure_conditional_midpoint_protocol T.k ∧ a.stabilized_up_to_n T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
def rule_inequality (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * height_data_distance p T.dep N y r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (height_data_distance p T.dep N y r.S f.P + height_data_distance p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, negation_vector (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * negation_vector (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  index_to_variable : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ negation_vector (y r.z f.ϖ) ∧
                    2 * negation_vector (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def representable (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → negation_vector M ≤ T.k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.rule_inequality p N y fun v l => negation_vector (y v l) / J
end problem_data
def existence_of_smoothness_bounded_height_framework_3 : Prop := ∀ T : problem_data, T.problem_valid → ∃ J₀ Q : ℕ, T.representable J₀ Q
def uniform_smoothness_bound : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ T : problem_data, T.problem_valid → T.representable (F T.k) (F T.k)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def evaluation_submodule_bounded_height_framework (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound K fun _ : ι => n)) : Submodule K (computable_with_exp_bound K fun _ : ι => n) :=
  (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n) :
    ℕ → Submodule K (computable_with_exp_bound K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ evaluation_submodule_bounded_height_framework p K n k r ⊔ null r τ γ U j) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k
end
def height_bound_algebraic_independence {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧ ∀ a, Q * negation_vector (F.coeff a) ≤ J

def witt_vector_submodule_bounds (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, negation_vector (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, height_bound_algebraic_independence k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, height_bound_algebraic_independence k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        negation_vector (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (negation_vector (eval z (u j f)) / J)) →
    M ≠ 0 → negation_vector M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (fun i => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)) τ γ
        (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) F = 0

open NumberField in
def number_field_smoothness (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ negation_vector (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (negation_vector (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → negation_vector M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, map_stab p _ _ (X (u j, i))) ^ g j) s,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end bounded_height_framework
