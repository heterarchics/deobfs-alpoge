import Proofs.schmidt_cscheme_reduction
import Proofs.filtration_submodule_def
import Proofs.family_reindex_expansion
import Proofs.finrank_valuation_bound

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section section_name_23
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → witt_vector_over_Zp p)

def atom_to_submodule : move_type ι V → Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N)
  | .t z T θ => (comap_submodule_graded_ideal_witt_constructions dep _ (y z) (indicator_function_graded_ideal_witt_constructions T) (θ * N)).comap (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype
  | .c ω γ => (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype

def term_to_submodule : boolean_formula (move_type ι V) → Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N)
  | .atom a => atom_to_submodule p dep N y a
  | .sup x x' => term_to_submodule x ⊓ term_to_submodule x'
  | .inf x x' => term_to_submodule x ⊔ term_to_submodule x'

def normalized_rank_ratio (x x' : boolean_formula (move_type ι V)) : ℝ :=
  ((Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (term_to_submodule p dep N y x') : ℝ) -
    Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (term_to_submodule p dep N y x ⊓ term_to_submodule p dep N y x' : Submodule _ _)) /
    Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N)

def element_in_term_submodule (w : boolean_formula (move_type ι V)) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) : Prop :=
  ∃ h : Q ∈ filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N, (⟨Q, h⟩ : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ∈ term_to_submodule p dep N y w
end section_name_23

def wit_vector_polynomial_eval (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) :
    tree_lift_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def truncated_witt_component (n : ℕ) (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) :
    message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ Unit s → witt_vector_over_Zp p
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
    (v : message_type ι s (block_count_from_fintype ι n s k)) : diagram_energy_bounds ι κ Unit s → witt_vector_over_Zp p :=
  tree_lift_data.iterated_frobenius (fun l => n - node_weight_hilbert_nullstellensatz_core ι κ Unit n s l) (truncated_witt_component (s := s) (k := k) n z ρ pl v)
end values

section simple_implication_b
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def truncated_oval_component (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ Unit s → 𝓞 F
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
def truncated_exponent_component (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end simple_implication_b

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def axiom_distance_properties : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_over_Zp p) (x x' x'' : boolean_formula (move_type ι V)),
  x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) = (term_to_submodule p dep N y x).dualAnnihilator ∧
  normalized_eval_ratio p dep N y x x' = normalized_rank_ratio p dep N y x x' ∧
  0 ≤ normalized_eval_ratio p dep N y x x' ∧ normalized_eval_ratio p dep N y x x' ≤ 1 ∧
  (term_to_submodule p dep N y x' ≤ term_to_submodule p dep N y x → normalized_eval_ratio p dep N y x x' = 0) ∧
  normalized_eval_ratio p dep N y x x'' ≤ normalized_eval_ratio p dep N y x x' + normalized_eval_ratio p dep N y x' x'' ∧
  normalized_eval_ratio p dep N y x (x' ⊓ x'') ≤ normalized_eval_ratio p dep N y x x' + normalized_eval_ratio p dep N y x x'' ∧
  normalized_eval_ratio p dep N y (x ⊔ x') x'' ≤ normalized_eval_ratio p dep N y x x'' + normalized_eval_ratio p dep N y x' x''

def axiom_distance_lower_bound : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_over_Zp p) (v : V) (θ : ℝ) (x' : boolean_formula (move_type ι V)) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep),
  ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (θ * N), ∃ h : F * G ∈ filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N,
      (⟨F * G, h⟩ : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ∈ term_to_submodule p dep N y x') →
  (Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (θ * N)) : ℝ) /
      Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ≤
    normalized_eval_ratio p dep N y (.atom (.t v Finset.univ θ)) x'

def axiom_distance_monotone : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ)
    (y y' : ι → witt_vector_over_Zp p) (T T' : Finset ι) (θ : ℝ),
        (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y (indicator_function_graded_ideal_witt_constructions T) θ ≤ comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y' (indicator_function_graded_ideal_witt_constructions T') θ

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def degree_membership_lemma : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → pair_shift (κ := κ) (φ := Unit) (s := s) p n (map_stab p _ _ (X (pl j))) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) ∧
  ∀ B : grid_index_type (fun _ : κ => n), pair_shift (κ := κ) (φ := Unit) (s := s) p n
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (wit_vector_polynomial_eval p n ρ) (monomial B 1)) ∈
    weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k * degree_2 p 1 B)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def axiom_distance_evaluation_bound (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (witt_vector_over_Zp p))
        (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (tree_lift_data.iterated_frobenius (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : witt_vector_over_Zp p)) (Ξ l))
              (indicator_function_graded_ideal_witt_constructions T) (θ' + θ)) →
      ∀ z : Fin d → witt_vector_over_Zp p,
        Q ∈ comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (tree_lift_data.iterated_frobenius (fun l => n - dep l) fun l => eval z (Ξ l))
            (indicator_function_graded_ideal_witt_constructions T) θ'

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
open height_bound_monomial_system

def house_support_cardinality : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) →
        bounded_polynomial_condition_algebraic_number_theory_minkowski_3 k Q J ρ →
  log_house (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def witt_vector_frobenius_scalar : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_over_Zp p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → witt_vector_over_Zp p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : witt_vector_over_Zp p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : witt_vector_over_Zp p) ^ truncated_exponent_component (s := s) (k := k) n e pl v l *
      dual_truncated_witt_component (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))^[n - node_weight_hilbert_nullstellensatz_core ι κ Unit n s l]
        (σ (truncated_oval_component (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

namespace axiom_distance_properties

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem dim_sup_inf_formula (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem dim_monotone_submodule_codim_dimension_identities {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem codim_nonneg (A B : Submodule K W) : 0 ≤ relative_rank_complement A B := by
  have := dim_monotone_submodule_codim_dimension_identities (le_sup_right : B ≤ A ⊔ B)
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem codim_le_total_dim (A B : Submodule K W) : relative_rank_complement A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

omit [FiniteDimensional K W] in
theorem codim_eq_zero_of_le {A B : Submodule K W} (h : A ≤ B) : relative_rank_complement A B = 0 := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; rw [sup_eq_right.2 h, sub_self]

theorem codim_triangle_inequality (A B C : Submodule K W) : relative_rank_complement A C ≤ relative_rank_complement A B + relative_rank_complement B C := by
  have h1 := dim_sup_inf_formula (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (le_inf le_sup_right le_sup_left)
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem codim_inf_subadditive (A B C : Submodule K W) : relative_rank_complement A (B ⊓ C) ≤ relative_rank_complement A B + relative_rank_complement A C := by
  have h1 := dim_sup_inf_formula (A ⊔ B) (A ⊔ C)
  have h2 := dim_sup_inf_formula B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem distance_sup_subadditivity (A A' C : Submodule K W) : relative_rank_complement (A ⊔ A') C ≤ relative_rank_complement A C + relative_rank_complement A' C := by
  have h1 := dim_sup_inf_formula (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (le_inf le_sup_right le_sup_right)
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem codim_dual_annihilator (A A' : Submodule K W) :
    relative_rank_complement A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have h_finrank_sum_eq : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have finrank_dual_sum : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem div_add_right_mono {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one_of_le_codim_dimension_identities {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem eval_dual_annihilator_identity_codim_dimension_identities_3 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_over_Zp p) (x : boolean_formula (move_type ι V)) :
    x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) = (term_to_submodule p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊔ x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) =
      (term_to_submodule p dep N y x ⊓ term_to_submodule p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊓ x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) =
      (term_to_submodule p dep N y x ⊔ term_to_submodule p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end axiom_distance_properties

open axiom_distance_properties in
theorem distance_properties_holds : axiom_distance_properties := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) :=
      Nat.cast_nonneg _
  have he : ∀ w : boolean_formula (move_type ι V), w.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) =
      (term_to_submodule p dep N y w).dualAnnihilator :=
    eval_dual_annihilator_identity_codim_dimension_identities_3 p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold normalized_eval_ratio normalized_rank_ratio; rw [he, he, codim_dual_annihilator]
  · exact div_nonneg (codim_nonneg _ _) hd
  · exact div_le_one_of_le_codim_dimension_identities (codim_le_total_dim _ _) hd
  · intro h
    unfold normalized_eval_ratio
    rw [he, he, codim_eq_zero_of_le (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold normalized_eval_ratio; exact div_add_right_mono (codim_triangle_inequality _ _ _) hd
  · unfold normalized_eval_ratio
    exact div_add_right_mono (by
      show relative_rank_complement _ (x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊓ x''.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) ≤ _
      exact codim_inf_subadditive _ _ _) hd
  · unfold normalized_eval_ratio
    exact div_add_right_mono (by
      show relative_rank_complement (x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊔ x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) _ ≤ _
      exact distance_sup_subadditivity _ _ _) hd

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

namespace axiom_distance_lower_bound
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → witt_vector_over_Zp p}

omit [Fintype ι] in
theorem eval_le_dual_annihilator (x : boolean_formula (move_type ι V)) :
    x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ≤ (term_to_submodule p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊔ x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ≤
      (term_to_submodule p dep N y x ⊓ term_to_submodule p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊓ x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ≤
      (term_to_submodule p dep N y x ⊔ term_to_submodule p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem map_subtype_le_eval_annihilator (x : boolean_formula (move_type ι V)) :
    (term_to_submodule p dep N y x).map (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype ≤
      coannihilator_map_to_series p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) := by
  have h := coannihilator_order_reversing.1 (eval_le_dual_annihilator (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (term_to_submodule p dep N y x).dualAnnihilator =
      dual_annihilator_of_submodule p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N ((term_to_submodule p dep N y x).map
                                    (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype) := by
    rw [dual_annihilator_of_submodule, Submodule.comap_map_eq_of_injective (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).injective_subtype]
  rw [e, coannihilator_galois_upper]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem atom_eval_formula (v : V) (θ : ℝ) :
    (boolean_formula.atom (move_type.t v Finset.univ θ) : boolean_formula (move_type ι V)).eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) =
      dual_annihilator_of_submodule p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y v) (indicator_function_graded_ideal_witt_constructions Finset.univ) (θ * N)) :=
  rfl

end axiom_distance_lower_bound

open axiom_distance_lower_bound in
theorem rank_ratio_bound_holds : axiom_distance_lower_bound := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (θ * N),
      F * Q ∈ coannihilator_map_to_series p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype) hA
    exact map_subtype_le_eval_annihilator x' hm
  have key := finrank_bound_via_valuation (N := N) (b := x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) (θ := θ * N) hF hb
  rw [← atom_eval_formula (N := N) (y := y) v θ] at key
  rw [normalized_eval_ratio]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

end

end
