import Mathlib
import Proofs.annihilator_submodule_monomials
import Proofs.prime_ideal_avoidance
import Proofs.cross_product_omega_span
import Proofs.germ_ring_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_degree_and_diophantine_approximation

open Filter NumberField IsDedekindDomain abc_analytic_foundation elliptic_torsion_conjecture roth_type_height_bounds
open ideal_geometry_conjectures.Z (hyp height_growth_analytic unit_interval diophantine_bound_condition)

noncomputable section

structure Base : Prop where
  box_power : symmetry_condition
  box_scalar_multiple : etale_lifting
  card_le_two_pow_threshold : uniform_bounded_choice
  complex_expression_le_bound : galois_sum_bound_prop
  bound_le_two_pow_threshold : completion_graph_closure
  poly_struct_invariance : polynomial_structure_invariance
  p_adic_quotient_comp : p_adic_quotient_completion
  ext : field_extension_lift_root_data
  res : all_embeddings_extend
  embed_single_coord : transcendence_degree_lower_bound_roth_type_height_bounds
  p1 : poly_q
  p2 : lie_adjoint_and_bilinear_forms
  main_composite_result_height_bounds : matrix_bound_from_data
  primrec2_pair_fst : least_value_vanishing
  prime_bound : discriminant_log_bound_local_ring_discriminant
  zmod4_eval_ring_hom : roth_type_height_bounds.asymptotic_height_bound
  etale_lifting_2 : roth_type_height_bounds.slice_height_bound
  t2 : roth_type_height_bounds.iterated_tower_bounds
  bound_on_bind_one_pow_height_bound_parameters : roth_type_height_bounds.approximation_hypotheses_valuation_definitions

open Classical in
def relation_submodule {α : Type} (natural_params_struct : α → Prop) (R : α → α → Prop) : Submodule ℤ (α → ℤ) :=
  Submodule.span ℤ ({v | ∃ i, natural_params_struct i ∧ v = Pi.single i 1} ∪
    {v | ∃ i k, R i k ∧ v = Pi.single i 1 - Pi.single k 1})

def finitely_generated_submodule {α : Type} (T : Finset α) : Submodule ℤ (α → ℤ) := relation_submodule (fun i => i ∈ T) fun i k => i = k

def transcendence_submodule {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  relation_submodule (fun i => is_algebraic_conjugate (x i)) fun i k => ∃ N, j_related_by_hecke N (x i) (x k)

def algebraic_independence_submodule {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  relation_submodule (fun i => IsAlgebraic ℚ (x i)) fun i k => ∃ N, j_related_by_hecke N (x i) (x k)

def eventually_related {α : Type} (x : ℕ → α → ℂ) (i k : α) : Prop := ∃ N, ∀ᶠ m in hyp, j_related_by_hecke N (x m i) (x m k)

def constant_eventually_submodule {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  relation_submodule (fun i => ∃ c, is_algebraic_conjugate c ∧ ∀ᶠ m in hyp, x m i = c) (eventually_related x)

def algebraic_eventually_submodule {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  relation_submodule (fun i => ∀ᶠ m in hyp, IsAlgebraic ℚ (x m i)) (eventually_related x)

def cast_to_complex {α : Type} (x : α → algebraic_closure_Q_galois_stabilizer_arithmetic) : α → ℂ := fun i => (x i : ℂ)

def probability_x {F α ι : Type} (x : ℕ → α → F) (y : ℕ → ι → F) : ℕ → α ⊕ ι → F := fun m => Sum.elim (x m) (y m)

def valuation_shifted_count {a n : ℕ} (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (m : ℕ) : ℕ := bound_sum_involving_T6 (probability_x x y m) + 2
def two_pow_le_T_function {a n : ℕ} (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (m : ℕ) : ℝ := mackey_prime_characteristic (x m) + mackey_prime_characteristic (y m)

def main_inequality_statement_transcendence_degree_and_diophantine_approximation (a n : ℕ) : Prop :=
  ∀ (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ m, injective_family_def (y m)) → constant_eventually_submodule (fun m => cast_to_complex (x m)) = ⊥ →
    eventually_zero_module y = ⊥ → ∀ᶠ m in hyp, submodule_rank_roth_type_height_bounds (transcendence_submodule (cast_to_complex (x m))) + submodule_rank_roth_type_height_bounds (relation_module (y m)) ≤ specialized_dimension ℚ (succ_from_bound (probability_x x y))

def strict_height_increase_condition {a n : ℕ} (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ (T : Finset (Fin a)) (k : ℕ) (b : Fin k → Fin n → ℤ), (T ≠ Finset.univ ∨ k < n) →
    LinearIndependent ℤ b → ∀ᶠ m in hyp, specialized_dimension ℚ (succ_from_bound (probability_x x y)) + T.card + k <
      specialized_dimension ℚ (succ_from_bound (probability_x (fun m (i : T) => x m i) fun m => power_sum_product_bound b (y m))) + submodule_rank_roth_type_height_bounds (finitely_generated_submodule T ⊔ transcendence_submodule (cast_to_complex (x m))) +
        submodule_rank_roth_type_height_bounds (Submodule.span ℤ (Set.range b) ⊔ relation_module (y m))

def hypothesis_bundle_transcendence_degree_and_diophantine_approximation {a n : ℕ} (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  0 < a + n ∧ (∀ m, injective_family_def (y m)) ∧ constant_eventually_submodule (fun m => cast_to_complex (x m)) = ⊥ ∧ eventually_zero_module y = ⊥ ∧ strict_height_increase_condition x y

def diophantine_constants_exist : Prop := ∃ c κ : ℝ, diophantine_bound_condition c κ

open Classical in
def height_bound_implications : Prop :=
  ∀ (α : Type) [Fintype α] (natural_params_struct : α → Prop) (R : α → α → Prop), Equivalence R →
    (∀ i k, R i k → natural_params_struct i → natural_params_struct k) →
    (∀ v : α → ℤ, v ∈ relation_submodule natural_params_struct R ↔ ∀ i, ¬ natural_params_struct i → ∑ k ∈ Finset.univ.filter (fun k => R i k), v k = 0) ∧
    (∃ T : Finset α, (∀ i ∈ T, ¬ natural_params_struct i) ∧ (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) ∧
      ∀ i, ¬ natural_params_struct i → ∃ k ∈ T, R k i) ∧
    (∀ T : Finset α, (∀ i ∈ T, ¬ natural_params_struct i) → (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) →
      T.card + submodule_rank_roth_type_height_bounds (relation_submodule natural_params_struct R) ≤ Fintype.card α) ∧
    (∀ T : Finset α, (∀ i, ¬ natural_params_struct i → ∃ k ∈ T, R k i) → Fintype.card α ≤ T.card + submodule_rank_roth_type_height_bounds (relation_submodule natural_params_struct R)) ∧
    ∀ T : Finset α, submodule_rank_roth_type_height_bounds (finitely_generated_submodule T) = T.card ∧
      finitely_generated_submodule T ⊔ relation_submodule natural_params_struct R = relation_submodule (fun i => natural_params_struct i ∨ ∃ k ∈ T, R k i) R ∧
      submodule_rank_roth_type_height_bounds (finitely_generated_submodule T ⊓ relation_submodule natural_params_struct R) = submodule_rank_roth_type_height_bounds (relation_submodule (fun i : T => natural_params_struct i) fun i k : T => R i k)

def axiomatization_bundle : Prop :=
  (∀ x : ℂ, j_related_by_hecke 1 x x) ∧ (∀ N x y, j_related_by_hecke N x y → j_related_by_hecke N y x ∧ 1 ≤ N ∧ (is_algebraic_conjugate x ↔ is_algebraic_conjugate y) ∧
    (IsAlgebraic ℚ x ↔ IsAlgebraic ℚ y)) ∧
  (∀ N M x y w, j_related_by_hecke N x y → j_related_by_hecke M y w → ∃ K ≤ N * M, j_related_by_hecke K x w) ∧
  (∀ N x, {y | j_related_by_hecke N x y}.Finite ∧ {y | j_related_by_hecke N x y}.ncard ≤ N ^ 4) ∧
  (∀ x, (is_algebraic_conjugate x ↔ ∃ N, 2 ≤ N ∧ j_related_by_hecke N x x) ∧ (is_algebraic_conjugate x → IsAlgebraic ℚ x)) ∧
  (∀ N, 2 ≤ N → {x | j_related_by_hecke N x x}.Finite) ∧
  (∀ (σ : atom_collection) (x y : algebraic_closure_Q_galois_stabilizer_arithmetic) (N : ℕ), (j_related_by_hecke N (σ x : algebraic_closure_Q_galois_stabilizer_arithmetic) (σ y : algebraic_closure_Q_galois_stabilizer_arithmetic) ↔ j_related_by_hecke N x y) ∧
    (is_algebraic_conjugate (σ x : algebraic_closure_Q_galois_stabilizer_arithmetic) ↔ is_algebraic_conjugate x)) ∧
  ∀ (α : Type) [Fintype α] (x : ℕ → α → ℂ), Equivalence (eventually_related x) ∧
    (∀ i k, eventually_related x i k → (∃ c, is_algebraic_conjugate c ∧ ∀ᶠ m in hyp, x m i = c) → ∃ c, is_algebraic_conjugate c ∧ ∀ᶠ m in hyp, x m k = c) ∧
    (∀ᶠ m in hyp, constant_eventually_submodule x ≤ transcendence_submodule (x m)) ∧ ∀ᶠ m in hyp, algebraic_eventually_submodule x ≤ algebraic_independence_submodule (x m)

def pairwise_relation_polynomial : Prop :=
  ∃ (c : ℕ) (Φ : ℕ → MvPolynomial (Fin 2) ℤ), ∀ N, 1 ≤ N → elliptic_torsion_conjecture.G.low_rank_decomposition_circuit_complexity_encoding_3 (Φ N) ((N + 1) ^ c) ∧
    (∀ x y : ℂ, MvPolynomial.aeval ![x, y] (Φ N) = 0 ↔ j_related_by_hecke N x y) ∧
    ∀ (E : Type) [Field E] [CharZero E] (u v : E), MvPolynomial.aeval ![u, v] (Φ N) = 0 →
      IsAlgebraic (IntermediateField.adjoin ℚ {u}) v

def projective_three_points : Prop :=
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (P : ι → E) (c : κ → E),
    (∀ l, c l ∈ IntermediateField.adjoin ℚ (Set.range P)) →
    (∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range p)) (c l)) →
      specialized_dimension C (Sum.elim p P) + specialized_dimension ℚ c ≤ specialized_dimension C p + specialized_dimension ℚ P) ∧
  ∀ (E E' α ι τ κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype α] [Fintype ι]
    [Fintype τ] [Fintype κ] (x : α → E) (y : ι → E) (x' : α → E') (y' : ι → E') (f : τ → α)
    (b : κ → ι → ℤ), injective_family_def y → injective_family_def y' → (∀ G : MvPolynomial (α ⊕ ι) ℤ,
      MvPolynomial.aeval (Sum.elim x y) G = 0 ↔ MvPolynomial.aeval (Sum.elim x' y') G = 0) →
      specialized_dimension ℚ (Sum.elim (x ∘ f) (power_sum_product_bound b y)) = specialized_dimension ℚ (Sum.elim (x' ∘ f) (power_sum_product_bound b y')) ∧
        specialized_dimension ℚ (Sum.elim x y) = specialized_dimension ℚ (Sum.elim x' y')

def bilinear_trace_bound : Prop :=
  (diophantine_constants_exist → ∃ j : ℕ, ∀ (ι : Type) [Fintype ι] (P : ι → algebraic_closure_Q_galois_stabilizer_arithmetic) (i k : ι),
    (∀ N, ¬ is_algebraic_conjugate (P i) → j_related_by_hecke N (P i) (P k) → N ≤ (bound_sum_involving_T6 P + 2) ^ j) ∧
    (is_algebraic_conjugate (P i) → weighted_sum_sieve_parameters_and_approximation (P i) ≤ ((bound_sum_involving_T6 P : ℝ) + 2) ^ j ∧ ∃ N, 2 ≤ N ∧ N ≤ (bound_sum_involving_T6 P + 2) ^ j ∧ j_related_by_hecke N (P i) (P i))) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (l : F), l ≠ 0 → l ≠ 1 →
    weighted_sum_sieve_parameters_and_approximation (ideal_geometry_conjectures.S.j_invariant_like l) ≤ 20 * (weighted_sum_sieve_parameters_and_approximation l + 1) ∧ weighted_sum_sieve_parameters_and_approximation l ≤ 100 * (weighted_sum_sieve_parameters_and_approximation (ideal_geometry_conjectures.S.j_invariant_like l) + 1)

def upper_sub : Prop := relative_Roth_type_statement → diophantine_constants_exist

def base_implies_theta_expansion : Prop := Base → projective_three_points
def base_implies_triple : Prop := Base → axiomatization_bundle → pairwise_relation_polynomial → bilinear_trace_bound
def base_implies_a_to_b : Prop := Base → upper_sub

def derivation_transcendence_bound_transcendence_degree_and_diophantine_approximation : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (t P Q R : τ → F) (η : ι → F) (c : L → ι → C)
      (w : L → F), (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) → injective_family_def η →
      (∀ lam : L → C, (∑ l, lam l • c l) ∈ extension_of_scalars_roth_type_height_bounds C (annihilator_submodule_over_extension C η) → lam = 0) →
      (∀ l, D (w l) = ∑ i, c l i • (D (η i) / η i)) → (Nonempty τ ∨ ∃ i, D (η i) ≠ 0) →
      Fintype.card τ + Fintype.card L + 1 ≤ specialized_dimension C (Sum.elim t w) + specialized_dimension C (Sum.elim (ideal_geometry_conjectures.append_five Q R) η) ∨
        ∃ i k : τ, i ≠ k ∧ ideal_geometry_conjectures.rank_in_subset C ({t i, t k} : Set F) ≤ 1 ∧
          ideal_geometry_conjectures.rank_in_subset C ({ideal_geometry_conjectures.append_five Q R i, ideal_geometry_conjectures.append_five Q R k} : Set F) ≤ 1

instance analytic_subring_is_integral_domain_transcendence_degree_and_diophantine_approximation : IsDomain height_growth_analytic := ideal_geometry_conjectures.Z.germ_properties.analytic_subring_integral_domain

abbrev universal_condition : Type := FractionRing height_growth_analytic

def toM {κ : Type} (f : κ → height_growth_analytic) : κ → universal_condition := fun i => algebraMap height_growth_analytic universal_condition (f i)

def algebraic_element (f : height_growth_analytic) : Prop := ∃ c : ℂ, ∀ s : unit_interval, (f : unit_interval → ℂ) s = c

def proper_analytic_action_data {α ι : Type} (z x : α → height_growth_analytic) (w η : ι → height_growth_analytic) : Prop :=
  (∀ i (s : unit_interval), 0 < ((z i : unit_interval → ℂ) s).im ∧ (x i : unit_interval → ℂ) s = ideal_geometry_conjectures.upper_half_part ((z i : unit_interval → ℂ) s)) ∧
    ∀ j (s : unit_interval), (η j : unit_interval → ℂ) s = ideal_geometry_conjectures.F.e_anticommutation ((w j : unit_interval → ℂ) s)

def asymptotic_transcendence_bound : Prop :=
  ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (z x : ℕ → τ → height_growth_analytic) (w η : ℕ → ι → height_growth_analytic)
    (c : L → ι → ℤ), (∀ᶠ m in hyp, proper_analytic_action_data (z m) (x m) (w m) (η m) ∧ ∀ i, ¬ algebraic_element (z m i)) →
    (∀ i k N, i ≠ k → ¬ ∀ᶠ m in hyp, ∀ s : unit_interval, j_related_by_hecke N ((x m i : unit_interval → ℂ) s) ((x m k : unit_interval → ℂ) s)) →
    (∀ lam : L → ℤ, (∀ᶠ m in hyp, algebraic_element (∑ j, (∑ l, lam l * c l j) • w m j)) → lam = 0) →
    (Nonempty τ ∨ ∃ j, ∀ᶠ m in hyp, ¬ algebraic_element (w m j)) →
      Fintype.card τ + Fintype.card L + 1 ≤
        germ_transcendence_degree_roth_type_height_bounds ℂ (fun m => toM (Sum.elim (z m) fun l => ∑ j, c l j • w m j)) +
          germ_transcendence_degree_roth_type_height_bounds ℂ (fun m => toM (Sum.elim (x m) (η m)))

def lifting_specialization_existence : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : α → ℂ) (y : ι → ℂ) (I : Finset (α ⊕ ι)), injective_family_def y →
    AlgebraicIndependent algebraic_closure_Q_galois_stabilizer_arithmetic (fun i : I => Sum.elim ξ y i) →
    (∀ i, IsAlgebraic (IntermediateField.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range fun i : I => Sum.elim ξ y i))
      (Sum.elim ξ y i)) →
    ∃ (z x : α → height_growth_analytic) (w η : ι → height_growth_analytic), proper_analytic_action_data z x w η ∧
      (∀ G : MvPolynomial (α ⊕ ι) algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ s : unit_interval, MvPolynomial.aeval
        (fun i => ((Sum.elim x η i : height_growth_analytic) : unit_interval → ℂ) s) G = 0) ↔ MvPolynomial.aeval (Sum.elim ξ y) G = 0) ∧
      (∀ i ∈ I, ∃ u v : ℂ, ∀ s : unit_interval, ((Sum.elim z w i : height_growth_analytic) : unit_interval → ℂ) s = u + v * ((s : ℝ) : ℂ)) ∧
      (∀ i, algebraic_element (z i) ↔ IsAlgebraic ℚ (ξ i)) ∧ ∀ b : ι → ℤ, algebraic_element (∑ j, b j • w j) ↔ b ∈ annihilator_submodule_over_extension algebraic_closure_Q_galois_stabilizer_arithmetic y

def asymptotic_degree_inequality_transcendence_degree_and_diophantine_approximation : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, injective_family_def (η m)) →
    ∀ᶠ m in hyp, submodule_rank_roth_type_height_bounds (algebraic_independence_submodule (ξ m)) + submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension algebraic_closure_Q_galois_stabilizer_arithmetic (η m)) + specialized_dimension algebraic_closure_Q_galois_stabilizer_arithmetic (probability_x ξ η m) ≤
      submodule_rank_roth_type_height_bounds (algebraic_eventually_submodule ξ) + submodule_rank_roth_type_height_bounds (eventually_algebraic_module algebraic_closure_Q_galois_stabilizer_arithmetic η) + germ_transcendence_degree_roth_type_height_bounds algebraic_closure_Q_galois_stabilizer_arithmetic (probability_x ξ η)

def base_implies_derivation_bound : Prop := Base → derivation_transcendence_bound_transcendence_degree_and_diophantine_approximation
def base_implies_derivation_to_asymptotic : Prop := Base → derivation_transcendence_bound_transcendence_degree_and_diophantine_approximation → asymptotic_transcendence_bound
def base_implies_lifting : Prop := Base → lifting_specialization_existence
def main_implication_chain_prop_transcendence_degree_and_diophantine_approximation : Prop := Base → height_bound_implications → axiomatization_bundle → pairwise_relation_polynomial → asymptotic_transcendence_bound → lifting_specialization_existence → asymptotic_degree_inequality_transcendence_degree_and_diophantine_approximation

def exp_half_product : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ a' n', a' + n' < a + n → main_inequality_statement_transcendence_degree_and_diophantine_approximation a' n') →
    (∀ m, injective_family_def (y m)) → constant_eventually_submodule (fun m => cast_to_complex (x m)) = ⊥ → eventually_zero_module y = ⊥ →
    (∀ᶠ m in hyp, specialized_dimension ℚ (succ_from_bound (probability_x x y)) < submodule_rank_roth_type_height_bounds (transcendence_submodule (cast_to_complex (x m))) + submodule_rank_roth_type_height_bounds (relation_module (y m))) → hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y

def int_2x2_matrix : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y →
    (∀ σ : ℕ → atom_collection, hypothesis_bundle_transcendence_degree_and_diophantine_approximation (fun m => conjugate_clm (σ m) (x m)) fun m => conjugate_clm (σ m) (y m)) ∧
    (∀ L : ℕ, ∀ᶠ m in hyp, nondegenerate_pairing (y m) L) ∧
    (∀ᶠ m in hyp, ∀ l, is_algebraic_conjugate (x m l) ∨ ∃ l', l' ≠ l ∧ ∃ N, j_related_by_hecke N (x m l) (x m l')) ∧
    ∀ theta_nonvanishing_bound : ℕ, ∀ᶠ m in hyp, ∀ l l' N, abc_analytic_foundation.root_coefficient_relations N (cast_to_complex (x m)) l l' → theta_nonvanishing_bound < N

def limit_height_properties : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y →
    ∀ B : Submodule ℤ (Fin n → ℤ), submodule_rank_roth_type_height_bounds B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin a ⊕ Fin k) ℤ), (∀ l, b l ∈ B) ∧
      (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (Sum.elim (x m) (power_sum_product_bound b (y m))) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (Sum.elim (x m) (power_sum_product_bound b (y m))) (g i) * extended_model (α i) (y m) = 0

def intermediate_implication_1 : Prop := Base → height_bound_implications → axiomatization_bundle → exp_half_product
def intermediate_implication_2 : Prop := Base → height_bound_implications → axiomatization_bundle → projective_three_points → int_2x2_matrix
def intermediate_implication_3 : Prop := Base → height_bound_implications → projective_three_points → limit_height_properties

def height_data_structure_ultrafilter_limit_independence {a c : ℕ} (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a)) (x : Fin a → ℂ) : Prop :=
  (∀ i ∈ T, ¬ is_algebraic_conjugate (x i)) ∧ (∀ i ∈ T, ∀ k ∈ T, (∃ N, j_related_by_hecke N (x i) (x k)) → i = k) ∧
    (∀ e, ((pp e).1 = (pp e).2 ∧ is_algebraic_conjugate (x (pp e).1)) ∨
      ((pp e).1 ∈ T ∧ (pp e).2 ∉ T ∧ ∃ N, j_related_by_hecke N (x (pp e).1) (x (pp e).2))) ∧
    ∀ l, l ∉ T → ∃ e, (pp e).2 = l

open Classical in
def transcendence_measure_condition {a n : ℕ} (x : Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (ξ : Fin a → ℂ) (η : Fin n → ℂ) : Prop :=
  (∀ G : MvPolynomial (Fin a ⊕ Fin n) algebraic_closure_Q_galois_stabilizer_arithmetic, MvPolynomial.aeval (Sum.elim ξ η) G = 0 →
    MvPolynomial.aeval (Sum.elim x y) G = 0) ∧ 0 < specialized_dimension algebraic_closure_Q_galois_stabilizer_arithmetic (Sum.elim ξ η) ∧
  submodule_rank_roth_type_height_bounds (finitely_generated_submodule (Finset.univ.filter fun i => IsAlgebraic ℚ (ξ i)) ⊔ transcendence_submodule (cast_to_complex x)) + submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension algebraic_closure_Q_galois_stabilizer_arithmetic η ⊔ relation_module y) ≤
    submodule_rank_roth_type_height_bounds (algebraic_independence_submodule ξ) + submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension algebraic_closure_Q_galois_stabilizer_arithmetic η) + specialized_dimension algebraic_closure_Q_galois_stabilizer_arithmetic (Sum.elim ξ η)

def main_rank_bound : Prop :=
  ∀ (a n c c' : ℕ) (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a))
    (ValuationDivisibilityCondition : Finset (MvPolynomial (ideal_geometry_conjectures.multivariate_system_framework.sum_index_type a n) ℂ)) (b : Fin c' → Fin n → ℤ) (p : ideal_geometry_conjectures.multivariate_system_framework.sum_index_type a n → ℂ)
    (x : Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), ideal_geometry_conjectures.multivariate_system_framework.analytic_degeneration_multivariate_system_framework pp ValuationDivisibilityCondition b p → ideal_geometry_conjectures.multivariate_system_framework.unit_is_type_fn p = Sum.elim (cast_to_complex x) (cast_to_complex y) →
    height_data_structure_ultrafilter_limit_independence pp T (cast_to_complex x) → (∀ v ∈ relation_module y, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) →
      ∃ (ξ : Fin a → ℂ) (η : Fin n → ℂ), injective_family_def η ∧ (∀ G ∈ ValuationDivisibilityCondition, MvPolynomial.eval (Sum.elim ξ η) G = 0) ∧
        transcendence_measure_condition x y ξ η

def zero_sum_existence : Prop :=
  ∀ a n : ℕ, ∃ j : ℕ, ∀ (c c' S : ℕ) (pp : Fin c → Fin a × Fin a)
    (ValuationDivisibilityCondition : Finset (MvPolynomial (ideal_geometry_conjectures.multivariate_system_framework.sum_index_type a n) ℂ)) (b : Fin c' → Fin n → ℤ) (x : Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic)
    (y : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), 2 ≤ S → injective_family_def y → bound_sum_involving_T6 (Sum.elim x y) ≤ S → mackey_prime_characteristic x + mackey_prime_characteristic y ≤ S →
    (∀ e, ∃ N ≤ S, abc_analytic_foundation.root_coefficient_relations N (cast_to_complex x) (pp e).1 (pp e).2) → (∀ l, extended_model (b l) y = 1 ∧ ∀ i, |b l i| ≤ (S : ℤ)) →
    (∀ G ∈ ValuationDivisibilityCondition, MvPolynomial.eval (Sum.elim (cast_to_complex x) (cast_to_complex y)) G = 0) →
      ∃ ζ : ideal_geometry_conjectures.multivariate_system_framework.sum_index_type a n → ℂ, ideal_geometry_conjectures.multivariate_system_framework.unit_is_type_fn ζ = Sum.elim (cast_to_complex x) (cast_to_complex y) ∧
        ∃ d : ideal_geometry_conjectures.multivariate_system_framework.matrix_linear_index_type c c' → ℤ, ideal_geometry_conjectures.multivariate_system_framework.bounded_mixture_condition pp ValuationDivisibilityCondition ((S : ℝ) ^ j) b d ζ

def asymptotic_approximation_condition {a n : ℕ} (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∃ (σ : ℕ → atom_collection) (ξ : ℕ → Fin a → ℂ) (η : ℕ → Fin n → ℂ), (∀ m, injective_family_def (η m)) ∧
    (∀ G : MvPolynomial (Fin a ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (probability_x x y m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (probability_x ξ η m) G = 0) ∧
    ∀ᶠ m in hyp, transcendence_measure_condition (conjugate_clm (σ m) (x m)) (conjugate_clm (σ m) (y m)) (ξ m) (η m)

def ring_hom_commutes : Prop :=
  diophantine_constants_exist → ∀ (a n : ℕ) (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y →
    (∃ j : ℕ, ∀ᶠ m in hyp, two_pow_le_T_function x y m ≤ (valuation_shifted_count x y m : ℝ) ^ j) → asymptotic_approximation_condition x y

def small_height_null_vector : Prop := ∀ (a n : ℕ) (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y → asymptotic_approximation_condition x y → False

def intermediate_implication_4 : Prop := Base → axiomatization_bundle → zero_sum_existence
def lemma_chain_one : Prop := Base → height_bound_implications → axiomatization_bundle → pairwise_relation_polynomial → asymptotic_transcendence_bound → main_rank_bound
def lemma_chain_two : Prop := Base → height_bound_implications → axiomatization_bundle → bilinear_trace_bound → int_2x2_matrix → zero_sum_existence → main_rank_bound → ideal_geometry_conjectures.multivariate_system_framework.pigeonhole_analytic_degeneration → ring_hom_commutes
def lemma_chain_three : Prop := Base → height_bound_implications → axiomatization_bundle → projective_three_points → pairwise_relation_polynomial → int_2x2_matrix → asymptotic_degree_inequality_transcendence_degree_and_diophantine_approximation → small_height_null_vector

def asymptotic_height_bound_integral : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → ι → algebraic_closure_Q_galois_stabilizer_arithmetic) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    (∀ m, injective_family_def (y m)) → ∃ (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, injective_family_def (η m)) ∧
      (∀ G : MvPolynomial (α ⊕ ι) ℤ,
        MvPolynomial.aeval (succ_from_bound (probability_x ξ η)) G = 0 ↔ MvPolynomial.aeval (succ_from_bound (probability_x x y)) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, (∀ b : ι → ℤ, (∀ i, |b i| ≤ (X m : ℤ) ^ j) →
        (extended_model b (y m) = 1 → extended_model b (η m) = 1) ∧ (b ∈ annihilator_submodule_over_extension algebraic_closure_Q_galois_stabilizer_arithmetic (η m) → weighted_sum_sieve_parameters_and_approximation (extended_model b (y m)) ≤ (X m : ℝ) ^ j')) ∧
        (∀ i k N, N ≤ X m ^ j → (j_related_by_hecke N (x m i) (x m k) ↔ j_related_by_hecke N (ξ m i) (ξ m k))) ∧
        ∀ i, IsAlgebraic ℚ (ξ m i) → weighted_sum_sieve_parameters_and_approximation (x m i) ≤ (X m : ℝ) ^ j'

def existence_of_A_with_combined_property : Prop :=
  diophantine_constants_exist → ∀ (a n : ℕ) (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (A : ℕ → Fin n → Fin n → ℤ)
    (σ : ℕ → ℕ → atom_collection), hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y → Proj y (valuation_shifted_count x y) A →
    (∀ k m, power_sum_product_bound (A m) (conjugate_clm (σ k m) (y m)) = power_sum_product_bound (A m) (y m)) →
      ∃ i, 1 ≤ i ∧ i ≤ a + n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        ratio_height_bound_roth_type_height_bounds (valuation_shifted_count x y) (fun k m => conjugate_clm (σ k m) (y m)) i r φ j m (conjugate_clm (σ i m) (y m)) ∧
        ∀ l, weighted_sum_sieve_parameters_and_approximation (x m l) ≤ (valuation_shifted_count x y m : ℝ) ^ j ∨
          ∃ k < i, ∃ l', ∃ N ≤ r, j_related_by_hecke N (σ k m (x m l') : algebraic_closure_Q_galois_stabilizer_arithmetic) (σ i m (x m l) : algebraic_closure_Q_galois_stabilizer_arithmetic)

def ratio_bound_step : Prop :=
  diophantine_constants_exist → ∀ (a n : ℕ) (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (A : ℕ → Fin n → Fin n → ℤ), hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y →
    Proj y (valuation_shifted_count x y) A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : atom_collection → Fin (t0 + 1), ∀ σ τ : atom_collection,
      power_sum_product_bound (A m) (conjugate_clm σ (y m)) = power_sum_product_bound (A m) (y m) → power_sum_product_bound (A m) (conjugate_clm τ (y m)) = power_sum_product_bound (A m) (y m) → cl σ = cl τ →
        (∀ l, weighted_sum_sieve_parameters_and_approximation (σ (y m l) / τ (y m l)) ≤ (valuation_shifted_count x y m : ℝ) ^ j) ∧
          ∀ l, weighted_sum_sieve_parameters_and_approximation (x m l) ≤ (valuation_shifted_count x y m : ℝ) ^ j ∨ σ (x m l) = τ (x m l)

def bounded_shift_set {a n : ℕ} (x : Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y u : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (Y : ℝ) : Set (Fin a ⊕ Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) :=
  (fun σ => conjugate_clm σ (Sum.elim x y)) ''
    {σ | σ ∈ stabilizer_of_fixed_point y u Y ∧ ∀ (τ : atom_collection) (l : Fin a), weighted_sum_sieve_parameters_and_approximation (x l) ≤ Y → σ (τ (x l)) = τ (x l)}

def bounded_cardinality : Prop :=
  diophantine_constants_exist → ∀ (a n : ℕ) (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (A : ℕ → Fin n → Fin n → ℤ), hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y →
    Proj y (valuation_shifted_count x y) A → ∃ μ ring_int_embedding : ℕ, ∀ᶠ m in hyp, ∀ Y : ℝ, (valuation_shifted_count x y m : ℝ) ^ ring_int_embedding ≤ Y →
      (bounded_shift_set (x m) (y m) (power_sum_product_bound (A m) (y m)) Y).ncard ≤ μ

def theorem_hypotheses_variant_a : Prop := Base → axiomatization_bundle → pairwise_relation_polynomial → asymptotic_height_bound_integral
def prop_multi_hypothesis_chain_six : Prop := Base → height_bound_implications → axiomatization_bundle → projective_three_points → bilinear_trace_bound → pairwise_relation_polynomial → asymptotic_degree_inequality_transcendence_degree_and_diophantine_approximation → int_2x2_matrix → asymptotic_height_bound_integral → existence_of_A_with_combined_property
def theorem_hypotheses_variant_c : Prop := Base → axiomatization_bundle → existence_of_A_with_combined_property → ratio_bound_step
def theorem_hypotheses_variant_d : Prop := Base → limit_height_properties → ratio_bound_step → bounded_cardinality

def galois_sum_bound : Prop :=
  ∀ kappa_abs_sum : ℕ, 1024 ≤ kappa_abs_sum → ∃ M : ℕ, ∀ (lam x' : algebraic_closure_Q_galois_stabilizer_arithmetic) (N : ℕ), lam ≠ 0 → lam ≠ 1 →
    ¬ is_algebraic_conjugate (ideal_geometry_conjectures.S.j_invariant_like lam : algebraic_closure_Q_galois_stabilizer_arithmetic) → j_related_by_hecke N (ideal_geometry_conjectures.S.j_invariant_like lam : algebraic_closure_Q_galois_stabilizer_arithmetic) x' → (M : ℝ) < weighted_sum_sieve_parameters_and_approximation lam → M < N →
    ∃ variety_of_ideal : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ (product_finite_type : Type) [Field product_finite_type] [NumberField product_finite_type] [IsGalois ℚ product_finite_type] (φ : product_finite_type →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
      (K : IntermediateField ℚ product_finite_type) (l l' : K) (μ : ℕ) (H : Subgroup (product_finite_type ≃ₐ[ℚ] product_finite_type)),
      (∀ z ∈ variety_of_ideal, z ∈ Set.range φ) → φ l = lam → φ l' = x' → K.fixingSubgroup ≤ H →
      K.fixingSubgroup.relIndex H ≤ μ → ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∈ T, v.valuation K l = 1 ∧ v.valuation K (1 - l) = 1 ∧
          (∃ p : ℕ, p.Prime ∧ M < p ∧ ¬ p ∣ 6 * N ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
          ∃ w : HeightOneSpectrum (𝓞 product_finite_type), w.asIdeal.LiesOver v.asIdeal ∧
            ∃ σ ∈ H, σ ∈ Ideal.inertia (product_finite_type ≃ₐ[ℚ] product_finite_type) w.asIdeal ∧ σ (l : product_finite_type) ≠ (l : product_finite_type)) →
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (μ : ℝ) ^ 2 *
          ((10 * (weighted_sum_sieve_parameters_and_approximation lam + 1) + 50 * Real.log (6 * N)) / kappa_abs_sum + M)

def s_unit_equation_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (l l' : K) (N : ℕ), l ≠ 0 → l ≠ 1 →
    ¬ is_algebraic_conjugate (φ (ideal_geometry_conjectures.S.j_invariant_like l)) → j_related_by_hecke N (φ (ideal_geometry_conjectures.S.j_invariant_like l)) (φ l') →
      height_bound_for_family K ![l, 1 - l] (Real.log (2 * N) +
        24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * (weighted_sum_sieve_parameters_and_approximation l + 1) + 20 * Real.log (2 * N)))

def intermediate_field_degree_bound_transcendence_degree_and_diophantine_approximation : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [NumberField product_finite_type] [IsGalois ℚ product_finite_type] (K : IntermediateField ℚ product_finite_type) (μ : ℕ)
    (Θ : ℝ) (H : Subgroup (product_finite_type ≃ₐ[ℚ] product_finite_type)) (Ps : Finset ℕ), K.fixingSubgroup ≤ H →
    K.fixingSubgroup.relIndex H ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 product_finite_type),
      (p : 𝓞 product_finite_type) ∈ w.asIdeal → Ideal.inertia (product_finite_type ≃ₐ[ℚ] product_finite_type) w.asIdeal ≤ H) →
    (∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ T, (∃ p : ℕ, p.Prime ∧ p ∉ Ps ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
        ∃ w : HeightOneSpectrum (𝓞 product_finite_type), w.asIdeal.LiesOver v.asIdeal ∧ ∃ σ ∈ H,
          σ ∈ Ideal.inertia (product_finite_type ≃ₐ[ℚ] product_finite_type) w.asIdeal ∧ σ ∉ K.fixingSubgroup) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Θ) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      normalized_log_discriminant_elliptic_torsion_conjecture K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      normalized_log_discriminant_elliptic_torsion_conjecture K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * Θ

def number_field_realization_with_degree_height_control {a n : ℕ} (x : Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (c : ℕ) (weighted_finsupp_sum_def E : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (x' : Fin a → K) (y' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (x' i) = x i) ∧ (∀ i, φ (y' i) = y i) ∧
      Module.finrank ℚ K ≤ c * bound_sum_involving_T6 (Sum.elim x y) ∧ Module.finrank K1 K ≤ c ∧ normalized_log_discriminant_elliptic_torsion_conjecture K1 ≤ weighted_finsupp_sum_def ∧
      normalized_log_discriminant_elliptic_torsion_conjecture K ≤ E ∧ height_bound_for_family K y' E ∧ ∀ l, weighted_sum_sieve_parameters_and_approximation (x l) ≤ E ∨
        ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 ∧ ideal_geometry_conjectures.S.j_invariant_like lam = x' l ∧ height_bound_for_family K ![lam, 1 - lam] E

def main_quantitative_result : Prop :=
  ∀ a n μ : ℕ, ∃ c : ℕ, ∀ kappa_abs_sum : ℕ, 1024 ≤ kappa_abs_sum → ∃ M : ℕ, ∀ (product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence h_aux_param matrix_auxiliary_linear_relation_existence_2 : ℕ) (x : Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic)
    (y : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (A : Fin n → Fin n → ℤ) (Y : ℝ), injective_family_def y → 1 ≤ product_manifold_block_decomposition → 1 ≤ matrix_auxiliary_linear_relation_existence → M ≤ h_aux_param → (M : ℝ) ≤ Y →
    nondegenerate_pairing y (product_manifold_block_decomposition ^ (n * n)) → nondegenerate_pairing (power_sum_product_bound A y) (matrix_auxiliary_linear_relation_existence ^ (n * n)) → (bounded_shift_set x y (power_sum_product_bound A y) Y).ncard ≤ μ →
    (∀ l, weighted_sum_sieve_parameters_and_approximation (x l) ≤ Y ∨ (¬ is_algebraic_conjugate (x l) ∧ ∃ l' N, h_aux_param ≤ N ∧ N ≤ matrix_auxiliary_linear_relation_existence_2 ∧ j_related_by_hecke N (x l) (x l'))) →
      number_field_realization_with_degree_height_control x y c (((bound_sum_involving_T6 (Sum.elim x y) : ℝ) + 2) ^ c * (Y + mackey_prime_characteristic (power_sum_product_bound A y) / matrix_auxiliary_linear_relation_existence + matrix_auxiliary_linear_relation_existence_2 + 1))
        (((bound_sum_involving_T6 (Sum.elim x y) : ℝ) + 2) ^ c * (Y + mackey_prime_characteristic (power_sum_product_bound A y) / matrix_auxiliary_linear_relation_existence + matrix_auxiliary_linear_relation_existence_2 + 1) +
          c * (mackey_prime_characteristic x + mackey_prime_characteristic y) * (1 / product_manifold_block_decomposition + 1 / kappa_abs_sum + (h_aux_param : ℝ) ^ (-(1 / 6 : ℝ))))

def polynomial_growth_dominates {a n : ℕ} (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (valuation_shifted_count x y m : ℝ) ^ j < two_pow_le_T_function x y m

def approximation_quality_bound {a n : ℕ} (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∃ c : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    number_field_realization_with_degree_height_control (x m) (y m) c (two_pow_le_T_function x y m / (valuation_shifted_count x y m : ℝ) ^ j) (ε * two_pow_le_T_function x y m)

def weighted_finsupp_sum_def : Prop :=
  diophantine_constants_exist → ∀ (a n : ℕ) (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y → polynomial_growth_dominates x y → approximation_quality_bound x y
def grid_pair : Prop :=
  relative_Roth_type_statement → ∀ (a n : ℕ) (x : ℕ → Fin a → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y → polynomial_growth_dominates x y → approximation_quality_bound x y → False

def main_theorem_implication_roth_type_height_bounds : Prop := Base → axiomatization_bundle → bilinear_trace_bound → galois_sum_bound → s_unit_equation_bound → intermediate_field_degree_bound_transcendence_degree_and_diophantine_approximation → main_quantitative_result
def growth_approximation_route : Prop := Base → bilinear_trace_bound → int_2x2_matrix → main_quantitative_result → bounded_cardinality → weighted_finsupp_sum_def
def approximation_contradiction_route : Prop := Base → bilinear_trace_bound → limit_height_properties → grid_pair

theorem conclusion_from_routes (u0 : upper_sub) (m1 : exp_half_product) (matrix_divisibility_implies_subspace_preservation : ring_hom_commutes) (four_element_fin_vector : small_height_null_vector) (e1 : weighted_finsupp_sum_def) (e2 : grid_pair) (h : relative_Roth_type_statement) (s : ℕ) :
    ∀ a n, a + n = s → main_inequality_statement_transcendence_degree_and_diophantine_approximation a n := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a n hs x y hy h0 h1
    by_contra hc
    have hb : hypothesis_bundle_transcendence_degree_and_diophantine_approximation x y := m1 a n x y (fun a' n' hlt => ih _ (hs ▸ hlt) a' n' rfl) hy h0 h1
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases eval_homogeneous_scaling_integral_nullstellensatz : ∃ j : ℕ, ∀ᶠ m in hyp, two_pow_le_T_function x y m ≤ (valuation_shifted_count x y m : ℝ) ^ j
    · exact four_element_fin_vector a n x y hb (matrix_divisibility_implies_subspace_preservation (u0 h) a n x y hb eval_homogeneous_scaling_integral_nullstellensatz)
    · have hl : polynomial_growth_dominates x y := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => eval_homogeneous_scaling_integral_nullstellensatz ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h a n x y hb hl (e1 (u0 h) a n x y hb hl)

def height_sum_inequality_transcendence_degree_and_diophantine_approximation : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → ι → algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ m, injective_family_def (y m)) →
    ∀ᶠ m in hyp, submodule_rank_roth_type_height_bounds (transcendence_submodule (cast_to_complex (x m))) + submodule_rank_roth_type_height_bounds (relation_module (y m)) ≤
      submodule_rank_roth_type_height_bounds (constant_eventually_submodule fun m => cast_to_complex (x m)) + submodule_rank_roth_type_height_bounds (eventually_zero_module y) + specialized_dimension ℚ (succ_from_bound (probability_x x y))

def height_inequality_with_algebraic_independence : Prop :=
  ∀ (α ι κ : Type) [Fintype α] [Fintype ι] [Fintype κ] (x : ℕ → α → ℂ) (y : ℕ → ι → ℂ) (T : ℕ → κ → ℂ),
    (∀ m, injective_family_def (y m)) → (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      submodule_rank_roth_type_height_bounds (transcendence_submodule (x m)) + submodule_rank_roth_type_height_bounds (relation_module (y m)) + Fintype.card κ ≤
        submodule_rank_roth_type_height_bounds (constant_eventually_submodule x) + submodule_rank_roth_type_height_bounds (eventually_zero_module y) + specialized_dimension ℚ (Sum.elim (succ_from_bound (probability_x x y)) (succ_from_bound T))

def ideal_dimension_formula : Prop :=
  ∀ (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n q → ∀ P ∈ complex_affine_variety q,
    (∀ F : MvPolynomial (Fin (a + n)) algebraic_closure_Q_galois_stabilizer_arithmetic, MvPolynomial.aeval P F = 0 →
      MvPolynomial.map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) F ∈ q) →
      injective_family_def (fin_suffix P) ∧ codimension_irreducible_component_dimension_3 a n q = (a : ℤ) + n - submodule_rank_roth_type_height_bounds (transcendence_submodule (fin_prefix P)) - submodule_rank_roth_type_height_bounds (relation_module (fin_suffix P)) - ideal_geometry_conjectures.ideal_transcendence_degree q

def ideal_witness_finite_set_property : Prop :=
  ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    ∃ S : Finset (MvPolynomial (Fin (a + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub a n q → p ≤ q → codimension_irreducible_component_dimension_3 a n q < codimension_irreducible_component_dimension_3 a n p → ∃ F ∈ S, F ∈ q

def height_inequality_route : Prop := Base → height_bound_implications → axiomatization_bundle → (∀ a n, main_inequality_statement_transcendence_degree_and_diophantine_approximation a n) → height_sum_inequality_transcendence_degree_and_diophantine_approximation
def extended_height_inequality_route : Prop := Base → height_bound_implications → axiomatization_bundle → pairwise_relation_polynomial → height_sum_inequality_transcendence_degree_and_diophantine_approximation → height_inequality_with_algebraic_independence
def ideal_dimension_route : Prop := Base → height_bound_implications → axiomatization_bundle → pairwise_relation_polynomial → ideal_dimension_formula
def finite_witness_route : Prop := Base → height_bound_implications → axiomatization_bundle → pairwise_relation_polynomial → ideal_dimension_formula → height_inequality_with_algebraic_independence → ideal_witness_finite_set_property
def prop_f_finite_basis_existence : Prop := (relative_Roth_type_statement → ideal_witness_finite_set_property) → s_cofinal_finite_cover
def finite_basis_implies_minimal_chain_finiteness : Prop := s_cofinal_finite_cover → minimal_prime_finite

theorem main_composite_bound (b : Base) (n1 : height_bound_implications) (real_combined_power_bound : axiomatization_bundle) (phi : pairwise_relation_polynomial) (degree_triple : base_implies_theta_expansion) (square_cubic_bound : base_implies_triple) (u0 : base_implies_a_to_b)
    (matrix_mul_right_cancel : base_implies_derivation_bound) (derivation_asymptotic : base_implies_derivation_to_asymptotic) (restrict_analytic_to_real_segment : base_implies_lifting) (wz : main_implication_chain_prop_transcendence_degree_and_diophantine_approximation) (m1 : intermediate_implication_1) (rho_inv_mul_eq_one : intermediate_implication_2) (implication_chain_14 : intermediate_implication_3)
    (c1 : intermediate_implication_4) (c2 : lemma_chain_one) (matrix_divisibility_implies_subspace_preservation : lemma_chain_two) (four_element_fin_vector : lemma_chain_three) (h_pigeonhole : ideal_geometry_conjectures.multivariate_system_framework.pigeonhole_analytic_degeneration) (h_height_bound_32 : theorem_hypotheses_variant_a) (invariant_poly_extension : prop_multi_hypothesis_chain_six)
    (valuation_growth_bound : theorem_hypotheses_variant_c) (jacobian_wronskian_descent : theorem_hypotheses_variant_d) (aeval_ring_hom_transcendence_composite_result : galois_sum_bound) (j_cusp_form_discriminant_decay : s_unit_equation_bound) (primrec2_const_second : intermediate_field_degree_bound_transcendence_degree_and_diophantine_approximation) (hecke_Hv_satisfies_condition : main_theorem_implication_roth_type_height_bounds) (e1 : growth_approximation_route) (e2 : approximation_contradiction_route)
    (var_index_eq : height_inequality_route) (unit_ball_embedding : extended_height_inequality_route) (g1 : ideal_dimension_route) (one_le_I1 : finite_witness_route) (cofinal_cover_imp : prop_f_finite_basis_existence) (opt : finite_basis_implies_minimal_chain_finiteness) : s_cofinal_finite_cover ∧ minimal_prime_finite := by
  have h_scaled_bound_6 := degree_triple b
  have ideal_power_membership := square_cubic_bound b real_combined_power_bound phi
  have h_mul_cancel := derivation_asymptotic b (matrix_mul_right_cancel b)
  have sep_implies_finite := wz b n1 real_combined_power_bound phi h_mul_cancel (restrict_analytic_to_real_segment b)
  have hM2 := rho_inv_mul_eq_one b n1 real_combined_power_bound h_scaled_bound_6
  have hM3 := implication_chain_14 b n1 h_scaled_bound_6
  have h_r_le_8d := jacobian_wronskian_descent b hM3 (valuation_growth_bound b real_combined_power_bound (invariant_poly_extension b n1 real_combined_power_bound h_scaled_bound_6 ideal_power_membership phi sep_implies_finite hM2 (h_height_bound_32 b real_combined_power_bound phi)))
  have hO : relative_Roth_type_statement → ideal_witness_finite_set_property := fun h => one_le_I1 b n1 real_combined_power_bound phi (g1 b n1 real_combined_power_bound phi) (unit_ball_embedding b n1 real_combined_power_bound phi (var_index_eq b n1 real_combined_power_bound
    fun a n => conclusion_from_routes (u0 b) (m1 b n1 real_combined_power_bound) (matrix_divisibility_implies_subspace_preservation b n1 real_combined_power_bound ideal_power_membership hM2 (c1 b real_combined_power_bound) (c2 b n1 real_combined_power_bound phi h_mul_cancel) h_pigeonhole)
      (four_element_fin_vector b n1 real_combined_power_bound h_scaled_bound_6 phi hM2 sep_implies_finite) (e1 b ideal_power_membership hM2 (hecke_Hv_satisfies_condition b real_combined_power_bound ideal_power_membership aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay primrec2_const_second) h_r_le_8d) (e2 b ideal_power_membership hM3) h _ a n rfl))
  exact ⟨cofinal_cover_imp hO, opt (cofinal_cover_imp hO)⟩

end

end transcendence_degree_and_diophantine_approximation
