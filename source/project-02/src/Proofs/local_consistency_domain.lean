module

public import Proofs.augmented_filter_structure

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {X valuation_subring_def_valuation_subring_approximation_5 : Type} [Fintype X] [Fintype valuation_subring_def_valuation_subring_approximation_5]

def efficient_domain_existence {D : Type} [Fintype D] (𝒜 : augmented_filter_structure) (c nR N : ℕ) (en : D → Bool → valuation_subring_def_valuation_subring_approximation_5 → X) (K : ℕ) (Ψ : ℝ) : Prop :=
  ∃ (R Λ : Type) (_ : Fintype R) (_ : Fintype Λ) (cl : D → Bool → Fin 𝒜.z → Λ)
    (n : D → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → ℕ) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.option_bool_fin_pair_type → 𝒜.W) → nnreal_weighted_index), card R ≤ nR ∧
    main_structure_main_estimates_and_descent 𝒜.P 𝒜.k 𝒜.f approximation_step_frobenius_approximation_convergence V ∧
    compatible_valuation_family_structure 𝒜 c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence) V (fun ω (a : X → Λ → 𝒜.W) => is_unit_of_is_unit_submodule (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, with_gamma_bound 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence ω → ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ
def integer_matrix_properties (𝒜 : augmented_filter_structure) (c : ℕ) (D : Type) [Fintype D] (nR N K param_b_n_k_product s : ℕ) (w_field Φ : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (π : D → Equiv.Perm X) (Ψ : ℝ),
    card X ≤ w_field ∧ invariant_point_nearby param_b_n_k_product s π ∧ efficient_domain_existence 𝒜 c nR N (perm_cond_apply π) K Ψ ∧ card X * card D * Ψ ≤ Φ

def four_element_index (row side b : Bool) : Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
def side_count (row : Bool) (s : Bool ⊕ Bool) : ℕ := s.elim (fun hi => if row = hi then cond row 7 3 else 8) fun _ => 8
abbrev assignment_family (W : Type) := ∀ (row : Bool) (s : Bool ⊕ Bool), Bool → (Bool × Fin 4 ⊕ Fin (side_count row s) → W) → nnreal_weighted_index
def local_consistency {W : Type} [Fintype W] (D j : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (A : assignment_family W) : Prop :=
  ∃ ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → nnreal_weighted_index,
    (∀ x, derivation_on_polynomial_ring D j p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (four_element_index row side p.1) p.2) θ)
def local_satisfiability (𝓕 : filter_family_structure) (p : parameter_tuple_circuit_complexity_encoding) (j : ℕ) : Prop :=
  ∃ A : assignment_family 𝓕.W, local_consistency 𝓕.D j p A ∧ ∀ row s side, 𝓕.solution_point_data (j + 1) _ (A row s side)

def group_side_count (h β ld : ℕ) (s : optional_bool) : ℕ := s.elim (ld + 1) fun _ => 2 * β * h
abbrev group_assignment_family (W H G : Type) [Fintype H] (β ld : ℕ) :=
  ∀ s : optional_bool, H → (Bool × Fin β ⊕ (Bool × G) × Fin (group_side_count (card H) β ld s) → W) → nnreal_weighted_index
def group_local_consistency {W H G : Type} [Fintype W] [Fintype H] [Fintype G] (D j : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (fl : G → Equiv.Perm H) {β ld : ℕ}
    (π : H → H) (A : group_assignment_family W H G β ld) : Prop :=
  ∀ x : H → Bool × Fin β → W, derivation_on_polynomial_ring D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s =>
    ∑ θ : H × G → Fin (group_side_count (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q =>
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
def group_local_satisfiability (𝓕 : filter_family_structure) (p : parameter_tuple_circuit_complexity_encoding) (j : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop := ∀ q : H, ∃ A : group_assignment_family 𝓕.W H G β ld, group_local_consistency 𝓕.D j p fl (· + q) A ∧ ∀ s v, 𝓕.solution_point_data (j + 1) _ (A s v)
def perm_apply_cond {H G : Type} (fl : G → Equiv.Perm H) (p : H × G) (b : Bool) : H := cond b (fl p.2 p.1) p.1

def height_function_structure_valuation_module_main_theorems {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁ : G₁ → Equiv.Perm H) (d β ld lam : ℕ) : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (a b : J → H), ∃ (r : ℕ) (n : H × G₁ → ℕ), r ≤ c * (card J + 1) ∧
    (∀ p, n p ≤ c * (card J + 1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2))
      ≤ lam * (∑ u, count_in_set (a · = u) ^ 2 + ∑ u, count_in_set (b · = u) ^ 2) + c ∧
    ∀ (𝓦 : gate_structure) (Λ : Type) (cl h_in_closure_3 : J → Λ), ∃ g : (H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → nnreal_weighted_index,
      circuit_decomposition_def (c * (card J + 1)) (perm_apply_cond f₁) n g ∧ ∀ x : H → Λ → 𝓦.W, is_unit_of_is_unit_submodule (∀ j, x (a j) (cl j) = x (b j) (h_in_closure_3 j)) =
        ∑ y : H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Fin r × H, is_unit_of_is_unit_submodule (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t))
def uniform_bounded_frequency : Prop := ∀ C, ∃ lam, ∀ (k a d β ld : ℕ), k ≤ a * a → 0 < β → ld * d ≤ C * β →
  ∃ f₁ : Fin (2 * 4 ^ a) → Equiv.Perm (bool_vec k), height_function_structure_valuation_module_main_theorems f₁ d β ld lam

def augmented_filter_structure.valid_induction_hypothesis (𝒜 : augmented_filter_structure) (hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop) : Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀ + 𝒜.km → hyp 𝒜.𝓕 𝒜.p j
def inductive_step_bounded_approximation_arrays (hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ) : Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜 : augmented_filter_structure) nR N K param_b_n_k_product s (B : ℕ) (w_field Φ : ℝ), 𝒜.valid_encoding_structure_conditional_midpoint_protocol → 𝒜.valid_induction_hypothesis hyp → 𝒜.k + e ≤ 𝒜.km →
    c' * (K + 1) < 𝒜.z → c' * param_b_n_k_product < 2 ^ s → w_field ≤ B → Φ ≤ B ^ 2 → nR + c' * B * 𝒜.z ≤ 𝒜.nb →
    c' * B * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c' ≤ 𝒜.nb → (c' * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ w_field → integer_matrix_properties 𝒜 c D nR N K param_b_n_k_product (s + f) w_field Φ →
    integer_matrix_properties (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * param_b_n_k_product) s (w * w_field) (l * Φ + c' * w_field ^ 2)
def specialization_data_local_embedding_approximation (hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop) (D : Type) [Fintype D] (C f e : ℕ) : Prop :=
  ∀ I (𝒜 : augmented_filter_structure) (nR N K param_b_n_k_product s B : ℕ), 𝒜.valid_encoding_structure_conditional_midpoint_protocol → 𝒜.valid_induction_hypothesis hyp → 𝒜.k + e * I ≤ 𝒜.km → C ^ I * (K + 2) ≤ 𝒜.z →
    C ^ I * param_b_n_k_product < 2 ^ s → nR + C * I * B * 𝒜.z ≤ 𝒜.nb → C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb →
    C * 2 ^ I * (𝒜.z * 𝒜.σ₁) ≤ B → integer_matrix_properties 𝒜 0 D nR N K param_b_n_k_product (s + f * I) B (B ^ 2) →
    ∃ Γ : valuation_system_axioms (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      integer_matrix_properties { 𝒜.next (e * I) with Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * param_b_n_k_product) s
        (B / 2 ^ I) ((C * B / 2 ^ I) ^ 2)
def local_unit_adjustment : Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (bool_vec k))
  (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
  ∃ (D : Type) (_ : Fintype D) (c f e : ℕ), 4 ≤ card D ∧
    specialization_data_local_embedding_approximation (fun 𝓕 p j => local_satisfiability 𝓕 p j ∧ group_local_satisfiability 𝓕 p j fl β ld) D c f e

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
