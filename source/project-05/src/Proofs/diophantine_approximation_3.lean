module
public import Proofs.witt_vector_polynomials_5

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.shift_invariance_bounds

def frobenius_ghost_witt_identities : Prop := derivation_height_bounds → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c e θ b : ℕ) (A C Y : witt_mv_polynomial K n (α ⊕ β))
  (I : grid_index_type fun _ : α ⊕ β => n), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b →
  witt_denominator_power p K n den ^ e * A - C * Y ∈ perturbed_point p K n (θ + 1 : ℕ) b (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b → dual_vector_sum_formula p 1 I ≤ θ →
  witt_denominator_power p K n den ^ (e * (θ + 1)) * D p K I A ∈
    (Submodule.span K {x | ∃ I', dual_vector_sum_formula p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔ evaluation_submodule_bounded_height_framework p K n b (rel p K n den num)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((c + 2) * b + c * e * (θ + 1) : ℕ)

def option_eval_helper {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
def null_membership_proposition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ) (r : tree_truncation_data p κ (witt_mv_polynomial K n ι))
  (τ : ι → ℝ) (γ : ℕ → ℝ) (v a g h t w ℓ : witt_mv_polynomial K n ι) (u : φ → witt_mv_polynomial K n ι) (𝒳 : Submodule K (witt_mv_polynomial K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
  v - (1 + a * g) ∈ evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 → g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → t ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 →
  w ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 → h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → ℓ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 → ℓ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ 2) → 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ 1) →
  (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k, X - u f * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ X - u f * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ 0) ∧
    g * (X - u f * B) ∈ evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) →
  g * h ∈ (𝒳 ⊔ evaluation_submodule_bounded_height_framework p K n k r) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → ℓ - (t * h + v * w) ∈ evaluation_submodule_bounded_height_framework p K n k r →
  ℓ ∈ null p K n k' r τ γ (option_eval_helper v u) 3
def frobenius_coefficient_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ), 0 < n →
  (∀ F : MvPolynomial ι ℤ, map_stab p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
    (aeval (teichm_ller_lift p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ (κ : Type) (r : tree_truncation_data p κ (witt_mv_polynomial K n ι)) (k : ℕ) (i : κ), 1 ≤ k → (r i).coeff 0 ^ p ^ (n - 1) ∈ evaluation_submodule_bounded_height_framework p K n k r) ∧
  (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
    map_stab p (fun _ : ι => n) K F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * F.totalDegree)) ∧
  ∀ (F : MvPolynomial ι K) (z : ι → ℤ), ev K _ (int_to_witt_vector p K z) (map_stab p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F
def diophantine_approximation_existence_filtered_submodule_main_theorem : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ negation_vector (1 + a * d ^ E) ∧ negation_vector (1 + a * d ^ E) ≤ X + E * negation_vector d + 2 ∧ negation_vector a ≤ X + 1
def eval_bound_degree_k : Prop := ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ), F.totalDegree ≤ k →
  0 ≤ A → 0 ≤ B → (∀ a, negation_vector (F.coeff a) ≤ A) → (∀ l, negation_vector (z l) ≤ B) → negation_vector (eval z F) ≤ A + k * B + k * Fintype.card ι
abbrev homogeneous_exponent_type (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}
def matrix_construction_exists : Prop := shifted_basis_existence_property → ∀ (σ : Type) [Fintype σ] (κ m k : ℕ), 0 < m → ∃ (J₀ C : ℕ) (_ : Fintype (homogeneous_exponent_type σ κ))
  (_ : DecidableEq (homogeneous_exponent_type σ κ)), ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, negation_vector (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ negation_vector v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ height_bound_algebraic_independence κ m J H ∧ eval x H = 0) →
    ∃ (t : homogeneous_exponent_type σ κ → ℤ) (w y : homogeneous_exponent_type σ κ → homogeneous_exponent_type σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ negation_vector (Matrix.of y).det ≤ C * negation_vector v ∧
      ∀ b i, negation_vector (y b i) ≤ negation_vector v - J / (4 * m) ∧ negation_vector (t b) ≤ negation_vector v ∧ negation_vector (w b i) ≤ negation_vector v
def polynomial_auxiliary_condition (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
    (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
    (∀ l, negation_vector (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → height_bound_algebraic_independence k Q J den → (∀ l, height_bound_algebraic_independence k Q J (num l)) →
    eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
    (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
    0 ≤ γ → γ + 1 / k ≤ ∑ f, negation_vector (z (.inl (u f))) / J → M ≠ 0 → negation_vector M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ γ,
      localization_condition_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (up p den) (fun l => up p (num l)) e u k P) →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ height_bound_algebraic_independence κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def p_adic_frobenius_condition (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : witt_mv_polynomial K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    witt_denominator_power p K n (β := β) den ≠ 0 → localization_condition_witt_vector_polynomial_idioms p K n den num e u k P → ∃ 𝒳, submodule_condition_witt_vector_polynomial_idioms p K n den num e u a t κ E k' P 𝒳

def matrix_construction_unconditional (σ : Type) [Fintype σ] (κ m k J₀ C : ℕ) [Fintype (homogeneous_exponent_type σ κ)] [DecidableEq (homogeneous_exponent_type σ κ)] : Prop :=
  ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, negation_vector (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ negation_vector v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ height_bound_algebraic_independence κ m J H ∧ eval x H = 0) →
    ∃ (t : homogeneous_exponent_type σ κ → ℤ) (w y : homogeneous_exponent_type σ κ → homogeneous_exponent_type σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ negation_vector (Matrix.of y).det ≤ C * negation_vector v ∧
      ∀ b i, negation_vector (y b i) ≤ negation_vector v - J / (4 * m) ∧ negation_vector (t b) ≤ negation_vector v ∧ negation_vector (w b i) ≤ negation_vector v

abbrev bounded_nilpotent_factorization_data (α β σ : Type) (κ : ℕ) : Type := (α ⊕ β) ⊕ (Fin 3 ⊕ homogeneous_exponent_type σ κ ⊕ homogeneous_exponent_type σ κ × homogeneous_exponent_type σ κ ⊕ homogeneous_exponent_type σ κ × homogeneous_exponent_type σ κ)
abbrev numerator_index_type_filtered_submodule_main_theorem (β σ : Type) (κ : ℕ) : Type := β ⊕ (Fin 2 ⊕ homogeneous_exponent_type σ κ × homogeneous_exponent_type σ κ)
def dimension_formula_filtered_submodule_main_theorem (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m + 2 * (k' + E + κ + 1) + a + 2

def main_theorem_conditional_filtered_submodule_main_theorem : Prop := derivation_height_bounds → null_membership_proposition → frobenius_coefficient_properties → diophantine_approximation_existence_filtered_submodule_main_theorem → eval_bound_degree_k →
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k t κ E k' m J₁ C₁ W_c1_eq_M1_c extra_param diophantine_condition : ℕ)
    [Fintype (homogeneous_exponent_type σ κ)] [DecidableEq (homogeneous_exponent_type σ κ)], 0 < n → 0 < k → 0 < m →
    p_adic_frobenius_condition (Fintype.card σ) n k t (k * (k * t + 1)) κ E k' → matrix_construction_unconditional σ κ m k J₁ C₁ →
    core_diophantine_approximation_condition (bounded_nilpotent_factorization_data α β σ κ) (numerator_index_type_filtered_submodule_main_theorem β σ κ) (Option φ) n 3 W_c1_eq_M1_c extra_param diophantine_condition → dimension_formula_filtered_submodule_main_theorem k κ E k' m C₁ (k * (k * t + 1)) ≤ W_c1_eq_M1_c →
    polynomial_auxiliary_condition α β σ φ n k κ m (extra_param + J₁ + k * Fintype.card α + 4 * diophantine_condition + 1) (2 * diophantine_condition + 1)

def alternative_main_conditional : Prop := null_membership_proposition → frobenius_coefficient_properties → diophantine_approximation_existence_filtered_submodule_main_theorem → eval_bound_degree_k → matrix_construction_exists → full_chain_implication_witt_vector_polynomial_idioms

def hom {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)
def homogenization_properties : Prop := ∀ (ι : Type) (k : ℕ),
  (∀ F : MvPolynomial ι ℤ, F.totalDegree ≤ k → (hom k F).totalDegree ≤ k ∧ (∀ a, (hom k F).coeff a = 0 ∨ ∃ b, (hom k F).coeff a = F.coeff b) ∧
    ∀ (S : Type) [CommRing S] (x : Option ι → S) (t : ι → S), (∀ l, x (some l) = x none * t l) →
      aeval x (hom k F) = x none ^ k * aeval t F) ∧
  ∀ (H : MvPolynomial (Option ι) ℤ) (x : Option ι → ℤ) (t : ι → ℚ) (m : ℕ) (J : ℝ), 0 ≤ J → H ≠ 0 → H.IsHomogeneous k → height_bound_algebraic_independence k m J H →
    x none ≠ 0 → (∀ l, (x (some l) : ℚ) = x none * t l) → eval x H = 0 → uniform_shift_bound_section_bundle_quotient k m J t
def rename_multiply_height_bound_filtered_submodule_main_theorem_2 : Prop := ∀ (ι ι' : Type) (e : ι → ι') (k k' Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (a a' : ι' →₀ ℕ),
  Function.Injective e → 3 * Q ≤ J → height_bound_algebraic_independence k (3 * Q) J F → k + a.degree ≤ k' → k + a'.degree ≤ k' →
  height_bound_algebraic_independence k' Q J (rename e F * monomial a 1) ∧ height_bound_algebraic_independence k' Q J (rename e F * (monomial a 1 - monomial a' 1))
def rational_to_integer_clearing : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
  ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ negation_vector N ≤ Fintype.card ι * B ∧ (∀ l, negation_vector (x l) ≤ Fintype.card ι * B) ∧
    ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N
def cone_module_product_expansion : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 → (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
      negation_vector (u f) ≤ negation_vector (a f) ∧ negation_vector (A f) ≤ negation_vector (a f) ∧ negation_vector (B f) ≤ negation_vector b ∧ negation_vector (lam f) ≤ negation_vector (a f) ∧ negation_vector (mu f) ≤ negation_vector b + negation_vector (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, negation_vector (u f)
def padic_val_log_identity : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
  ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
    (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) + Real.log |(y : ℝ)|
abbrev independent_pair_structure (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
abbrev depends_on_finitely_many_coords (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def fin_to_finsupp_bounded_degree_polynomial_finiteness_3 (σ ν : Type) (T : Finset φ) : MvPolynomial (independent_pair_structure σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
def count_in_set (σ : Type) (f : Option φ) : MvPolynomial (independent_pair_structure σ ν φ) ℤ := X (.inl (some (.inr (bi f))))
def main_polynomial_filtered_submodule_main_theorem : MvPolynomial (independent_pair_structure σ ν φ) ℤ := rename .inl (hom k D) * (count_in_set bi σ none * fin_to_finsupp_bounded_degree_polynomial_finiteness_3 σ ν Finset.univ)
def auxiliary_polynomial_family : depends_on_finitely_many_coords ζ φ → MvPolynomial (independent_pair_structure σ ν φ) ℤ
  | .inl (f, w) => rename .inl (hom k (b f w)) * (X (.inr (.inl f)) * count_in_set bi σ none * fin_to_finsupp_bounded_degree_polynomial_finiteness_3 σ ν Finset.univ)
  | .inr (f, i) => rename .inl (hom k D) * (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * count_in_set bi σ (some f) * X (.inr (.inl none)) ^ a
      else count_in_set bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) * X (.inr (.inl (some f))) ^ a))
end
def main_existence_statement_filtered_submodule_main_theorem : Prop := derivation_height_bounds → homogenization_properties → ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ]
  (n k : ℕ), 0 < n → 0 < k → ∃ k', ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n σ)
    (R : Option φ → witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → (∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ coefficient_identity_mod_p p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, localization_condition_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (up p (main_polynomial_filtered_submodule_main_theorem k D bi)) (fun l => up p (auxiliary_polynomial_family k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : independent_pair_structure σ ν φ ⊕ depends_on_finitely_many_coords ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (t₀ * (n * k : ℕ))
def existence_property_filtered_submodule_main_theorem (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n σ)
    (R : Option φ → witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → (∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ coefficient_identity_mod_p p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, localization_condition_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (up p (main_polynomial_filtered_submodule_main_theorem k D bi)) (fun l => up p (auxiliary_polynomial_family k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : independent_pair_structure σ ν φ ⊕ depends_on_finitely_many_coords ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (t₀ * (n * k : ℕ))

def degree_bound_formula_filtered_submodule_main_theorem (n k k' degree_param h_card_bound_18 n_param homogeneous_dynamical_system : ℕ) : ℕ :=
  8 * (n * k + 2) * (n_param + 1) * (degree_param + h_card_bound_18 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * homogeneous_dynamical_system + n * k + 3

def main_theorem_statement_filtered_submodule_main_theorem : Prop := homogenization_properties → rename_multiply_height_bound_filtered_submodule_main_theorem_2 → rational_to_integer_clearing → cone_module_product_expansion → padic_val_log_identity → eval_bound_degree_k →
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' w_fintype_var κ m n_kappa n_count : ℕ),
    0 < n → 0 < k → existence_property_filtered_submodule_main_theorem σ ν ζ φ n k k' →
    polynomial_auxiliary_condition (independent_pair_structure σ ν φ) (depends_on_finitely_many_coords ζ φ) (Option σ) φ n w_fintype_var κ m n_kappa n_count →
    degree_bound_formula_filtered_submodule_main_theorem n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ) ≤ w_fintype_var →
    core_main_condition σ ν ζ φ n k κ m (n_kappa + w_fintype_var * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + 3 * n_count + 1)
      (3 * n_count + 2 * n * k ^ 2 + 1)

def final_implication_filtered_submodule_main_theorem : Prop := main_theorem_statement_filtered_submodule_main_theorem → homogenization_properties → rename_multiply_height_bound_filtered_submodule_main_theorem_2 → rational_to_integer_clearing → cone_module_product_expansion → padic_val_log_identity → eval_bound_degree_k → main_existence_statement_filtered_submodule_main_theorem → hypotheses_imply_height_witt_vector_polynomial_idioms

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
