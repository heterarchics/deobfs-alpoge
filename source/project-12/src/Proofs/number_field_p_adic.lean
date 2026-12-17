module
public import Proofs.diophantine_approximation_witt
public import Proofs.witt_vector_polynomials_2
public import Proofs.index_type_convenience

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) : MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def submodule_approximation_condition_number_field_p_adic_transfer_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (witt_mv_polynomial K n (α ⊕ β)), 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 k, witt_denominator_power p K n den ^ E * (Q - localized_power p K n u ^ a * B) ∈
      evaluation_submodule_bounded_height_framework p K n k (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      witt_denominator_power p K n den ^ E * map_stab p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ evaluation_submodule_bounded_height_framework p K n k (rel p K n den num)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k

def decomposition_data_divisor_weight_renamings (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → witt_mv_polynomial K n (α ⊕ β)) (A : Fin m → witt_mv_polynomial K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ ∧ P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ R i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
      witt_vanishing_criterion p K n den num (P i - localized_power p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    witt_vanishing_criterion p K n den num (witt_denominator_power p K n den * map_stab p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

def main_transfer_statement_number_field_p_adic_transfer : Prop := ∀ n N : ℕ, 0 < n → ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → witt_denominator_power p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  decomposition_data_divisor_weight_renamings p K n den num e u τ γ κ k → submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

structure number_field_data_structure_number_field_p_adic_transfer_2 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : discr_log_bound_height_bound_monomial_system F ≤ ρ * J
  small : ∀ g, log_house (c g) ≤ ρ * J
  size : ∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ k
  positive_det_nonzero_entry : ring_hom_from_pq c (z ∘ .inl) den ≠ 0
  rel : ∀ l, ring_hom_from_pq c (z ∘ .inl) den * z (.inr l) = ring_hom_from_pq c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ negation_vector M ≤ k * J

def homogeneous_polynomial_vanishing_number_field_p_adic_transfer {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, log_house (H.coeff a) ≤ r) ∧ eval y H = 0

def main_theorem_structure_diophantine_counting_height_bounds : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    number_field_data_structure_number_field_p_adic_transfer_2 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * negation_vector (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      witt_denominator_power p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      submodule_approximation_condition_number_field_p_adic_transfer_2 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def number_field_to_p_adic_transfer_variant : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    number_field_data_structure_number_field_p_adic_transfer_2 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ negation_vector (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def product_formula_vanishing : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    discr_log_bound_height_bound_monomial_system F ≤ ρ * J → (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, log_house ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (negation_vector (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → negation_vector M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, map_stab p _ _ (X (u j, i))) ^ g j) s,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def submodule_product_growth : Prop := ∀ (d a c : ℕ) (G : Fin d → ℕ), ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (witt_mv_polynomial K n ι)) (g : witt_mv_polynomial K n ι) (h ℓ t w v : Fin d → witt_mv_polynomial K n ι), g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c →
  (∀ i, h i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧ ℓ i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧ t i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧ w i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧ v i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → witt_mv_polynomial K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k

def matrix_invertibility_bound_number_field_p_adic_transfer : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, log_house (y i) ≤ Y) → L + Y + C * discr_log_bound_height_bound_monomial_system F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * discr_log_bound_height_bound_monomial_system F ∧
      log_house (t b) ≤ 2 * Real.log w ∧ log_house (v b i) ≤ 2 * Real.log w

def specialized_polynomial_coefficient_bound : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ), ∃ N : ℕ,
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, log_house (c g) ≤ L) →
    (∀ a, log_house ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, log_house (x l) ≤ L) → log_house (ring_hom_from_pq c x f) ≤ N * L

def approximate_element_in_ideal : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F

def bounded_remainder_mod_integer : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ log_house y ≤ negation_vector m + C * discr_log_bound_height_bound_monomial_system F

def common_denominator_bound_number_field_p_adic_transfer : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ log_house (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def height_function_axioms_number_field_p_adic_transfer_2 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ discr_log_bound_height_bound_monomial_system F ∧ ∀ x y : 𝓞 F,
  log_house (x * y) ≤ log_house x + log_house y ∧ log_house (x + y) ≤ max (log_house x) (log_house y) + 1 ∧ log_house (-x) = log_house x ∧ 0 ≤ log_house x ∧
  (y ≠ 0 → log_house x ≤ log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * log_house y) ∧ ht (x : F) ≤ log_house x ∧
  negation_vector (Algebra.norm ℤ x) ≤ finrank ℚ F * log_house x ∧
  (x ≠ 0 → negation_vector (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (log_house x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ, log_house (n : 𝓞 F) = negation_vector n

def minkowski_lattice_existence_number_field_p_adic_transfer : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (discr_log_bound_height_bound_monomial_system F) * t w

abbrev variable_index_type_number_field_p_adic_transfer (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def constraint_polynomial_system_number_field_p_adic_transfer {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (variable_index_type_number_field_p_adic_transfer α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

def witt_vector_teichmuller_main : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, submodule_approximation_condition_number_field_p_adic_transfer_2 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : main_hypothesis_structure_valuation_geometric_conditions_2 p (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) K,
      (∀ Q ∈ null (ι := variable_index_type_number_field_p_adic_transfer α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => n) K (l, q.2))
          (constraint_polynomial_system_number_field_p_adic_transfer (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, map_stab p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def ideal_norm_height_bounds : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), discr_log_bound_height_bound_monomial_system F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ log_house (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ log_house (w f s i) ≤ ν) ∧
      (∀ f, log_house (y f) ≤ ν' ∧ log_house (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ log_house U ≤ N * J ∧ M ≠ 0 ∧
      log_house M ≤ N * discr_log_bound_height_bound_monomial_system F ∧ log_house μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + logarithmic_height_sum_diophantine_approximation_framework_2 β a b ≤ negation_vector (Algebra.norm ℤ U) + N * discr_log_bound_height_bound_monomial_system F

abbrev independent_pair_structure (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev non_indep_bounded_is_small (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def independent_pair_structure.mk_n_pair {ι φ : Type} (f : φ) (s : Bool) : independent_pair_structure ι φ := .inr (.inl (f, if s then 1 else 0))
def independent_pair_structure.embed_option_sigma {σ ν φ : Type} (o : Option σ) : independent_pair_structure (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def weighted_sum_expression_number_field_p_adic_transfer {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : independent_pair_structure ι φ → R) (D : R) (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (independent_pair_structure.mk_n_pair f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def unit_criterion_property {γ ι ζ φ : Type} [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ) (A e : ℕ) (den cof : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (num : non_indep_bounded_is_small ζ φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R),
    (IsUnit (ring_hom_from_pq c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → poly_eval_via_split_hom c t Θ 𝒜.W = 0 →
      let D := ring_hom_from_pq c t 𝒜.D
      let β := fun f => poly_eval_via_split_hom c t Θ (𝒜.β f)
      (IsUnit (ring_hom_from_pq c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧ (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (independent_pair_structure.mk_n_pair f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (weighted_sum_expression_number_field_p_adic_transfer A x D β 2 true)) ∧
      ring_hom_from_pq c' x den * x (.inl none) ^ e * ∏ f, β f =
        ring_hom_from_pq c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * weighted_sum_expression_number_field_p_adic_transfer A x D β 2 true ∧
      (IsUnit (ring_hom_from_pq c' x den) → ∀ w : non_indep_bounded_is_small ζ φ → R, (∀ l, ring_hom_from_pq c' x den * w l = ring_hom_from_pq c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (independent_pair_structure.mk_n_pair f s) * poly_eval_via_split_hom c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * weighted_sum_expression_number_field_p_adic_transfer A x D β 2 true =
          x (.inr (.inr 0)) * (weighted_sum_expression_number_field_p_adic_transfer A x D β 3 false + w none * weighted_sum_expression_number_field_p_adic_transfer A x D β 2 true))

def existence_of_unit_criterion : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ) (A e : ℕ), 𝒜.W.natDegree = 1 →
  ∃ den cof num, unit_criterion_property 𝒜 A e den cof num

def reduction_step_mod_p : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (n k e : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → unit_criterion_property 𝒜 (n * k) e den cof num →
  ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n σ) (R : Fin m → φ → witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ζ)
      (h : MvPolynomial σ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 → h.totalDegree ≤ e → map_stab p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ 𝒜.witt_vector_height_bounds p n c f (Q i) (R i f)) →
    ∀ (τ : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (independent_pair_structure.mk_n_pair f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ k', decomposition_data_divisor_weight_renamings p _ n (specialize c' den) (fun l => specialize c' (num l)) independent_pair_structure.embed_option_sigma (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def main_theorem_part_one_number_field_p_adic_transfer : Prop := height_function_axioms_number_field_p_adic_transfer_2 → uniform_finiteness_condition → product_formula_vanishing
def main_theorem_part_two_number_field_p_adic_transfer : Prop := derivation_height_bounds → submodule_product_growth → witt_vector_teichmuller_main
def combined_implication_chain_to_main : Prop :=
  height_function_axioms_number_field_p_adic_transfer_2 → product_formula_vanishing → witt_vector_teichmuller_main → matrix_invertibility_bound_number_field_p_adic_transfer → specialized_polynomial_coefficient_bound → approximate_element_in_ideal → main_theorem_structure_diophantine_counting_height_bounds
def two_hypotheses_implication : Prop := derivation_height_bounds → main_transfer_statement_number_field_p_adic_transfer
def five_hypotheses_chain_to_conclusion : Prop := height_function_axioms_number_field_p_adic_transfer_2 → main_transfer_statement_number_field_p_adic_transfer → specialized_polynomial_coefficient_bound → main_theorem_structure_diophantine_counting_height_bounds → number_field_to_p_adic_transfer_variant
def implication_to_uniform_parametrized_bound : Prop := height_function_axioms_number_field_p_adic_transfer_2 → approximate_element_in_ideal → bounded_remainder_mod_integer → common_denominator_bound_number_field_p_adic_transfer → ideal_norm_height_bounds
def two_hypotheses_to_reduction_step : Prop := derivation_height_bounds → specialized_polynomial_coefficient_bound → reduction_step_mod_p
def final_implication_to_main_result_number_field_p_adic_transfer_3 : Prop := height_function_axioms_number_field_p_adic_transfer_2 → number_field_to_p_adic_transfer_variant → ideal_norm_height_bounds → existence_of_unit_criterion → reduction_step_mod_p → common_denominator_bound_number_field_p_adic_transfer →
  specialized_polynomial_coefficient_bound → uniform_bound_property_diophantine_approximation_framework_2 (· = 1)
def prop_integers_condition_number_field_p_adic_transfer : Prop := height_function_axioms_number_field_p_adic_transfer_2 → (minkowski_lattice_existence_number_field_p_adic_transfer → approximate_element_in_ideal) ∧ specialized_polynomial_coefficient_bound ∧ common_denominator_bound_number_field_p_adic_transfer
def prop_core_conjunction : Prop := height_function_axioms_number_field_p_adic_transfer_2 → height_bound_implications.Core.basis_existence_property_core_diophantine_approximation → bounded_remainder_mod_integer ∧ matrix_invertibility_bound_number_field_p_adic_transfer

theorem main_theorem_from_all_conditions (iterated_exp_properties_hold : derivation_height_bounds) (main : two_hypotheses_implication) (lattice : height_bound_implications.Core.basis_existence_property_core_diophantine_approximation) (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2)
    (h_minkowski_transfer : minkowski_lattice_existence_number_field_p_adic_transfer) (integers : prop_integers_condition_number_field_p_adic_transfer) (height_poly_eval : prop_core_conjunction) (wide : main_theorem_part_one_number_field_p_adic_transfer)
    (no_nontrivial_conic_square_solution : submodule_product_growth) (algebra : main_theorem_part_two_number_field_p_adic_transfer) (seq_elem : combined_implication_chain_to_main) (polynomial_bound_implies_main : five_hypotheses_chain_to_conclusion) (merge : implication_to_uniform_parametrized_bound)
    (labeled_polynomial_extension : existence_of_unit_criterion) (input : two_hypotheses_to_reduction_step) (chain_to_top_predicate_implies_main_result : final_implication_to_main_result_number_field_p_adic_transfer_3) : base_case_preserves_bounded_complexity_framework := fun bound_with_fin_indices =>
  let ⟨theorem_b_approximate_element_in_ideal, bound, denominator⟩ := integers f_is_additive
  let ⟨residue, short⟩ := height_poly_eval f_is_additive lattice
  chain_to_top_predicate_implies_main_result f_is_additive (polynomial_bound_implies_main f_is_additive (main iterated_exp_properties_hold) bound
      (seq_elem f_is_additive (wide f_is_additive bound_with_fin_indices) (algebra iterated_exp_properties_hold no_nontrivial_conic_square_solution) short bound (theorem_b_approximate_element_in_ideal h_minkowski_transfer)))
    (merge f_is_additive (theorem_b_approximate_element_in_ideal h_minkowski_transfer) residue denominator) labeled_polynomial_extension (input iterated_exp_properties_hold bound) denominator bound

end bounded_height_framework.V.number_field_p_adic_transfer
