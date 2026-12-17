import Proofs.height_one_valuation_isometry
import Proofs.lattice_approximation_property

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev witt_polynomial_ring (ι : Type) : Type := computable_with_exp_bound K fun _ : ι => n

def witt_eval_hom_number_field_height_closure {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
  eval₂Hom (WittVector.map (algebraMap K S)) x

def witt_poly_algebra_map {σ ι : Type} (e : σ → ι) : witt_polynomial_ring K n σ →ₐ[K] witt_polynomial_ring K n ι :=
  ev K _ fun s => teichm_ller_lift p _ K (e s)

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def witt_poly_element : witt_vector_family p β (witt_polynomial_ring K n (α ⊕ β)) := fun l =>
  witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p _ K (.inl a)) den * teichm_ller_lift p _ K (.inr l) -
    witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)

def witt_poly_invertibility_element : witt_polynomial_ring K n (α ⊕ β) :=
  (witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)

def witt_divisibility_property (A : witt_polynomial_ring K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : witt_vector_family p (α ⊕ β) S),
    (witt_eval_hom_number_field_height_closure p K (x ∘ .inl) den).coeff 0 ≠ 0 →
    (∀ l, witt_eval_hom_number_field_height_closure p K (x ∘ .inl) den * x (.inr l) = witt_eval_hom_number_field_height_closure p K (x ∘ .inl) (num l)) →
    ev K _ x A = 0

def witt_submodule_construction {ι κ : Type} (t : ℝ) (k : ℕ) (r : witt_vector_family p κ (witt_polynomial_ring K n ι)) :
    Submodule K (witt_polynomial_ring K n ι) :=
  (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 k).map
    (ev K (fun _ : κ => n) r).toLinearMap

def witt_transfer_operator_exists [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
    witt_poly_invertibility_element p K n (β := β) den ≠ 0 →
    ∃ T : witt_polynomial_ring K n (α ⊕ β) →ₗ[K] witt_polynomial_ring K n (α ⊕ β),
      (∀ N A, T (witt_poly_algebra_map p K n .inl N * A) = witt_poly_algebra_map p K n .inl N * T A) ∧
      T 1 = witt_poly_invertibility_element p K n den ^ (n * t) ∧
      (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
        A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ → T A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
      ∀ (b : ℕ) A, t ≤ b → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b → witt_divisibility_property p K n den num A →
        witt_poly_invertibility_element p K n den ^ (n * (b - t)) * T A ∈
          witt_submodule_construction p K n t b (witt_poly_element p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + n * c * b : ℕ)

def differential_degree_bound : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ) (I : grid_index_type fun _ : ι => n) (A : witt_polynomial_ring K n ι), (∀ i, (F i).totalDegree ≤ c) →
    A ∈ witt_submodule_construction p K n t k (fun i => witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p _ K) (F i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b →
    D p K I A ∈ witt_submodule_construction p K n (t - field_extension_degree p 1 I) k (fun i => witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p _ K) (F i)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + c * k)

def differential_coefficient_span : Prop :=
  ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : witt_polynomial_ring K n ι)
    (I : grid_index_type fun _ : ι => n), 0 < n → F.totalDegree ≤ c → field_extension_degree p 1 I < e →
    let g := (witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p _ K) F).coeff 0 ^ p ^ (n - 1)
    g ^ e * D p K I A ∈
        Submodule.span K {x | ∃ I', field_extension_degree p 1 I' ≤ field_extension_degree p 1 I ∧ x = D p K I' (g * A)} *
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c * e : ℕ) ∧
      ∀ (a : ℕ) (b : ℝ), A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b →
        D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + c * e)

def variable_inclusion_compat : Prop :=
  ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
    (∀ (τ : ι → ℝ) γ A, A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (τ ∘ e) γ → witt_poly_algebra_map p K n e A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ) ∧
    (∀ I, ∃ I', field_extension_degree p 1 I' = field_extension_degree p 1 I ∧
      ∀ A, witt_poly_algebra_map p K n e (D p K I A) = D p K I' (witt_poly_algebra_map p K n e A)) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (x : witt_vector_family p ι S) A,
      ev K _ x (witt_poly_algebra_map p K n e A) = ev K _ (x ∘ e) A) ∧
    (∀ h, witt_poly_algebra_map p K n e (map_stab p _ K h) = map_stab p _ K (rename e h)) ∧
    ∀ {κ κ' : Type} (e' : κ → κ') (r : witt_vector_family p κ (witt_polynomial_ring K n σ))
      (r' : witt_vector_family p κ' (witt_polynomial_ring K n ι)) (k : ℕ), Function.Injective e' →
      (∀ i, witt_vector_prefix_eq n (WittVector.map (witt_poly_algebra_map p K n e).toRingHom (r i)) (r' (e' i))) →
      (bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r).map (witt_poly_algebra_map p K n e).toLinearMap ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r'

def option_variable_extension : Prop :=
  ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : witt_polynomial_ring K n ζ), 0 < n → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
    ∃ R' : witt_polynomial_ring K n (Option ζ), R' ∈ weight_eq_submodule p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
      ∀ (S : Type) [Field S] [Algebra K S] (x : witt_vector_family p (Option ζ) S) (y : witt_vector_family p ζ S),
        (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def witt_coeff_power (a : α) : witt_polynomial_ring K n (α ⊕ β) :=
  (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)

structure localization_condition_number_field_height_closure {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ)
    (P : witt_polynomial_ring K n (α ⊕ β)) : Prop where
  deg : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k
  loc : ∀ f, ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k,
    witt_divisibility_property p K n den num (P - witt_coeff_power p K n (u f) * R)
  top : ∃ (Q : witt_polynomial_ring K n σ) (γ : ℝ) (A : witt_polynomial_ring K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧
    Q ∈ weight_eq_submodule p _ K 1 γ ∧ γ ≤ k ∧ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
    witt_divisibility_property p K n den num (witt_poly_invertibility_element p K n den ^ j *
      witt_poly_algebra_map p K n (fun s => .inl (e s)) Q - witt_poly_algebra_map p K n .inl A * P)

structure submodule_condition_number_field_height_closure {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ)
    (P : witt_polynomial_ring K n (α ⊕ β)) (𝒳 : Submodule K (witt_polynomial_ring K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ →
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ → 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k', witt_coeff_power p K n (u f) ^ a * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' ∧
    witt_poly_invertibility_element p K n den ^ E * (X - witt_coeff_power p K n (u f) ^ a * B) ∈
      bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k' (witt_poly_element p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    witt_poly_invertibility_element p K n den ^ E * map_stab p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k' (witt_poly_element p K n den num)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k'

end

def submodule_existence_number_field_height_closure : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β]
      [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
      (P : witt_polynomial_ring K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e →
      den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
      witt_poly_invertibility_element p K n (β := β) den ≠ 0 → localization_condition_number_field_height_closure p K n den num e u k P →
      ∃ 𝒳, submodule_condition_number_field_height_closure p K n den num e u a t κ E k' P 𝒳

abbrev int_to_witt_map (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) :
    MvPolynomial α (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :=
  MvPolynomial.map (Int.castRingHom _) F

def hilbert_irreducibility_criterion_number_field_height_closure : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ)
      (num : β → MvPolynomial α ℤ) (e : σ → α) (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → Function.Injective e →
      (∀ l, bounded_height_framework.negation_vector (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → bounded_height_framework.height_bound_algebraic_independence k Q J den → (∀ l,
          bounded_height_framework.height_bound_algebraic_independence k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) →
      Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, bounded_height_framework.negation_vector (z (.inl (u f))) / J → M ≠ 0 → bounded_height_framework.negation_vector M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ γ,
        localization_condition_number_field_height_closure p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (int_to_witt_map p den) (fun l => int_to_witt_map p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ bounded_height_framework.height_bound_algebraic_independence κ m J H ∧
        eval (fun s => z (.inl (e s))) H = 0

def algebraic_hypotheses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), witt_transfer_operator_exists p K n den num) ∧
    differential_degree_bound p K n ∧ differential_coefficient_span p K n ∧ variable_inclusion_compat p K n ∧ option_variable_extension p K n

def main_theorem_implication_number_field_height_closure_2 : Prop :=
  bounded_height_framework.height_bound_implications.Core.core_property_statement → matrix_construction_property → algebraic_hypotheses → submodule_existence_number_field_height_closure → hilbert_irreducibility_criterion_number_field_height_closure

def reduced_implication : Prop := algebraic_hypotheses → hilbert_irreducibility_criterion_number_field_height_closure → height_bound_existence_number_field_height_closure

end multivariate_polynomial_homogeneous.number_field_height_closure
