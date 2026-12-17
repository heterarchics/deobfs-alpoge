module
public import Proofs.valuation_rigidity_spectrum
public import Proofs.lattice_approximation_basis
public import Proofs.diophantine_core_condition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.height_bound_implications.ratio_in_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev local_chart_data_theta_series_lie_algebra (ι : Type) : Type := computable_with_exp_bound K fun _ : ι => n
def witt_eval_hom_witt_vector_polynomial_idioms {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S := eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : local_chart_data_theta_series_lie_algebra K n σ →ₐ[K] local_chart_data_theta_series_lie_algebra K n ι := ev K _ fun s => teichm_ller_lift p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : valuation_ring_structure p β (local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) := fun l =>
  witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p _ K (.inl a)) den * teichm_ller_lift p _ K (.inr l) - witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p _ K (.inl a)) (num l)
def witt_denominator_power : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) := (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)
def witt_vanishing_criterion (A : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) : Prop := ∀ (S : Type) [Field S] [Algebra K S] (x : valuation_ring_structure p (α ⊕ β) S),
  (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) den * x (.inr l) = witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def perturbed_point {ι κ : Type} (t : ℝ) (k : ℕ) (r : valuation_ring_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) : Submodule K (local_chart_data_theta_series_lie_algebra K n ι) :=
  (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def witt_inverse_coefficient_bound : Prop := ∀ {ι : Type} (c : ℕ) (derivation_structure_standard_etale_charts : WittVector p (local_chart_data_theta_series_lie_algebra K n ι)), 0 < n → derivation_structure_standard_etale_charts.coeff 0 ≠ 0 →
  (∀ j < n, derivation_structure_standard_etale_charts.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (local_chart_data_theta_series_lie_algebra K n ι)), WittVector.map (algebraMap _ _) derivation_structure_standard_etale_charts * E = 1 → ∀ j < n,
    ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (derivation_structure_standard_etale_charts.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
def alg_closed_projection_existence [Fintype α] [Fintype β] : Prop := ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  witt_denominator_power p K n (β := β) den ≠ 0 → ∃ T : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →ₗ[K] local_chart_data_theta_series_lie_algebra K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 = witt_denominator_power p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ →
      T A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b → witt_vanishing_criterion p K n den num A →
      witt_denominator_power p K n den ^ (n * (b - t)) * T A ∈ perturbed_point p K n t b (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + n * c * b : ℕ)
def witt_derivative_filtration_bound : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : spanning_communicator_condition fun _ : ι => n) (A : local_chart_data_theta_series_lie_algebra K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ perturbed_point p K n t k (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p _ K) (F i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b →
  D p K I A ∈ perturbed_point p K n (t - degree_2 p 1 I) k (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p _ K) (F i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + c * k)
def witt_differential_divisibility : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : local_chart_data_theta_series_lie_algebra K n ι)
  (I : spanning_communicator_condition fun _ : ι => n), 0 < n → F.totalDegree ≤ c → degree_2 p 1 I < e →
  let g := (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', degree_2 p 1 I' ≤ degree_2 p 1 I ∧ x = D p K I' (g * A)} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b → D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + c * e)
def pullback_properties : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (τ ∘ e) γ → pull p K n e A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ) ∧
  (∀ I, ∃ I', degree_2 p 1 I' = degree_2 p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : valuation_ring_structure p ι S) A, ev K _ x (pull p K n e A) = ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (d_minus p _ K h) = d_minus p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : valuation_ring_structure p κ (local_chart_data_theta_series_lie_algebra K n σ)) (r' : valuation_ring_structure p κ' (local_chart_data_theta_series_lie_algebra K n ι)) (k : ℕ), Function.Injective e' →
    (∀ i, row_index n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (evaluation_submodule_bounded_height_framework p K n k r).map (pull p K n e).toLinearMap ≤ evaluation_submodule_bounded_height_framework p K n k r'
def generic_point_condition_nash_blowing_up_tower : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : local_chart_data_theta_series_lie_algebra K n ζ), 0 < n → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  ∃ R' : local_chart_data_theta_series_lie_algebra K n (Option ζ), R' ∈ weight_eq_submodule p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : valuation_ring_structure p (Option ζ) S) (y : valuation_ring_structure p ζ S), (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def localized_power (a : α) : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) := (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
structure localization_condition_witt_vector_polynomial_idioms {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ) (P : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) : Prop where
  deg : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k
  loc : ∀ f, ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k, witt_vanishing_criterion p K n den num (P - localized_power p K n (u f) * R)
  top : ∃ (Q : local_chart_data_theta_series_lie_algebra K n σ) (γ : ℝ) (A : local_chart_data_theta_series_lie_algebra K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧ Q ∈ weight_eq_submodule p _ K 1 γ ∧ γ ≤ k ∧ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
    witt_vanishing_criterion p K n den num (witt_denominator_power p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P)
structure submodule_condition_witt_vector_polynomial_idioms {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ) (P : local_chart_data_theta_series_lie_algebra K n (α ⊕ β))
    (𝒳 : Submodule K (local_chart_data_theta_series_lie_algebra K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ → 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k', localized_power p K n (u f) ^ a * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' ∧
    witt_denominator_power p K n den ^ E * (X - localized_power p K n (u f) ^ a * B) ∈ evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    witt_denominator_power p K n den ^ E * d_minus p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k'
end

def main_existence_statement_witt_vector_polynomial_idioms : Prop := ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    witt_denominator_power p K n (β := β) den ≠ 0 → localization_condition_witt_vector_polynomial_idioms p K n den num e u k P → ∃ 𝒳, submodule_condition_witt_vector_polynomial_idioms p K n den num e u a t κ E k' P 𝒳

abbrev up (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) : MvPolynomial α (WittVector p (probabilistic_independence_bounds.alg_closure p)) :=
  MvPolynomial.map (Int.castRingHom _) F
def filtered_submodule_main_theorem : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, iterate_F_R (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → height_bound_algebraic_independence k Q J den → (∀ l, height_bound_algebraic_independence k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, iterate_F_R (z (.inl (u f))) / J → M ≠ 0 → iterate_F_R M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.alg_closure p) τ γ,
        localization_condition_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.alg_closure p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ height_bound_algebraic_independence κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def combined_conclusion_height_bound_roth_theorem : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)),
    alg_closed_projection_existence p K n den num) ∧ witt_derivative_filtration_bound p K n ∧ witt_differential_divisibility p K n ∧ pullback_properties p K n ∧ generic_point_condition_nash_blowing_up_tower p K n
def hypotheses_imply_main_witt_vector_polynomial_idioms : Prop := combined_conclusion_height_bound_roth_theorem → main_existence_statement_witt_vector_polynomial_idioms
def implication_to_number_field_height_approximation_3 : Prop := core_property_statement → shifted_basis_existence_property → combined_conclusion_height_bound_roth_theorem → main_existence_statement_witt_vector_polynomial_idioms → filtered_submodule_main_theorem
def hypotheses_imply_height_witt_vector_polynomial_idioms : Prop := combined_conclusion_height_bound_roth_theorem → filtered_submodule_main_theorem → bounded_degree_submodule_graded_submodule_complex_bounds

end bounded_height_framework_2.height_bound_implications.ratio_in_submodule
