module
public import Proofs.diophantine_approximation_witt
public import Proofs.graded_ideal_witt_constructions

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def witt_filter_submodule {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) : Submodule K S :=
  (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def witt_coefficient_membership_witt_vector_valuation_filtration_2 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ) (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ witt_filter_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end

def witt_filtration_axioms_witt_vector_valuation_filtration_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (witt_filter_submodule p K n x) ∧ (1 : S) ∈ witt_filter_submodule p K n x 0 ∧
    (∀ a b y z, y ∈ witt_filter_submodule p K n x a → z ∈ witt_filter_submodule p K n x b → y * z ∈ witt_filter_submodule p K n x (a + b)) ∧
    (∀ l, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 1 (x l)) ∧ (∀ m : ℤ, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 0 m) ∧
    (∀ (c : ℕ) a b, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c a → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c b → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (a + b) ∧ witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c a → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c' b → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (y l)) →
      witt_filter_submodule p K n y k ≤ witt_filter_submodule p K n x (c * k)

def teichmuller_lift_bound_witt_vector_valuation_filtration_2 : Prop := ∀ G c n : ℕ, ∃ c' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)) → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p u) →
    witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c' θ

def teichmuller_unit_filtration : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ witt_filter_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ witt_filter_submodule p K n x ((c + 1) * k : ℕ)

def splitting_field_filtration : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ witt_filter_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ witt_filter_submodule p K n x k

def action_2 {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def integral_dependence_filtration : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : computable_with_exp_bound K fun _ : ζ => n) (y : Ω),
    (∀ i, (action_2 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, action_2 ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ witt_filter_submodule p K n x k'

def symmetric_polynomial_identity : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, action_2 ε i ^ E

def hasse_deriv_factorization : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j = (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1), (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)

def hensel_lift_witt_vectors : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i => (Θ i).coeff 0

def filtration_transfer_main : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ) (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (σ ⊕ ν) Ω) (β : WittVector p Ω)
      (Z : main_hypothesis_structure_valuation_geometric_conditions_2 p ζ Ω), let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)
      Function.Injective (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x) → (ring_hom_from_pq c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, ring_hom_from_pq c' x 𝒜.D * Z i = poly_eval_via_split_hom c' x 0 (𝒜.z f i)) → ring_hom_from_pq c' x 𝒜.D * β = poly_eval_via_split_hom c' x 0 (𝒜.β f) →
      ∃ y ∈ witt_filter_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Z k,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k, 𝒜.witt_vector_height_bounds p n c f Q₀ R

abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure hasse_deriv_lift_condition {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (ring_hom_from_pq c x ℬ.D) →
    let χ := ring_hom_from_pq c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f, IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, ring_hom_from_pq c x ℬ.D * β = poly_eval_via_split_hom c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, ring_hom_from_pq c x ℬ.D * Z w = poly_eval_via_split_hom c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) * (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) = (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := ring_hom_from_pq c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      ring_hom_from_pq c x ℬ.D ≠ 0

def infinite_place_bounds : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), ∃ ℬ, hasse_deriv_lift_condition 𝒜 M τ ℬ

def tau_represents_power_sum {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop := ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, action_2 ε i ^ E

def witt_vector_evaluation_condition {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ) (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
    (ring_hom_from_pq c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : main_hypothesis_structure_valuation_geometric_conditions_2 p ζ S), poly_eval_via_split_hom c' x Θ 𝒜.W = 0 →
        (∀ i, ring_hom_from_pq c' x 𝒜.D * Z i = poly_eval_via_split_hom c' x Θ (𝒜.z f i)) → ring_hom_from_pq c' x 𝒜.D * β = poly_eval_via_split_hom c' x Θ (𝒜.β f) →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ Z R

def uniform_witt_lift_bound : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.minimal_polynomial_condition_valuation_derivation_framework I → tau_represents_power_sum E τ → hasse_deriv_lift_condition 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) f Q₀, ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → witt_vector_evaluation_condition 𝒜 p n k c f Q₀ →
      ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k', ℬ.witt_vector_height_bounds p n c f Q₀ R'

def hasse_lift_preserves_decay : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (M E : ℕ)
  τ ℬ (d e : ℕ) (δ C : ℝ), 0 < E → 𝒜.minimal_polynomial_condition_valuation_derivation_framework I → tau_represents_power_sum E τ → hasse_deriv_lift_condition 𝒜 M τ ℬ →
    ℬ.main_height_bound_statement_witt_vector_valuation_filtration_2 I d e δ C → 𝒜.main_height_bound_statement_witt_vector_valuation_filtration_2 I d e δ C

def main_implication_chain_1_witt_vector_valuation_filtration_2 : Prop := witt_filtration_axioms_witt_vector_valuation_filtration_2 → teichmuller_lift_bound_witt_vector_valuation_filtration_2 → teichmuller_unit_filtration → splitting_field_filtration → integral_dependence_filtration
def main_implication_chain_2_witt_vector_valuation_filtration_2 : Prop := witt_filtration_axioms_witt_vector_valuation_filtration_2 → integral_dependence_filtration → hasse_deriv_factorization → hensel_lift_witt_vectors → filtration_transfer_main → uniform_witt_lift_bound

theorem main_theorem_witt_vector_valuation_filtration_2 (sum : symmetric_polynomial_identity) (base : infinite_place_bounds) (form : uniform_witt_lift_bound) (lift : hasse_lift_preserves_decay) : trivial_predicate_implication := by
  intro h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d _ hn cylinder_indicator triple_from_pair δ hδ C
  obtain ⟨M, hM⟩ : ∃ M, ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M := by
    obtain ⟨M₁, h₁⟩ := (Set.finite_range fun f => (𝒜.β f).natDegree).bddAbove
    obtain ⟨M₂, h₂⟩ := (Set.finite_range fun q : φ × ζ => (𝒜.z q.1 q.2).natDegree).bddAbove
    exact ⟨max M₁ M₂, fun f => ⟨le_max_of_le_left (h₁ ⟨f, rfl⟩), fun i => le_max_of_le_right (h₂ ⟨(f, i), rfl⟩)⟩⟩
  obtain ⟨E, k', hE, hk, form⟩ := form 𝒜.W.natDegree M n k hn
  obtain ⟨τ, hτ⟩ := sum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬ⟩ := base γ σ ν ζ φ 𝒜 M τ
  have et' : ℬ.minimal_polynomial_condition_valuation_derivation_framework I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, poly_eval_via_split_hom]
  have h_decomp_symm : ℬ.decomposition_existence_witt_vector_valuation_filtration_2 I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, g, h₀, he, hg, hR⟩ := triple_from_pair p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM cylinder_indicator hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', g, h₀, he, hg, fun i =>
      ⟨mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  exact lift γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C hE cylinder_indicator hτ hℬ
    (h γ σ (Option ν) _ φ ℬ I n k' e d (by simp [hℬ.trivial]) hn et' h_decomp_symm δ hδ C)

end bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
