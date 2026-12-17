module
public import Proofs.galois_height_implication
public import Proofs.bounded_height_computation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_model_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField IsDedekindDomain Filter
open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.shift_invariance_bounds

def bounded_height_number_field_structure (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def poly_of_mv_poly_bounded_bounded_model_framework (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, bounded_height_number_field_structure g (q.coeff k)
def algebraic_structure_bounded_at_level (g : ℕ) {γ ι η ζ φ : Type} (𝒜 : polynomial_data_structure γ ι η ζ φ) : Prop :=
  bounded_height_number_field_structure g 𝒜.D ∧ poly_of_mv_poly_bounded_bounded_model_framework g 𝒜.W ∧ (∀ f, poly_of_mv_poly_bounded_bounded_model_framework g (𝒜.be f)) ∧ (∀ f i, poly_of_mv_poly_bounded_bounded_model_framework g (𝒜.y f i)) ∧
    (∀ f i, poly_of_mv_poly_bounded_bounded_model_framework g (𝒜.sc_nnreal f i)) ∧ (∀ f i, poly_of_mv_poly_bounded_bounded_model_framework g (𝒜.substitution_preserves_property f i)) ∧ ∀ f i, poly_of_mv_poly_bounded_bounded_model_framework g (𝒜.off_diagonal_block f i)
def model_bounded_at_level (g : ℕ) {γ Φ B : Type} {s : ℕ} (𝓜 : generating_tuple_data γ s Φ B) : Prop :=
  bounded_height_number_field_structure g 𝓜.dl ∧ poly_of_mv_poly_bounded_bounded_model_framework g 𝓜.W ∧ (∀ f, poly_of_mv_poly_bounded_bounded_model_framework g (𝓜.el f)) ∧ (∀ f, poly_of_mv_poly_bounded_bounded_model_framework g (𝓜.mp f)) ∧
    ∀ β, bounded_height_number_field_structure g (𝓜.P β)

theorem eventually_property_holds_for_polynomials {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, bounded_height_number_field_structure g P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop (∑ a ∈ P.support, (P.coeff a).natAbs)]
    with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem poly_of_mv_poly_eventually_bounded {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : ∀ᶠ g in atTop, poly_of_mv_poly_bounded_bounded_model_framework g q := by
  filter_upwards [eventually_ge_atTop q.natDegree,
    (Filter.eventually_all_finset q.support).2 fun k _ => eventually_property_holds_for_polynomials (q.coeff k)] with g h₁ h₂
  refine ⟨h₁, fun k => ?_⟩
  by_cases hk : q.coeff k = 0
  · rw [hk]
    exact ⟨by simp, by simp⟩
  · exact h₂ k (Polynomial.mem_support_iff.2 hk)

theorem algebraic_structure_eventually_bounded {γ ι η ζ φ : Type} [Finite η] [Finite ζ] [Finite φ] (𝒜 : polynomial_data_structure γ ι η ζ φ) :
    ∀ᶠ g in atTop, algebraic_structure_bounded_at_level g 𝒜 :=
  (eventually_property_holds_for_polynomials _).and <| (poly_of_mv_poly_eventually_bounded _).and <|
    (eventually_all.2 fun _ => poly_of_mv_poly_eventually_bounded _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => poly_of_mv_poly_eventually_bounded _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => poly_of_mv_poly_eventually_bounded _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => poly_of_mv_poly_eventually_bounded _).and
    (eventually_all.2 fun _ => eventually_all.2 fun _ => poly_of_mv_poly_eventually_bounded _)

theorem model_eventually_bounded {γ Φ B : Type} [Finite Φ] [Finite B] {s : ℕ} (𝓜 : generating_tuple_data γ s Φ B) :
    ∀ᶠ g in atTop, model_bounded_at_level g 𝓜 :=
  (eventually_property_holds_for_polynomials _).and <| (poly_of_mv_poly_eventually_bounded _).and <|
    (eventually_all.2 fun _ => poly_of_mv_poly_eventually_bounded _).and <|
    (eventually_all.2 fun _ => poly_of_mv_poly_eventually_bounded _).and (eventually_all.2 fun _ => eventually_property_holds_for_polynomials _)

def p_adic_frobenius_condition (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : witt_mv_polynomial K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    witt_denominator_power p K n (β := β) den ≠ 0 → localization_condition_witt_vector_polynomial_idioms p K n den num e u k P → ∃ 𝒳, submodule_condition_witt_vector_polynomial_idioms p K n den num e u a t κ E k' P 𝒳
def polynomial_auxiliary_condition (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, negation_vector (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → height_bound_algebraic_independence k Q J den → (∀ l, height_bound_algebraic_independence k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, negation_vector (z (.inl (u f))) / J → M ≠ 0 → negation_vector M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ γ,
        localization_condition_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ height_bound_algebraic_independence κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
def number_field_auxiliary_condition {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ n C infinite_place_coefficient_data k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * negation_vector (c g) ≤ J) → 𝒜.representable c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → mv_eval_with_integer_and_ring_vars c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.substitution_preserves_property f i).map (mv_eval_with_integer_and_ring_vars c t)).Separable) →
      M ≠ 0 → negation_vector M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → well_typed_assignment L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L))).Splits →
        (∀ f i, ((𝒜.substitution_preserves_property f i).map (mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L))).Splits) → eval_mod_p c (polynomial_data_structure.scaled_base_point t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.evaluate_be_over_D c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.evaluate_y_over_D c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.evaluate_over_D c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.holds_scheme_height_bounds (cls q) = false → δ < (q : ℕ) ∧ ∀ i, valuation_rigid_element_core_diophantine_approximation (w q) (𝒜.a2_2 c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.evaluate_y_over_D c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.evaluate_over_D c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (𝒜.evaluate_be_over_D c t ϑ (cls q)) - 1 - if 𝒜.holds_scheme_height_bounds (cls q) then (C * (infinite_place_coefficient_data + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.evaluate_be_over_D c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
              R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) infinite_place_coefficient_data ∧ 𝒜.monic_homogeneous_degree_condition c p n f Q₀ (R f)) →
        uniform_shift_bound_section_bundle_quotient κ m J fun l => t (.inl l)
def minimal_polynomial_auxiliary_condition {γ Φ B : Type} {s : ℕ} (𝓜 : generating_tuple_data γ s Φ B) (k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * negation_vector (c g) ≤ J) → 𝓜.representable c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → mv_eval_with_integer_and_ring_vars c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (mv_eval_with_integer_and_ring_vars c t)).Separable) →
      E ≠ 0 → Q * negation_vector E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → well_typed_assignment L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (mv_eval_with_integer_and_ring_vars c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (mv_eval_with_integer_and_ring_vars c fun i => (t i : L))).Splits) → eval_mod_p c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, valuation_rigid_element_core_diophantine_approximation (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (𝓜.val c t ϑ (𝓜.lattice_elem_from_scalars (β q))) - 𝓜.sqrt_expression_nr c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.lattice_elem_from_scalars βi))‖ →
        uniform_shift_bound_section_bundle_quotient κ m J t

def polynomial_bound_holds (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card α + Fintype.card β + Fintype.card σ + Fintype.card φ ≤ g →
    polynomial_auxiliary_condition α β σ φ n k (sum_lo_sq_times g) m (geometric_bound_sequence g m) (geometric_bound_sequence g m)
def number_field_bound_holds (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ ≤ g →
    core_main_condition σ ν ζ φ n k (sum_lo_sq_times g) m (geometric_bound_sequence g m) (geometric_bound_sequence g m)
def galois_structure_bound_holds (ev_join_meet_defect : ℕ → ℕ → ℕ) (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) : Prop :=
  ∀ (δ n : ℕ) (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (infinite_place_coefficient_data k g m : ℕ), 0 < n → 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.substitution_preserves_property f i).natDegree ≤ δ) →
    δ + n + infinite_place_coefficient_data + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ +
      Fintype.card φ ≤ g → algebraic_structure_bounded_at_level g 𝒜 → number_field_auxiliary_condition 𝒜 δ n (ev_join_meet_defect δ n) infinite_place_coefficient_data k (sum_lo_sq_times g) m (geometric_bound_sequence g m) (geometric_bound_sequence g m)
def minimal_structure_bound_holds (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : generating_tuple_data γ s Φ B) (k g m : ℕ), 0 < s → 0 < k →
    s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g → model_bounded_at_level g 𝓜 →
    minimal_polynomial_auxiliary_condition 𝓜 k (sum_lo_sq_times g) m (geometric_bound_sequence g m) (geometric_bound_sequence g m)

theorem main_equivalence_bounded_model_framework : main_existence_statement_witt_vector_polynomial_idioms ↔ ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, p_adic_frobenius_condition s n k t a κ E k' :=
  Iff.rfl

variable {ev_join_meet_defect : ℕ → ℕ → ℕ} {sum_lo_sq_times : ℕ → ℕ} {geometric_bound_sequence : ℕ → ℕ → ℕ}

theorem polynomial_bound_holds.polynomial_bound_implies_main (h : polynomial_bound_holds sum_lo_sq_times geometric_bound_sequence) : filtered_submodule_main_theorem :=
  fun α β σ φ _ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h α β σ φ n k _ m hn hk le_rfl⟩⟩

theorem number_field_bound_holds.number_field_bound_implies_main (h : number_field_bound_holds sum_lo_sq_times geometric_bound_sequence) : core_existence_statement :=
  fun σ ν ζ φ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h σ ν ζ φ n k _ m hn hk le_rfl⟩⟩

theorem galois_structure_bound_holds.galois_bound_implies_main (h : galois_structure_bound_holds ev_join_meet_defect sum_lo_sq_times geometric_bound_sequence) : core_galois_main_statement := by
  intro δ n hn
  refine ⟨ev_join_meet_defect δ n, fun γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 infinite_place_coefficient_data k hk hW hm => ?_⟩
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (δ + n + infinite_place_coefficient_data + k + Fintype.card γ + Fintype.card σ + Fintype.card ν +
    Fintype.card η + Fintype.card ζ + Fintype.card φ)).and (algebraic_structure_eventually_bounded 𝒜)).exists
  exact ⟨_, fun m => ⟨_, _, h δ n γ σ ν η ζ φ 𝒜 infinite_place_coefficient_data k g m hn hk hW hm hg hb⟩⟩

theorem minimal_structure_bound_holds.minimal_bound_implies_main (h : minimal_structure_bound_holds sum_lo_sq_times geometric_bound_sequence) : core_height_bound_statement := by
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B)).and
    (model_eventually_bounded 𝓜)).exists
  exact ⟨_, fun m => ⟨_, _, h γ Φ B s 𝓜 k g m hs hk hg hb⟩⟩

def scaled_bound_bounded_model_framework_2 (size : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := (geometric_bound_sequence (size g) m + 1) * size g
def polynomial_bound_with_size (sum_lo_sq_times : ℕ → ℕ) (size : ℕ → ℕ → ℕ) : Prop :=
  ∀ B : ℕ → ℕ, finite_type_bound_property B → polynomial_bound_holds sum_lo_sq_times fun g m => (B (size g m) + 1) * size g m
def polynomial_to_number_field_transfer (size : ℕ → ℕ) : Prop :=
  ∀ (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ), polynomial_bound_holds sum_lo_sq_times geometric_bound_sequence → number_field_bound_holds (sum_lo_sq_times ∘ size) (scaled_bound_bounded_model_framework_2 size geometric_bound_sequence)
def number_field_to_galois_transfer (ev_join_meet_defect : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ), number_field_bound_holds sum_lo_sq_times geometric_bound_sequence → galois_structure_bound_holds ev_join_meet_defect (sum_lo_sq_times ∘ size) (scaled_bound_bounded_model_framework_2 size geometric_bound_sequence)
def size_compatibility_condition (ev_join_meet_defect : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ), galois_structure_bound_holds ev_join_meet_defect sum_lo_sq_times geometric_bound_sequence → minimal_structure_bound_holds (sum_lo_sq_times ∘ size) (scaled_bound_bounded_model_framework_2 size geometric_bound_sequence)

theorem iterated_size_composition {B : ℕ → ℕ} {size_composition : ℕ → ℕ → ℕ} {size₁ size₂ size_two : ℕ → ℕ} (hB : finite_type_bound_property B)
    (h₀ : polynomial_bound_with_size sum_lo_sq_times size_composition) (h₁ : polynomial_to_number_field_transfer size₁) (h₂ : number_field_to_galois_transfer ev_join_meet_defect size₂) (h₃ : size_compatibility_condition ev_join_meet_defect size_two) :
    minimal_structure_bound_holds (((sum_lo_sq_times ∘ size₁) ∘ size₂) ∘ size_two) (scaled_bound_bounded_model_framework_2 size_two (scaled_bound_bounded_model_framework_2 size₂ (scaled_bound_bounded_model_framework_2 size₁
      fun g m => (B (size_composition g m) + 1) * size_composition g m))) :=
  h₃ _ _ (h₂ _ _ (h₁ _ _ (h₀ B hB)))

end bounded_height_framework.height_bound_implications.bounded_model_framework
