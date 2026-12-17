module
public import Proofs.germ_inductive_height

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup
open Fintype (card)

structure derivation_rank_kernel_structure {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K) : Prop where
  rank : r < card κ ∧ c + 2 ≤ 2 * card κ
  lie_subalgebra_setup : lie_subalgebra_adelic_transcendence_setup (Submodule.span K (Set.range b))
  span_kernel_image : lie_subalgebra_adelic_transcendence_setup (Submodule.span K (Set.range fun a => b (.inl (.inl a))))
  kernel : ∀ x, log_deriv_pairing f g (b (.inl x)) = 0
  ne_zero : log_deriv_pairing f g (b (.inr ())) ≠ 0
  radical : ∀ a x, log_deriv_pairing f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0
  det_ne_zero_2 : (Matrix.of fun a a' => log_deriv_pairing f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def bounded_ratio_condition_height_bound_roth_theorem (R : ℕ) {K ι κ : Type} [Field K] [Fintype κ] (f : ι → K) (γ : κ → K) : Prop :=
  ∀ (l : κ) (e : κ → ℤ), (∀ i, |e i| ≤ R) → ∑ i, e i * (γ i / γ l) = 0 ∨ ∑ i, e i * (γ i / γ l) ∈ Set.range f

def derivation_algebra : Prop := ∀ (𝒢 𝒢' : Germ ℚ) (ε : 𝒢.structure_embedding 𝒢') (X L : ℕ) (κ β : Type) [Fintype κ] [Fintype β]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 2 ≤ X → 𝒢.is_t_function_of_n X L v u →
    ∃ (n : ℕ) (v' : κ ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K) (u' : β → Derivation ℚ 𝒢'.K 𝒢'.K), 𝒢'.is_t_function_of_n X L v' u' ∧
      (∀ x, (∀ i, v' (.inl i) (ε.j x) = ε.j (v i x)) ∧ (∀ i, v' (.inr i) (ε.j x) = 0) ∧ ∀ i, u' i (ε.j x) = ε.j (u i x)) ∧
      (lie_subalgebra_adelic_transcendence_setup (Submodule.span 𝒢.K (Set.range v)) → lie_subalgebra_adelic_transcendence_setup (Submodule.span 𝒢'.K (Set.range v')))

def derivation_span_decomposition_height_bound_roth_theorem : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ] (f g : κ → 𝒢.K)
  (v : μ → Derivation ℚ 𝒢.K 𝒢.K), let W := Submodule.span 𝒢.K (Set.range v)
  𝒢.valuation_compatibility_state_machine_expansion a X L 4 → 𝒢.lifting_hypotheses a X L f → (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (g i)) → 𝒢.independent_pair_structure X L v → lie_subalgebra_adelic_transcendence_setup W → (∃ i, g i = 1) →
  (∀ y : κ → 𝒢.K, ∃ d ∈ W, ∀ i, d (f i) / f i = y i) → (∀ d ∈ W, (∀ i, d (f i) / f i = 0 ∧ d (g i) = 0) → d = 0) →
    ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.independent_pair_structure X (L + threshold_power a 4) b ∧
      Submodule.span 𝒢.K (Set.range b) = W ∧ derivation_rank_kernel_structure f g b

def rational_linear_form_bound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : Option Nat.Primes) (R : ℕ) (x u u' : ι → ℚ)
  (I : κ → ι) (g y y' : κ → ℚ), 0 < R → (∀ l, x l ≠ 0) → witt_coefficient_filter_condition w 1 x u → witt_coefficient_filter_condition w 1 x u' → (∀ i, weighted_norm_adelic_transcendence_setup w (g i) ≤ 1) →
  ∑ i, g i * (u (I i) / x (I i)) = 0 → ∑ i, g i * (u' (I i) / x (I i)) = 0 →
  (∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
    ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) →
    weighted_norm_adelic_transcendence_setup w (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤
      w.elim (2 * card κ : ℝ) fun q => if ∀ i, |padicValRat q (x (I i))| ≤ R then 1 else ((q : ℕ) : ℝ)

def bracket_height_bound : Prop := ∀ (𝒢 : Germ ℚ) (a X L R r c : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : ι → 𝒢.K)
  (f₀ g₀ : κ → 𝒢.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K) (ϑ : ℚ) (Λ : ℝ) (S : Finset Nat.Primes),
  𝒢.valuation_compatibility_state_machine_expansion a X L 4 → 𝒢.lifting_hypotheses a X L f → 𝒢.lifting_hypotheses a X L f₀ → (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (g₀ i)) → 𝒢.independent_pair_structure X L b →
  LinearIndependent ℚ (𝒢.row_at_label b f).row → derivation_rank_kernel_structure f₀ g₀ b → ϑ ≠ 0 → 0 < R →
  is_algebraic_bounded_solution_search_encoding (𝒢.z.val ∘ f) (𝒢.row_at_label b f) (Real.exp (-Λ)) (fun x => ϑ * 𝒢.z.val (log_deriv_pairing f₀ g₀ (b x))) →
  (∀ w, ∃ (I : κ → ι) (γ : κ → 𝒢.K), (∀ x, log_deriv_pairing (f ∘ I) γ (b x) = log_deriv_pairing f₀ g₀ (b x)) ∧ bounded_ratio_condition_height_bound_roth_theorem R f γ ∧
    ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (γ i) ∧ (weighted_norm_adelic_transcendence_setup w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R) →
    witt_vector_bound (𝒢.z.val ∘ f) (𝒢.row_at_label (b ∘ .inl ∘ .inl) f) (𝒢.row_at_label (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f)
      ((c / 2 + 1) * Λ - c / 2 * ∑ q ∈ S, Real.log (q : ℕ) - 9 * (a + 1) ^ 2)

def derivation_coefficient_extraction_height_bound_roth_theorem : Prop := ∀ (𝒢 : Germ ℚ) (a X L R : ℕ) (h : ℝ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (g : κ → 𝒢.K), let x := 𝒢.z.val ∘ f; let V := 𝒢.row_at_label v f
  𝒢.valuation_compatibility_state_machine_expansion a X L 4 → R ≤ a → 𝒢.lifting_hypotheses a X L f → 𝒢.independent_pair_structure X L v → (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (g i)) →
  (∀ I, (scaled_submatrix x V I).det ≠ 0 → logHeight ((scaled_submatrix x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g)) ≤ h) →
    ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.lifting_hypotheses (card κ * (card ι * (2 * R + 1)) ^ card κ) X (L + threshold_power a 4) f' ∧
      (∀ k, logHeight₁ (𝒢.z.val (f' k)) ≤ h + card κ * R) ∧ ∀ I, (scaled_submatrix x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
        (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 4) (γ i)) ∧ 𝒢.z.val ∘ γ = (scaled_submatrix x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
          (∀ i, log_deriv_pairing (f ∘ I) γ (v i) = g i) ∧ bounded_ratio_condition_height_bound_roth_theorem R f' γ

def derivation_lie_algebra : Prop := germ_closure_properties_height_bound_roth_theorem_2 → germ_base_case_and_morphism_compatibility → derivation_algebra
def norm_boundedness_and_linear_algebra : Prop := commutator_log_deriv_identity → lie_algebra_decomposition_property_adelic_transcendence_setup → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → derivation_span_decomposition_height_bound_roth_theorem
def padic_norm_comparison_lemmas : Prop := modular_forms_eisenstein_galois.product_formula_axiom → rational_smallness_equivalence → rational_linear_form_bound
def weight_valuation_wronskian : Prop := commutator_log_deriv_identity → modular_forms_eisenstein_galois.product_formula_axiom → matrix_factorization → bilinear_form_height_bound_height_bound_roth_theorem → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition →
  rational_linear_form_bound → bracket_height_bound
def implication_chain_5_height_bound_roth_theorem_3 : Prop := germ_closure_properties_height_bound_roth_theorem_2 → germ_dual_derivations → derivation_coefficient_extraction_height_bound_roth_theorem
def valuation_derivation_germ_bounds : Prop := modular_forms_eisenstein_galois.product_formula_axiom → rational_smallness_equivalence → general_field_invertible_submatrix → submatrix_bound_and_trivial_cases → matrix_factorization → solution_height_bound_height_bound_roth_theorem → bounded_denominators_finite_primes_height_bound_roth_theorem_3 →
  germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_base_case_and_morphism_compatibility → rational_point_bound_property → matrix_word_data → germ_dual_derivations → derivation_algebra → derivation_span_decomposition_height_bound_roth_theorem →
  bracket_height_bound → derivation_coefficient_extraction_height_bound_roth_theorem → germ_inductive_step_three

end bounded_height_framework_2.V.height_bound_roth_theorem
