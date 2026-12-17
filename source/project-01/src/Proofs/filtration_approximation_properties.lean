import Proofs.derivation_valuation_bound_2
import Proofs.graded_module_annihilation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (dual_basis_structure_galois_valuation_descent p_basis_structure approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass d_minus)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
def auxiliary_diophantine_approximation_property : Prop := induction_scheme_over_fields fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M n b l N (x : Fin M → R) (s : Fin n → R) (X : Fin b → R) (e : Fin b → Fin l → R) h (θ d : R) (m c a q j J : ℕ),
  matrix_determinant_valuation_condition (k := Ω) y (D <| .inr ·) x m s X e h N → (∀ i, θ * x i ∈ card_product_bound_T Ω s ^ c) → d ≠ 0 → 0 < m → a = l + 2 + N → p = m * (c * a + 1) * j + 1 →
  J + m * c * q = (m * (c * a + 1) - 1) * j + 1 → m * q ≤ a * j → (∀ i, ∃ (P : MvPolynomial κ Ω) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧ P.totalDegree < p ∧ B ≤ j ∧
    A + m * (c * a + 1) * q ≤ p ∧ X i ^ A * (∏ j, e i j) ^ B * (X i ^ (m * (c * a + 1) * q) * MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ card_product_bound_T Ω x ^ A) →
  is_leading_term_filtered_submodule_leading_term_transcendence p y C ((span Ω {θ ^ a} * card_product_bound_T Ω s * card_product_bound_T Ω x ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d}) (span Ω {θ ^ a} * card_product_bound_T Ω s * card_product_bound_T Ω x ^ a)
def submodule_membership_property : Prop := induction_on_setup dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D _ => ∀ W, GoodValuationFamily W → ∀ m > 0, ∀ n (s : Fin n → R), s ≠ 0 → (∀ i, uniform_derivation_bound D m (s i)) → quotients_generate_top Ω (range s) →
  ∃ (M a c : ℕ) (x : Fin M → R) (θ : R), insert 1 (range y) ⊆ range x ∧ adjoin Ω (range x) = ⊤ ∧ θ ≠ 0 ∧ 0 < a ∧ 0 < c ∧ (∀ i, θ * x i ∈ card_product_bound_T Ω s ^ c) ∧
    ∀ q, ∀ d ≠ (0 : R), ∀ K : Submodule Ω R, θ ^ (m * (c * a + 1) * q) * d ∈ K → unique_min_weight_coeff W t y (m * (c * a + 1)) (m * c * q) (span Ω {θ ^ a} * card_product_bound_T Ω s * card_product_bound_T Ω x ^ a) K
def filtration_property : Prop := induction_on_setup dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W, GoodValuationFamily W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ type_g D μ.one_2 m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, type_g D μ.one_2 (m * (N + i)) (fun _ => 1) g) → algebraically_closed_in_subfield W t y m N ρ V K
def filtration_convergence_property_derivation_approximation_framework : Prop := induction_on_setup dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ _ => ∀ W, GoodValuationFamily W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → chain_of_boxes (D' <| .inl ·) V K ρ → algebraically_closed_in_subfield W t y m N ρ V K → unique_min_weight_coeff W t y m N E (K 0) →
  set_indicator_representation W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (lattice_structure (W Ω p)) (lattice_structure (W R p))) (n : ℕ → ℕ), F 0 = d_minus _ _ E ∧ ∀ a, n a ≤ ρ ∧ d_minus _ _ E ≤ F a ∧ F a ≤ d_minus _ _ V ∧
    surjective_pair_condition p (real_span_lie _ ∘ y) C (F a ^ (J - n a) * d_minus _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def product_module_property : Prop := induction_on_setup dual_algebraic_closure_Q fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ μ => ∀ W, GoodValuationFamily W → ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property dual_algebraic_closure_Q Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule dual_algebraic_closure_Q L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)], bounded_rational_submodule W ι p (submodule_filter_set W V p (d_minus (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule dual_algebraic_closure_Q L), range t ⊆ range b → algebraically_closed_in_subfield W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule dual_algebraic_closure_Q L, M'.FG ∧
      (∀ g ∈ M', derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      set_indicator_representation W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ d_minus (W Ω p) (W R p) V, ∀ F' ≤ d_minus (W Ω p) (W R p) V, surjective_pair_condition p (real_span_lie _ ∘ y) C (F ^ (J - i) * d_minus _ _ (K i)) F' →
        bounded_rational_submodule W ι p (submodule_filter_set W V p F) M → bounded_rational_submodule W ι p (submodule_filter_set W V p F') M'
def existence_of_filtration_property : Prop := induction_on_setup dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W : unit_congruence_pair dual_algebraic_closure_Q, GoodValuationFamily W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ quotients_generate_top Ω (E : Set R) ∧ (∀ g ∈ V, type_g D μ.one_2 m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property dual_algebraic_closure_Q Ω R I fun L _ _ _ _ ι => ∃ M : Submodule dual_algebraic_closure_Q L, M.FG ∧
    (∀ g ∈ M, derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in approximation_transfer_3, p % m = 1 → bounded_rational_submodule W ι p (F p) M
def main_implication_chain_derivation_approximation_framework_4 : Prop := dense_implies_nonempty_extension → height_function_diameter_properties_derivation_approximation_framework → exists_torsion_bound → def_differential_ideal_condition → def_derivation_filter_condition → submodule_membership_property → filtration_property → filtration_convergence_property_derivation_approximation_framework → product_module_property → existence_of_filtration_property
def final_implication_chain_derivation_approximation_framework_2 : Prop := dense_implies_nonempty_extension → height_function_diameter_properties_derivation_approximation_framework → steinberg_definition → def_differential_ideal_condition → elementary_transfer_algebraically_closed → existence_of_filtration_property → def_witness_condition_A ∧ def_witness_condition_B
end derivation_approximation_framework
