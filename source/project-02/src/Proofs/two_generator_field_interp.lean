import Proofs.countable_compactness_encoding
import Proofs.valuation_reduced_basis

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open MvPolynomial reduced_basis_valuation

structure two_generator_field_structure : Type 1 where
  K : Type
  [field : Field K]
  [alg : Algebra ℂ K]
  [def_X : alg_closed_char_zero_with_transcendental_ext ℂ K]
  z : Fin 2 → K
  top : IntermediateField.adjoin ℂ (Set.range z) = ⊤

attribute [instance] two_generator_field_structure.field two_generator_field_structure.alg two_generator_field_structure.def_X

def element_degree_as_nat (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (f : K) : ℕ := (property_closed_under_division k f).derivation_negativity_degree.toNat

def q_cross_term (D : ℕ) (y : ℕ × ℕ → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), C (y m) * X 0 ^ m.1 * X 1 ^ m.2

namespace two_generator_field_structure
variable (C : two_generator_field_structure)

def filtered_ring_structure_witt_verschiebung_filtration (n : ℕ) : Prop := ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ n ∧ aeval C.z G = 0

def is_pull_family (a : Fin 2 → ℂ) : Prop := ∀ p : MvPolynomial (Fin 2) ℂ, aeval C.z p = 0 → eval a p = 0

def submodule_of_sub (D : ℕ) (y : Bool × ℕ × ℕ → ℂ) : C.K := aeval C.z (q_cross_term D fun m => y (true, m)) / aeval C.z (q_cross_term D fun m => y (false, m))

end two_generator_field_structure

variable (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure)

def transcendental_extension_transcendental_valuation_approximation_2 : Prop := (∃ n : Γ.P → ℕ, admissible_growth n ∧ ∀ π x, (C π x).filtered_ring_structure_witt_verschiebung_filtration (n π)) ∧
  norm_decomposition (Γ.color_count fun _ => Fin 2) fun π x => (C π x.1).is_pull_family x.2

def bounded_and_interpolates (φ : ∀ π x, (C π x).K) : Prop := (∃ e : Γ.P → ℕ, admissible_growth e ∧ ∀ π x, element_degree_as_nat ℂ (φ π x) ≤ e π) ∧
  norm_decomposition (Γ.map_nat_indexed.color_count fun _ => Bool × ℕ × ℕ) fun p x => φ p.1 x.1 = (C p.1 x.1).submodule_of_sub p.2 x.2

def vanishes_at_ratio (Q : ∀ π x, valuation_subring_data_reduced_basis_valuation ℂ (C π x).K) : Prop :=
  norm_decomposition (Γ.map_nat_indexed.color_count fun _ => Bool × ℕ × ℕ) fun p x => (Q p.1 x.1).upper_tail_sup 1 ((C p.1 x.1).submodule_of_sub p.2 x.2)

def bounded_and_interpolates_with_type (W : Γ.P → Type) (φ : ∀ π x, W π → (C π x).K) : Prop :=
  bounded_and_interpolates (Γ.top_index W) (fun p x => C p.1 x) fun p x => φ p.1 x p.2

def vanishes_with_type (W : Γ.P → Type) (Q : ∀ π x, W π → valuation_subring_data_reduced_basis_valuation ℂ (C π x).K) : Prop :=
  vanishes_at_ratio (Γ.top_index W) (fun p x => C p.1 x) fun p x => Q p.1 x p.2

variable {Γ} {Γ' : reduction_problem_data}

abbrev Hom.pull_2 (ρ : Hom Γ' Γ) (C : ∀ π, Γ.X π → two_generator_field_structure) : ∀ π, Γ'.X π → two_generator_field_structure := fun π x => C (ρ.par π) (ρ.pt x)

variable {C}

theorem transcendental_extension_transcendental_valuation_approximation_2.pull (h : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (ρ : Hom Γ' Γ) : transcendental_extension_transcendental_valuation_approximation_2 Γ' (ρ.pull_2 C) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.chain_from_atTop_convergence, fun _ _ => d _ _⟩, h.pull (ρ.color_count _)⟩

theorem bounded_and_interpolates.pull {φ} (h : bounded_and_interpolates Γ C φ) (ρ : Hom Γ' Γ) : bounded_and_interpolates Γ' (ρ.pull_2 C) fun π x => φ (ρ.par π) (ρ.pt x) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.chain_from_atTop_convergence, fun _ _ => d _ _⟩, h.pull (ρ.map_nat_indexed.color_count _)⟩

theorem vanishes_at_ratio.pull {Q} (h : vanishes_at_ratio Γ C Q) (ρ : Hom Γ' Γ) : vanishes_at_ratio Γ' (ρ.pull_2 C) fun π x => Q (ρ.par π) (ρ.pt x) :=
  norm_decomposition.pull h (ρ.map_nat_indexed.color_count _)

theorem bounded_and_interpolates.congr {φ ψ} (h : bounded_and_interpolates Γ C φ) (e : ∀ π x, ψ π x = φ π x) : bounded_and_interpolates Γ C ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem bounded_and_interpolates_with_type.pull {W φ} (h : bounded_and_interpolates_with_type Γ C W φ) (ρ : Hom Γ' Γ) :
    bounded_and_interpolates_with_type Γ' (ρ.pull_2 C) (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := bounded_and_interpolates.pull h (ρ.top_index W)

theorem vanishes_with_type.pull {W Q} (h : vanishes_with_type Γ C W Q) (ρ : Hom Γ' Γ) :
    vanishes_with_type Γ' (ρ.pull_2 C) (fun π => W (ρ.par π)) fun π x => Q (ρ.par π) (ρ.pt x) := vanishes_at_ratio.pull h (ρ.top_index W)

theorem bounded_and_interpolates_with_type.forget_2 {W φ} (h : bounded_and_interpolates_with_type Γ C W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    bounded_and_interpolates Γ' (ρ.pull_2 C) fun π x => φ (ρ.par π) (ρ.pt x) (j π) := bounded_and_interpolates.pull h (ρ.toconfiguration_type_transcendence_size_parameter_2 j)

theorem vanishes_with_type.forget_2 {W Q} (h : vanishes_with_type Γ C W Q) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    vanishes_at_ratio Γ' (ρ.pull_2 C) fun π x => Q (ρ.par π) (ρ.pt x) (j π) := vanishes_at_ratio.pull h (ρ.toconfiguration_type_transcendence_size_parameter_2 j)

theorem bounded_and_interpolates_with_type.intro {W : Γ.P → Type} {φ : ∀ π x, W π → (C π x).K} (h : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), bounded_and_interpolates Γ' (ρ.pull_2 C) fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : bounded_and_interpolates_with_type Γ C W φ :=
  h _ (.proj_sigma Γ W) fun p => p.2

theorem vanishes_with_type.intro {W : Γ.P → Type} {Q : ∀ π x, W π → valuation_subring_data_reduced_basis_valuation ℂ (C π x).K} (h : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), vanishes_at_ratio Γ' (ρ.pull_2 C) fun π x => Q (ρ.par π) (ρ.pt x) (j π)) : vanishes_with_type Γ C W Q :=
  h _ (.proj_sigma Γ W) fun p => p.2

end bounded_height_framework.algebraic_independence_bounding
