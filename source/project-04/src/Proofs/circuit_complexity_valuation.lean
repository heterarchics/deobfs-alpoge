module

public import Proofs.proposition_field_indicator

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  full_partition_conditions : Type
  [fin : Fintype full_partition_conditions]
  var : full_partition_conditions → ℕ
  φ : full_partition_conditions → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.valuation_trivial : Val := ⟨0, Empty, nofun, nofun⟩
def Val.valid_encoding_structure_conditional_midpoint_protocol (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.full_partition_conditions, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.compatibility_condition_extension_data_boundedness (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.full_partition_conditions) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.full_partition_conditions, V'.compatibility_condition_extension_data_boundedness (V.var t) (V.φ t)

section
variable [V : Val]
abbrev mass_structure := Fin 3 ⊕ Fin V.a
abbrev circuit_element := ((Fin 3 → F) → SignType) ⊕ V.full_partition_conditions × (F → F) × (Fin V.a → F → F)
def circuit_element.ev (f : circuit_element) (v : mass_structure → F) : main_structure_valuation_derivation_bounds_2 :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def expressible_by_small_circuit {ι : Type} (s : ℕ) (Φ : (ι → F) → main_structure_valuation_derivation_bounds_2) : Prop :=
  ∃ (A homogeneous_dynamical_system : Type) (_ : Fintype A) (_ : Fintype homogeneous_dynamical_system) (arg : homogeneous_dynamical_system → mass_structure → ι ⊕ A) (rel : homogeneous_dynamical_system → circuit_element),
    card A ≤ s ∧ card homogeneous_dynamical_system ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def expressible_by_small_shifted_circuit {T : ℕ} {ι : Type} (s : ℕ) (Θ : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2) : Prop :=
  ∃ (A homogeneous_dynamical_system : Type) (_ : Fintype A) (_ : Fintype homogeneous_dynamical_system) (arg : homogeneous_dynamical_system → mass_structure → bool_vec T × (ι ⊕ A)) (rel : homogeneous_dynamical_system → circuit_element),
    card A ≤ s ∧ card homogeneous_dynamical_system ≤ s ∧ ∀ x, Θ x = ∑ u : bool_vec T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def uniformly_expressible_family {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (bool_vec T → D ⊕ ι → F) → main_structure_valuation_derivation_bounds_2) (d : I → bool_vec T → D → F), card D ≤ α ∧ expressible_by_small_shifted_circuit s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev expressible_by_small_shifted_circuit_single {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2) : Prop := uniformly_expressible_family s α fun _ : Unit => Φ

abbrev boolean_formula (l : ℕ) := bool_vec l → F
def matrix_transform_vanishing {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → boolean_formula l) → main_structure_valuation_derivation_bounds_2) : Prop :=
  expressible_by_small_circuit s fun x : ι × bool_vec l → F => f fun i p => x (i, p)
end

abbrev expressible_by_small_circuit_val {ι : Type} (s : ℕ) (Φ : (ι → F) → main_structure_valuation_derivation_bounds_2) : Prop := @expressible_by_small_circuit Val.valuation_trivial ι s Φ
def transcendence_cone_data {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  expressible_by_small_circuit_val s fun x : ι ⊕ κ → F => ite_one_zero ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end entropy_decomposition_determinant.circuit_complexity_encoding
