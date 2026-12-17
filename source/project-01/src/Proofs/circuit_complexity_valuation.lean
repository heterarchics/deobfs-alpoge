module

public import Proofs.proposition_field_indicator

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  character_type : Type
  [fin : Fintype character_type]
  var : character_type → ℕ
  φ : character_type → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.nil_list : Val := ⟨0, Empty, nofun, nofun⟩
def Val.density_condition_good_points_density (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.character_type, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.compatibility_condition_extension_data_boundedness (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.character_type) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.character_type, V'.compatibility_condition_extension_data_boundedness (V.var t) (V.φ t)

section
variable [V : Val]
abbrev mass_structure := Fin 3 ⊕ Fin V.a
abbrev circuit_element := ((Fin 3 → F) → SignType) ⊕ V.character_type × (F → F) × (Fin V.a → F → F)
def circuit_element.ev (f : circuit_element) (v : mass_structure → F) : weight_data :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def is_pi_partial_homeomorph {ι : Type} (s : ℕ) (Φ : (ι → F) → weight_data) : Prop :=
  ∃ (A homogeneous_dynamical_system : Type) (_ : Fintype A) (_ : Fintype homogeneous_dynamical_system) (arg : homogeneous_dynamical_system → mass_structure → ι ⊕ A) (rel : homogeneous_dynamical_system → circuit_element),
    card A ≤ s ∧ card homogeneous_dynamical_system ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def expressible_by_small_shifted_circuit {T : ℕ} {ι : Type} (s : ℕ) (Θ : (bool_vec T → ι → F) → weight_data) : Prop :=
  ∃ (A homogeneous_dynamical_system : Type) (_ : Fintype A) (_ : Fintype homogeneous_dynamical_system) (arg : homogeneous_dynamical_system → mass_structure → bool_vec T × (ι ⊕ A)) (rel : homogeneous_dynamical_system → circuit_element),
    card A ≤ s ∧ card homogeneous_dynamical_system ≤ s ∧ ∀ x, Θ x = ∑ u : bool_vec T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def uniformly_expressible_family {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (bool_vec T → ι → F) → weight_data) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (bool_vec T → D ⊕ ι → F) → weight_data) (d : I → bool_vec T → D → F), card D ≤ α ∧ expressible_by_small_shifted_circuit s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev expressible_by_small_shifted_circuit_single {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (bool_vec T → ι → F) → weight_data) : Prop := uniformly_expressible_family s α fun _ : Unit => Φ

abbrev galois_setting (l : ℕ) := bool_vec l → F
def bidegree_submodule {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → galois_setting l) → weight_data) : Prop :=
  is_pi_partial_homeomorph s fun x : ι × bool_vec l → F => f fun i p => x (i, p)
end

abbrev expressible_by_small_circuit_val {ι : Type} (s : ℕ) (Φ : (ι → F) → weight_data) : Prop := @is_pi_partial_homeomorph Val.nil_list ι s Φ
def expressible_with_equality_constraint {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  expressible_by_small_circuit_val s fun x : ι ⊕ κ → F => is_unit_of_is_unit_submodule ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
