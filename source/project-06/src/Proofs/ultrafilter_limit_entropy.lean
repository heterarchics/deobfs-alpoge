module

public import Proofs.norm_entropy_fiber

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

instance : seq_elem.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in seq_elem, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

def ultrafilter_on_pairs : Ultrafilter (ℕ × ℕ) := Ultrafilter.of seq_elem

structure approximation_data_indexed_norm_entropy_fiber (F : Flat) (I : Finset Nat_index_type) (E : Finset ℝ) where
  Φ : ℕ × ℕ → valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)
  G_expand_sum : ∀ p, 0 < p.1 → (Φ p).G = Flat.eval_subst_valuation (test_vector E p.2 p.1)
  E_g_eq_algebraMap : ∀ p S, (Φ p).g S = F.g fun v : S => test_vector E p.2 p.1 v
  le : ∀ p {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
    (Φ p).val T ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T (test_vector E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure Nat_index_type ρ κ), s.is_basis_x (modular_action_structure I E) →
    ∃ K : ℝ, ∀ᶠ p in seq_elem, |entropy_like_expression_def (Φ p) s I p.2 p.1| ≤ K

open Classical in
def approximation_data_indexed_norm_entropy_fiber.q {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ} (Φ : approximation_data_indexed_norm_entropy_fiber F I E) : functional_on_states_type Nat_index_type := fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (ultrafilter_on_pairs : Filter (ℕ × ℕ)) fun p => entropy_like_expression_def (Φ.Φ p) s I p.2 p.1
  else 0

theorem approximation_data_indexed_norm_entropy_fiber.limit_tendsto {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ} (Φ : approximation_data_indexed_norm_entropy_fiber F I E) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) :
    Tendsto (fun p => entropy_like_expression_def (Φ.Φ p) s I p.2 p.1) ultrafilter_on_pairs (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  have hmem : ∀ᶠ p in (ultrafilter_on_pairs : Filter (ℕ × ℕ)), entropy_like_expression_def (Φ.Φ p) s I p.2 p.1 ∈ Set.Icc (-K) K :=
    (hK.mono fun _ h => abs_le.1 h).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (ultrafilter_on_pairs.map _) (le_principal_iff.2 hmem)
  have hfin : Finite ρ ∧ Finite κ := ⟨inferInstance, inferInstance⟩
  rw [approximation_data_indexed_norm_entropy_fiber.q, dite_eq_left hfin, Subsingleton.elim (@Fintype.ofFinite ρ hfin.1) ‹_›,
    Subsingleton.elim (@Fintype.ofFinite κ hfin.2) ‹_›]
  exact tendsto_nhds_limUnder ⟨a, ha⟩

section f_is_additive
variable (I : Finset Nat_index_type) (E : Finset ℝ) (f : functional_on_states_type Nat_index_type)

def monotone_under_isomorphism : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
  (q : Matrix κ κ' ℤ), s.is_basis_x (modular_action_structure I E) → s'.is_basis_x (modular_action_structure I E) → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

def monotone_under_combination : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : zeta_function_structure Nat_index_type ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_function_structure Nat_index_type ρ' κ'), s.is_basis_x (modular_action_structure I E) →
  s'.is_basis_x (modular_action_structure I E) → (s.transport_object u s').is_basis_x (modular_action_structure I E) → f (s.eval_finset_sum_valuation_height_bounds_5 s') ≤ f (s.transport_object u s')

def invariance_under_column_op (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  (s : zeta_function_structure Nat_index_type ρ κ) (i : κ), s.is_basis_x (modular_action_structure I E) → (s.column_update i ℓ 1).is_basis_x (modular_action_structure I E) → f (s.column_update i ℓ 1) = f s

def invariance_under_renaming : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') (g : Equiv.Perm (coordinate_function_space Nat_index_type)), s.is_basis_x (modular_action_structure I E) →
  s'.is_basis_x (modular_action_structure I E) → Renaming g I → f ((s.map_tuples (path_x.move g)).eval_finset_sum_valuation_height_bounds_5 s') = f (s.eval_finset_sum_valuation_height_bounds_5 s')

def invariance_under_adding_variable : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') (I₁ I₂ : Finset Nat_index_type) (x' : path_x Nat_index_type),
  s.is_basis_x (modular_action_structure I E) → s'.is_basis_x (modular_action_structure I E) → s.is_pull_family I₁ → modular_action_structure I E x' → x'.is_valid_path I₂ → Disjoint I₁ I₂ →
  I₁ ⊆ I → I₂ ⊆ I → f ((s.map_tuples fun x => x.add x').eval_finset_sum_valuation_height_bounds_5 s') = f (s.eval_finset_sum_valuation_height_bounds_5 s')

def shift_by_constant : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') (c : ℝ), s.is_basis_x (modular_action_structure I E) → s'.is_basis_x (modular_action_structure I E) →
  f ((s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c).eval_finset_sum_valuation_height_bounds_5 s') = f (s.eval_finset_sum_valuation_height_bounds_5 s') + Fintype.card ρ * c

def subadditivity_indexed_norm_entropy_fiber_2 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ'), s.is_basis_x (modular_action_structure I E) → s'.is_basis_x (modular_action_structure I E) →
  f (s.eval_finset_sum_valuation_height_bounds_5 s') ≤ f s + f s'

def doubling_self_join : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure Nat_index_type ρ κ),
  s.is_basis_x (modular_action_structure I E) → f (s.eval_finset_sum_valuation_height_bounds_5 s) = 2 * f s

def additivity_of_f_on_disjoint_structures : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ'), s.is_basis_x (modular_action_structure I E) → s'.is_basis_x (modular_action_structure I E) →
  f (s.eval_finset_sum_valuation_height_bounds_5 s') = f s + f s'

def f_of_weighted_construction_equals_sum : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → path_x Nat_index_type) (β : ρ → ℝ),
  (∀ j, modular_action_structure I E (x j)) → f (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 x β) = ∑ j, β j

def f_bounded_by_J (J : functional_on_states_type Nat_index_type) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure Nat_index_type ρ κ),
  s.is_basis_x (modular_action_structure I E) → f s ≤ J s

def approximation_property_with_delta (J : functional_on_states_type Nat_index_type) (P : Finset ℕ) (Δ : ℕ → functional_on_states_type Nat_index_type) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure Nat_index_type ρ κ), s.is_basis_x (modular_action_structure I E) →
    ∀ ε > 0, ∃ sh w, convexity_wrt_functional J s sh ∧ doubly_stochastic_support s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ entropy_like_sum s.v w + ε

structure all_properties_bundle (J : functional_on_states_type Nat_index_type) (ℓ : ℕ) : Prop where
  mono : monotone_under_isomorphism I E f
  triangular_map : monotone_under_combination I E f
  prime : invariance_under_column_op I E f ℓ
  move : invariance_under_renaming I E f
  context : invariance_under_adding_variable I E f
  raise : shift_by_constant I E f
  le : f_bounded_by_J I E f J
end f_is_additive

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
