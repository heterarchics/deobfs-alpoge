module

public import Proofs.indexed_norm_entropy_fiber

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

instance : seq_elem.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in seq_elem, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

def ultrafilter_on_pairs : Ultrafilter (ℕ × ℕ) := Ultrafilter.of seq_elem

structure approximation_structure_indexed_norm_entropy_fiber (F : Flat) (I : Finset Nat_index_type) (E : Finset ℝ) where
  Φ : ℕ × ℕ → height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)
  G_quadratic_expansion : ∀ p, 0 < p.1 → (Φ p).G = Flat.eval_subst_valuation (test_vector E p.2 p.1)
  E_g_eq_algebraMap : ∀ p S, (Φ p).g S = F.g fun v : S => test_vector E p.2 p.1 v
  le : ∀ p {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
    T ≠ 0 → (Φ p).val T ≤ F.val (approx_of_leq_R T (test_vector E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure Nat_index_type ρ κ),
    s.is_basis_x (modular_action_structure I E) → ∃ K : ℝ, ∀ᶠ p in seq_elem, |entropy_like_expression_def (Φ p) s I p.2 p.1| ≤ K

open Classical in
def approximation_structure_indexed_norm_entropy_fiber.q {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ} (Φ : approximation_structure_indexed_norm_entropy_fiber F I E) : functional_on_states_type Nat_index_type :=
  fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (ultrafilter_on_pairs : Filter (ℕ × ℕ)) fun p => entropy_like_expression_def (Φ.Φ p) s I p.2 p.1
  else 0

theorem approximation_structure_indexed_norm_entropy_fiber.approximation_tendsto {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ} (Φ : approximation_structure_indexed_norm_entropy_fiber F I E)
    {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) :
    Tendsto (fun p => entropy_like_expression_def (Φ.Φ p) s I p.2 p.1) ultrafilter_on_pairs (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds
    (ultrafilter_on_pairs.map fun p => entropy_like_expression_def (Φ.Φ p) s I p.2 p.1)
    (le_principal_iff.2 (Ultrafilter.of_le seq_elem (hK.mono fun _ hp => abs_le.1 hp)))
  have hq : Φ.q s = limUnder (ultrafilter_on_pairs : Filter (ℕ × ℕ)) fun p => entropy_like_expression_def (Φ.Φ p) s I p.2 p.1 := by
    rw [approximation_structure_indexed_norm_entropy_fiber.q, dite_eq_left ⟨inferInstance, inferInstance⟩]
    congr!
  exact hq ▸ tendsto_nhds_limUnder ⟨x, hx⟩

section f_prime_additive
variable (I : Finset Nat_index_type) (E : Finset ℝ) (f : functional_on_states_type Nat_index_type)

def matrix_reduction_property : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') (p : Matrix ρ' ρ ℤ)
  (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ), s.is_basis_x (modular_action_structure I E) → s'.is_basis_x (modular_action_structure I E) →
  p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

def composition_inequality : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : zeta_measure_structure Nat_index_type ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_measure_structure Nat_index_type ρ' κ'),
  s.is_basis_x (modular_action_structure I E) → s'.is_basis_x (modular_action_structure I E) → (s.extract_fin_option u s').is_basis_x (modular_action_structure I E) →
  f (s.height_sum_le_bounded_arithmetic_instances_3 s') ≤ f (s.extract_fin_option u s')

def level_preservation_property (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  [DecidableEq κ] (s : zeta_measure_structure Nat_index_type ρ κ) (i : κ), s.is_basis_x (modular_action_structure I E) →
  (s.column_update i ℓ 1).is_basis_x (modular_action_structure I E) → f (s.column_update i ℓ 1) = f s

def renaming_invariance_of_f : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') (g : Equiv.Perm (coordinate_function_space Nat_index_type)),
  s.is_basis_x (modular_action_structure I E) → s'.is_basis_x (modular_action_structure I E) → Renaming g I →
  f ((s.map_tuples (path_x.move g)).height_sum_le_bounded_arithmetic_instances_3 s') = f (s.height_sum_le_bounded_arithmetic_instances_3 s')

def shift_invariance_of_f : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') (I₁ I₂ : Finset Nat_index_type)
  (x' : path_x Nat_index_type), s.is_basis_x (modular_action_structure I E) → s'.is_basis_x (modular_action_structure I E) → s.is_pull_family I₁ → modular_action_structure I E x' →
  x'.is_valid_path I₂ → Disjoint I₁ I₂ → I₁ ⊆ I → I₂ ⊆ I →
  f ((s.map_tuples fun x => x.add x').height_sum_le_bounded_arithmetic_instances_3 s') = f (s.height_sum_le_bounded_arithmetic_instances_3 s')

def constant_shift_additivity_of_f : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') (c : ℝ),
  s.is_basis_x (modular_action_structure I E) → s'.is_basis_x (modular_action_structure I E) →
  f ((s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c).height_sum_le_bounded_arithmetic_instances_3 s') = f (s.height_sum_le_bounded_arithmetic_instances_3 s') + Fintype.card ρ * c

def f_subadditivity : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ'), s.is_basis_x (modular_action_structure I E) →
  s'.is_basis_x (modular_action_structure I E) → f (s.height_sum_le_bounded_arithmetic_instances_3 s') ≤ f s + f s'

def doubling_self_join : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure Nat_index_type ρ κ),
  s.is_basis_x (modular_action_structure I E) → f (s.height_sum_le_bounded_arithmetic_instances_3 s) = 2 * f s

def f_additivity : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
  [DecidableEq ρ'] [Fintype κ'] (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ'), s.is_basis_x (modular_action_structure I E) →
  s'.is_basis_x (modular_action_structure I E) → f (s.height_sum_le_bounded_arithmetic_instances_3 s') = f s + f s'

def f_of_weighted_construction_equals_sum : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → path_x Nat_index_type) (β : ρ → ℝ),
  (∀ j, modular_action_structure I E (x j)) → f (zeta_measure_structure.sup_of_scaled_elements x β) = ∑ j, β j

def f_bounded_by_cone (J : functional_on_states_type Nat_index_type) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  (s : zeta_measure_structure Nat_index_type ρ κ), s.is_basis_x (modular_action_structure I E) → f s ≤ J s

def approximation_property_with_delta (J : functional_on_states_type Nat_index_type) (P : Finset ℕ) (Δ : ℕ → functional_on_states_type Nat_index_type) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure Nat_index_type ρ κ), s.is_basis_x (modular_action_structure I E) →
    ∀ ε > 0, ∃ sh w, convexity_wrt_functional J s sh ∧ doubly_stochastic_support s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ entropy_like_sum s.v w + ε

structure all_properties_bundle (J : functional_on_states_type Nat_index_type) (ℓ : ℕ) : Prop where
  mono : matrix_reduction_property I E f
  three_way_shifted_sum : composition_inequality I E f
  prime : level_preservation_property I E f ℓ
  move : renaming_invariance_of_f I E f
  context : shift_invariance_of_f I E f
  raise : constant_shift_additivity_of_f I E f
  le : f_bounded_by_cone I E f J
end f_prime_additive

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
