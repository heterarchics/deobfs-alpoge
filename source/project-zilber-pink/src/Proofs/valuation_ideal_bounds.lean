module
public import Proofs.scalar_matrix_subobject_map

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem valuation_le_pow_bound (a : O) : scalar_matrix_subobject_map T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) := by
  have h := flow_shift_convergence.shift_power_map_bound (T := T) (0 : ℝ) (at_4 ω (a • (1 : Matrix κ κ O)))
  rw [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ring_like_structure_on_relation.pow_in_class] at h
  exact h

theorem valuation_congruence_bound {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {a b : O} (N : ℕ)
    (h : a - b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_matrix_subobject_map T ω a (T.o.pow (κ × D)) ≤ scalar_matrix_subobject_map T ω b (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D)) := by
  have h2 := padic_matrix_height_bounds.sub_module_map_congruence_bound_padic_matrix_height_bounds_3 (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := at_4 ω (a • (1 : Matrix κ κ O))) (t' := at_4 ω (b • (1 : Matrix κ κ O)))
    (fun k i => matrix_entry_divisibility_field_valuation_galois ω h k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_prime_pow_field_valuation_galois] at h2
  exact h2

theorem valuation_ideal_membership_bound_field_valuation_galois {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {a : O} (N : ℕ)
    (h : a ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_matrix_subobject_map T ω a (T.o.pow (κ × D)) ≤ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D)) := by
  refine (valuation_congruence_bound T ω hT (b := 0) N (by rwa [sub_zero])).trans (sup_le ?_ le_rfl)
  rw [scalar_action_zero_gives_bot]
  exact bot_le

theorem valuation_comparison_via_units [IsDedekindDomain O] {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P)
    (delta_bound_hypothesis : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {𝔓 h_prime_ideal_2 : Ideal O} [𝔓.IsPrime] [h_prime_ideal_2.IsPrime] (hP' : ((P : ℕ) : O) ∈ h_prime_ideal_2) (kernel_nonzero : h_prime_ideal_2 ≠ 𝔓) {ε ε' : ℕ → O}
    (hε : telescoping_sequence P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N)
    (hε' : telescoping_sequence P ε') (h_eps_identity : ∀ N : ℕ, ε' N - 1 ∈ h_prime_ideal_2 ^ N)
    (hε'0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ h_prime_ideal_2 → ε' N ∈ 𝔔 ^ N)
    {v u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (boolean_component_weight : coherent_subobject_family T ω ε' v)
    (hu' : coherent_subobject_family T ω (fun N => 1 - ε N) u') :
    v κ ≤ u' κ := by
  have H_product_rule : ∀ N : ℕ, ε' N * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N =>
    delta_bound_hypothesis N _ fun 𝔔 ideal_is_prime h_prime_powers => by
      by_cases h : 𝔔 = 𝔓
      · have p_in_primes : ((P : ℕ) : O) ∈ 𝔓 := h ▸ h_prime_powers
        rw [h]
        exact Ideal.mul_mem_right _ _ (hε'0 N 𝔓 inferInstance p_in_primes kernel_nonzero.symm)
      · exact Ideal.mul_mem_left _ _ (hε0 N 𝔔 ideal_is_prime h_prime_powers h)
  refine ring_like_structure_on_relation.le_of_shift_le (boolean_component_weight κ).1 (hu' κ).1 fun N => ?_
  show v κ ≤ u' κ ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D))
  rw [(hu' κ).2 N]
  show v κ ≤ scalar_matrix_subobject_map T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D))
  have hv1 : v κ ≤ scalar_matrix_subobject_map T ω (ε' N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D)) := by
    rw [← (boolean_component_weight κ).2 N]
    exact le_sup_left
  refine hv1.trans (sup_le ?_ le_sup_right)
  calc scalar_matrix_subobject_map T ω (ε' N) (T.o.pow (κ × D))
      ≤ scalar_matrix_subobject_map T ω (ε' N) (scalar_matrix_subobject_map T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ scalar_matrix_subobject_map T ω (ε N) (T.o.pow (κ × D))) :=
        basis_map_monotone T ω _ (comaximal_decomposition T ω (1 - ε N) (ε N) (sub_add_cancel _ _) _)
    _ = scalar_matrix_subobject_map T ω ((1 - ε N) * ε' N) (T.o.pow (κ × D)) ⊔ scalar_matrix_subobject_map T ω (ε' N * ε N) (T.o.pow (κ × D)) := by
        rw [basis_map_sup_distributes, scalar_action_composition_field_valuation_galois, scalar_action_composition_field_valuation_galois, mul_comm (ε' N) (1 - ε N)]
    _ ≤ scalar_matrix_subobject_map T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D)) := by
        refine sup_le_sup ?_ (valuation_ideal_membership_bound_field_valuation_galois T ω hT N (H_product_rule N))
        rw [← scalar_action_composition_field_valuation_galois]
        exact basis_map_monotone T ω _ (valuation_le_pow_bound T ω _)

theorem property_closed_under_inf_field_valuation_galois {S S' : T.Sub (κ × D)} (hS : stable_under_scalars T ω S) (hS' : stable_under_scalars T ω S') :
    stable_under_scalars T ω (S ⊓ S') := fun a =>
  (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_le _ _ _).trans (inf_le_inf (hS a) (hS' a))

theorem sum_rel_bound [IsDedekindDomain O] {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P)
    (delta_bound_hypothesis : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    (s : Finset (Ideal O)) (hs : ∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ ((P : ℕ) : O) ∈ 𝔓) (ε : Ideal O → ℕ → O)
    (hε : ∀ 𝔓 ∈ s, telescoping_sequence P (ε 𝔓)) (epsilon_minus_one_mem : ∀ 𝔓 ∈ s, ∀ N : ℕ, ε 𝔓 N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ 𝔓 ∈ s, ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε 𝔓 N ∈ 𝔔 ^ N)
    (u : Ideal O → ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (hu : ∀ 𝔓 ∈ s, coherent_subobject_family T ω (ε 𝔓) (u 𝔓))
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_s_exists : stable_under_scalars T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (scalar_stability : stable_under_scalars T ω S') (power_bound_4 : S' ≤ T.o.pow (κ × D)) :
    ∑ 𝔓 ∈ s, T.rel (S ⊓ u 𝔓 κ) (S' ⊓ u 𝔓 κ) ≤ T.rel S S' := by
  classical
  revert S S' hS h_s_exists hSo hS' scalar_stability power_bound_4 hs hε epsilon_minus_one_mem hε0 hu
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert 𝔓 s h_witness_3_3 ih =>
    intro hs hε epsilon_minus_one_mem hε0 hu S S' hS h_s_exists hSo hS' scalar_stability power_bound_4
    have h_mem_insert : 𝔓 ∈ insert 𝔓 s := Finset.mem_insert_self _ _
    have ms : ∀ 𝔔 ∈ s, 𝔔 ∈ insert 𝔓 s := fun 𝔔 h => Finset.mem_insert_of_mem h
    haveI : 𝔓.IsPrime := (hs 𝔓 h_mem_insert).1
    obtain ⟨u', hu'⟩ := exists_sub_with_property T ω hT (complement_idempotent (hε 𝔓 h_mem_insert))
    have h_smul_in_submodule := sub_satisfies_two_properties T ω hT (complement_idempotent (hε 𝔓 h_mem_insert)) hu' (κ := κ)
    have hle : ∀ 𝔔 ∈ s, u 𝔔 κ ≤ u' κ := by
      intro 𝔔 ideal_is_prime
      haveI : 𝔔.IsPrime := (hs 𝔔 (ms 𝔔 ideal_is_prime)).1
      have kernel_nonzero : 𝔔 ≠ 𝔓 := fun e => h_witness_3_3 (e ▸ ideal_is_prime)
      exact valuation_comparison_via_units T ω hT delta_bound_hypothesis (hs 𝔔 (ms 𝔔 ideal_is_prime)).2 kernel_nonzero (hε 𝔓 h_mem_insert) (epsilon_minus_one_mem 𝔓 h_mem_insert) (hε0 𝔓 h_mem_insert)
        (hε 𝔔 (ms 𝔔 ideal_is_prime)) (epsilon_minus_one_mem 𝔔 (ms 𝔔 ideal_is_prime)) (hε0 𝔔 (ms 𝔔 ideal_is_prime)) (hu 𝔔 (ms 𝔔 ideal_is_prime)) hu'
    have hrw : ∀ 𝔔 ∈ s, T.rel (S ⊓ u 𝔔 κ) (S' ⊓ u 𝔔 κ)
        = T.rel ((S ⊓ u' κ) ⊓ u 𝔔 κ) ((S' ⊓ u' κ) ⊓ u 𝔔 κ) := by
      intro 𝔔 ideal_is_prime
      rw [inf_assoc S, inf_assoc S', inf_eq_right.mpr (hle 𝔔 ideal_is_prime)]
    have ih_result_5 := ih (fun 𝔔 h => hs 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε 𝔔 (ms 𝔔 h))
      (fun 𝔔 h => epsilon_minus_one_mem 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε0 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hu 𝔔 (ms 𝔔 h))
      (S ⊓ u' κ) (S' ⊓ u' κ) ((T.C _).inf_mem hS (hu' κ).1) (property_closed_under_inf_field_valuation_galois T ω h_s_exists h_smul_in_submodule.2)
      (inf_le_left.trans hSo) ((T.C _).inf_mem hS' (hu' κ).1) (property_closed_under_inf_field_valuation_galois T ω scalar_stability h_smul_in_submodule.2)
      (inf_le_left.trans power_bound_4)
    rw [Finset.sum_insert h_witness_3_3, Finset.sum_congr rfl hrw,
      rel_additive_decomposition_field_valuation_galois T ω hT (hε 𝔓 h_mem_insert) (hu 𝔓 h_mem_insert) hu' S S' hS h_s_exists hSo hS' scalar_stability power_bound_4]
    exact add_le_add le_rfl ih_result_5

end additive_combinatorics_sieve.Field
