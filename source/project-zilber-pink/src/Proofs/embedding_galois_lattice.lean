module
public import Proofs.subobject_valuation_galois
public import Proofs.submodule_pow_filtration

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure field_extension_structure (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : ring_like_structure_on_relation
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  field_reduction_3 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ stable_under_scalars T ω S
  rel_scaling : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  j_kappa_eq_u : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  J_int_cast_eq_J_complex : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.nat_poly_bound_growth_bound_predicates (-φ) (u κ))) atTop (𝓝 0)
  p_power_in_j_filtration : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.nat_poly_bound_growth_bound_predicates r S) = T.nat_poly_bound_growth_bound_predicates r (J κ S)
  map_j_ideal : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = subobject_map_matrix T ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t) (J κ S)
  matrix_sub_bound_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.preimage_2 t) = subobject_comap_matrix T ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t) (J κ' S)

namespace field_extension_structure
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ}
  (prop_at_zero_p_adic_approximation_main_3 : field_extension_structure T ω u f)

open Classical in
def action_preserves_membership {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ :=
  if h : ∃ A, prop_at_zero_p_adic_approximation_main_3.J κ A = S then h.choose else ⊥

theorem inverse_gauge_exists {κ : Type} [Fintype κ] {S : T.Sub (κ × D)} (h : ∃ A, prop_at_zero_p_adic_approximation_main_3.J κ A = S) : prop_at_zero_p_adic_approximation_main_3.J κ (prop_at_zero_p_adic_approximation_main_3.action_preserves_membership S) = S := by
  simp only [action_preserves_membership, h, ↓reduceDIte]
  exact h.choose_spec

theorem embedding_image_satisfies_condition {κ : Type} [Fintype κ] [DecidableEq κ] (A : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ) : stable_under_scalars T ω (prop_at_zero_p_adic_approximation_main_3.J κ A) :=
  (prop_at_zero_p_adic_approximation_main_3.field_reduction_3 _).1 ⟨A, rfl⟩

theorem predicate_closed_under_sup {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : stable_under_scalars T ω S)
    (h' : stable_under_scalars T ω S') : stable_under_scalars T ω (S ⊔ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [scalar_matrix_subobject_map, subobject_map_matrix] at h1 h2 ⊢
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
  exact sup_le_sup h1 h2

theorem predicate_closed_under_inf {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : stable_under_scalars T ω S)
    (h' : stable_under_scalars T ω S') : stable_under_scalars T ω (S ⊓ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [scalar_matrix_subobject_map, subobject_map_matrix] at h1 h2 ⊢
  exact le_inf ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_left).trans h1) ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans h2)

theorem embedding_preserves_sup {κ : Type} [Fintype κ] (A B : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ) : prop_at_zero_p_adic_approximation_main_3.J κ (A ⊔ B) = prop_at_zero_p_adic_approximation_main_3.J κ A ⊔ prop_at_zero_p_adic_approximation_main_3.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (prop_at_zero_p_adic_approximation_main_3.field_reduction_3 (prop_at_zero_p_adic_approximation_main_3.J κ A ⊔ prop_at_zero_p_adic_approximation_main_3.J κ B)).2 (predicate_closed_under_sup (prop_at_zero_p_adic_approximation_main_3.embedding_image_satisfies_condition A) (prop_at_zero_p_adic_approximation_main_3.embedding_image_satisfies_condition B))
  have hA : A ≤ W := (prop_at_zero_p_adic_approximation_main_3.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_left)
  have hB : B ≤ W := (prop_at_zero_p_adic_approximation_main_3.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_right)
  refine le_antisymm ?_ (sup_le ((prop_at_zero_p_adic_approximation_main_3.J κ).monotone le_sup_left) ((prop_at_zero_p_adic_approximation_main_3.J κ).monotone le_sup_right))
  rw [← hW]
  exact (prop_at_zero_p_adic_approximation_main_3.J κ).monotone (sup_le hA hB)

theorem embedding_preserves_inf {κ : Type} [Fintype κ] (A B : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ) : prop_at_zero_p_adic_approximation_main_3.J κ (A ⊓ B) = prop_at_zero_p_adic_approximation_main_3.J κ A ⊓ prop_at_zero_p_adic_approximation_main_3.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (prop_at_zero_p_adic_approximation_main_3.field_reduction_3 (prop_at_zero_p_adic_approximation_main_3.J κ A ⊓ prop_at_zero_p_adic_approximation_main_3.J κ B)).2 (predicate_closed_under_inf (prop_at_zero_p_adic_approximation_main_3.embedding_image_satisfies_condition A) (prop_at_zero_p_adic_approximation_main_3.embedding_image_satisfies_condition B))
  have hA : W ≤ A := (prop_at_zero_p_adic_approximation_main_3.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_left)
  have hB : W ≤ B := (prop_at_zero_p_adic_approximation_main_3.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_right)
  refine le_antisymm (le_inf ((prop_at_zero_p_adic_approximation_main_3.J κ).monotone inf_le_left) ((prop_at_zero_p_adic_approximation_main_3.J κ).monotone inf_le_right)) ?_
  rw [← hW]
  exact (prop_at_zero_p_adic_approximation_main_3.J κ).monotone (le_inf hA hB)

variable {P : Nat.Primes} {ε : ℕ → O} {Γ : Type} [Group Γ]

theorem galois_action_on_compact_subspace (hT : T.scalar_map_padic_val_property P) (hε : telescoping_sequence P ε) (hu : coherent_subobject_family T ω ε u) (a : T.group_action_on_matroid Γ) (g : Γ)
    {κ : Type} [Fintype κ] {S : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ} (hS : S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ) :
    prop_at_zero_p_adic_approximation_main_3.J κ (prop_at_zero_p_adic_approximation_main_3.action_preserves_membership (a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S))) = a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S) ∧ prop_at_zero_p_adic_approximation_main_3.action_preserves_membership (a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S)) ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ := by
  classical
  obtain ⟨hC, hlim⟩ := (prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex S).1 hS
  have hst : stable_under_scalars T ω (a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S)) := fun c => by
    have h1 := prop_at_zero_p_adic_approximation_main_3.embedding_image_satisfies_condition S c
    simp only [scalar_matrix_subobject_map, subobject_map_matrix] at h1 ⊢
    have hm : (prop_at_zero_p_adic_approximation_main_3.J κ S).map (at_4 ω (c • (1 : Matrix κ κ O))) ∈ T.C (κ × D) := T.map_preserves _ _ hC
    rw [← a.map g _ _ hC]
    exact (a.iff_not_succ g hm hC).2 h1
  have left_kernel_of_one_minus_eps : prop_at_zero_p_adic_approximation_main_3.J κ (prop_at_zero_p_adic_approximation_main_3.action_preserves_membership (a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S))) = a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S) := prop_at_zero_p_adic_approximation_main_3.inverse_gauge_exists ((prop_at_zero_p_adic_approximation_main_3.field_reduction_3 _).2 hst)
  refine ⟨left_kernel_of_one_minus_eps, (prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex _).2 ⟨?_, ?_⟩⟩
  · rw [left_kernel_of_one_minus_eps]
    exact a.mem g _ hC
  · rw [left_kernel_of_one_minus_eps]
    have h_seq_limit : u κ ∈ T.C (κ × D) := (hu κ).1
    have h_sum_elim_eq : (fun φ : ℝ => T.rel (a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S)) (T.nat_poly_bound_growth_bound_predicates (-φ) (u κ))) =
        fun φ : ℝ => T.rel (prop_at_zero_p_adic_approximation_main_3.J κ S) (T.nat_poly_bound_growth_bound_predicates (-φ) (u κ)) := by
      funext φ
      have h1 : a.app g (T.nat_poly_bound_growth_bound_predicates (-φ) (u κ)) = T.nat_poly_bound_growth_bound_predicates (-φ) (u κ) := by
        rw [a.nat_poly_bound_growth_bound_predicates g (-φ) _ h_seq_limit, group_action_fixes_sub_field_valuation_galois_3 T ω hT hε hu a g]
      calc T.rel (a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S)) (T.nat_poly_bound_growth_bound_predicates (-φ) (u κ))
          = T.rel (a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S)) (a.app g (T.nat_poly_bound_growth_bound_predicates (-φ) (u κ))) := by rw [h1]
        _ = T.rel (prop_at_zero_p_adic_approximation_main_3.J κ S) (T.nat_poly_bound_growth_bound_predicates (-φ) (u κ)) := a.rel g _ hC _ (T.power_in_span (-φ) _ h_seq_limit)
    rw [h_sum_elim_eq]
    exact hlim

open Classical in
def galois_action_on_subspace (a : T.group_action_on_matroid Γ) (g : Γ) {κ : Type} [Fintype κ] (S : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ) : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ :=
  if S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ then prop_at_zero_p_adic_approximation_main_3.action_preserves_membership (a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S)) else S

theorem galois_action_compact_case (a : T.group_action_on_matroid Γ) (g : Γ) {κ : Type} [Fintype κ] {S : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ} (hS : S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ) :
    prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S = prop_at_zero_p_adic_approximation_main_3.action_preserves_membership (a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S)) := by
  unfold galois_action_on_subspace
  split_ifs
  rfl

theorem galois_action_noncompact_case (a : T.group_action_on_matroid Γ) (g : Γ) {κ : Type} [Fintype κ] {S : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ}
    (hS : S ∉ prop_at_zero_p_adic_approximation_main_3.T'.C κ) : prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S = S := by
  unfold galois_action_on_subspace
  split_ifs
  rfl

variable (hT : T.scalar_map_padic_val_property P) (hε : telescoping_sequence P ε) (hu : coherent_subobject_family T ω ε u) (a : T.group_action_on_matroid Γ)
include hT hε hu

theorem equiv_j_commutes_with_action (g : Γ) {κ : Type} [Fintype κ] {S : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ} (hS : S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ) :
    prop_at_zero_p_adic_approximation_main_3.J κ (prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S) = a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S) := by
  rw [prop_at_zero_p_adic_approximation_main_3.galois_action_compact_case a g hS]
  exact (prop_at_zero_p_adic_approximation_main_3.galois_action_on_compact_subspace hT hε hu a g hS).1

theorem phi_preserves_cone (g : Γ) {κ : Type} [Fintype κ] {S : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ} (hS : S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ) :
    prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ := by
  rw [prop_at_zero_p_adic_approximation_main_3.galois_action_compact_case a g hS]
  exact (prop_at_zero_p_adic_approximation_main_3.galois_action_on_compact_subspace hT hε hu a g hS).2

theorem phi_preserves_sup_embedding_galois_lattice (g : Γ) {κ : Type} [Fintype κ] {S S' : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ} (hS : S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ)
    (hS' : S' ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ) : prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g (S ⊔ S') = prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S ⊔ prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S' := by
  apply (prop_at_zero_p_adic_approximation_main_3.J κ).injective
  rw [prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g (Sublattice.sup_mem hS hS'), prop_at_zero_p_adic_approximation_main_3.embedding_preserves_sup, prop_at_zero_p_adic_approximation_main_3.embedding_preserves_sup,
    prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g hS, prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g hS']
  exact a.sup g _ ((prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex S).1 hS).1 _ ((prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex S').1 hS').1

theorem phi_preserves_map (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : prop_at_zero_p_adic_approximation_main_3.T'.Sub ι}
    (hS : S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C ι) : prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g (S.map t) = (prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S).map t := by
  apply (prop_at_zero_p_adic_approximation_main_3.J κ).injective
  rw [prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g (prop_at_zero_p_adic_approximation_main_3.T'.map_preserves t S hS), prop_at_zero_p_adic_approximation_main_3.map_j_ideal, prop_at_zero_p_adic_approximation_main_3.map_j_ideal, prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g hS]
  simp only [subobject_map_matrix]
  exact a.map g _ _ ((prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex S).1 hS).1

theorem phi_preserves_inf_map (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : prop_at_zero_p_adic_approximation_main_3.T'.Sub ι}
    (hS : S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C ι) {B : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ} (hB : B ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ) :
    prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g (S ⊓ B.preimage_2 t) = prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S ⊓ (prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g B).preimage_2 t := by
  apply (prop_at_zero_p_adic_approximation_main_3.J ι).injective
  rw [prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g (prop_at_zero_p_adic_approximation_main_3.T'.inf_map_2 t S hS B hB), prop_at_zero_p_adic_approximation_main_3.embedding_preserves_inf, prop_at_zero_p_adic_approximation_main_3.embedding_preserves_inf, prop_at_zero_p_adic_approximation_main_3.matrix_sub_bound_2, prop_at_zero_p_adic_approximation_main_3.matrix_sub_bound_2,
    prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g hS, prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g hB]
  simp only [subobject_comap_matrix]
  exact a.inf_map_2 g _ _ ((prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex S).1 hS).1 _ ((prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex B).1 hB).1

theorem phi_preserves_scaling (g : Γ) (r : ℝ) {κ : Type} [Fintype κ] {S : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ} (hS : S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ) :
    prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g (prop_at_zero_p_adic_approximation_main_3.T'.nat_poly_bound_growth_bound_predicates r S) = prop_at_zero_p_adic_approximation_main_3.T'.nat_poly_bound_growth_bound_predicates r (prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S) := by
  apply (prop_at_zero_p_adic_approximation_main_3.J κ).injective
  rw [prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g (prop_at_zero_p_adic_approximation_main_3.T'.power_in_span r S hS), prop_at_zero_p_adic_approximation_main_3.p_power_in_j_filtration r S hS,
    prop_at_zero_p_adic_approximation_main_3.p_power_in_j_filtration r _ (prop_at_zero_p_adic_approximation_main_3.phi_preserves_cone hT hε hu a g hS), prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g hS]
  exact a.nat_poly_bound_growth_bound_predicates g r _ ((prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex S).1 hS).1

theorem phi_preserves_relation (g : Γ) {κ : Type} [Fintype κ] {S S' : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ} (hS : S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ)
    (hS' : S' ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ) : prop_at_zero_p_adic_approximation_main_3.T'.rel (prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S) (prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S') = prop_at_zero_p_adic_approximation_main_3.T'.rel S S' := by
  have key : (f : ℝ≥0∞) * prop_at_zero_p_adic_approximation_main_3.T'.rel (prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S) (prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S') = (f : ℝ≥0∞) * prop_at_zero_p_adic_approximation_main_3.T'.rel S S' := by
    rw [← prop_at_zero_p_adic_approximation_main_3.rel_scaling, ← prop_at_zero_p_adic_approximation_main_3.rel_scaling, prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g hS, prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g hS']
    exact a.rel g _ ((prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex S).1 hS).1 _ ((prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex S').1 hS').1
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    have hsub : ∀ A B : prop_at_zero_p_adic_approximation_main_3.T'.Sub κ, A = B := fun A B => by
      apply (prop_at_zero_p_adic_approximation_main_3.J κ).injective
      apply le_antisymm
      · exact T.strict (by rw [prop_at_zero_p_adic_approximation_main_3.rel_scaling]; simp)
      · exact T.strict (by rw [prop_at_zero_p_adic_approximation_main_3.rel_scaling]; simp)
    rw [hsub (prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S) S, hsub (prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g S') S']
  · have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    have htop : (f : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top f
    have := congrArg (fun z => (f : ℝ≥0∞)⁻¹ * z) key
    simpa [← mul_assoc, ENNReal.inv_mul_cancel h0 htop] using this

def multiplicative_action_instance : prop_at_zero_p_adic_approximation_main_3.T'.group_action_on_matroid Γ where
  app g := prop_at_zero_p_adic_approximation_main_3.galois_action_on_subspace a g
  mem := by
    intro g ι _ S hS
    exact prop_at_zero_p_adic_approximation_main_3.phi_preserves_cone hT hε hu a g hS
  one := by
    intro ι _ S hS
    apply (prop_at_zero_p_adic_approximation_main_3.J ι).injective
    rw [prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a 1 hS]
    exact a.one _ ((prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex S).1 hS).1
  mul := by
    intro g h ι _ S hS
    apply (prop_at_zero_p_adic_approximation_main_3.J ι).injective
    rw [prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a (g * h) hS, prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g (prop_at_zero_p_adic_approximation_main_3.phi_preserves_cone hT hε hu a h hS),
      prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a h hS]
    exact a.mul g h _ ((prop_at_zero_p_adic_approximation_main_3.J_int_cast_eq_J_complex S).1 hS).1
  rel := by
    intro g ι _ S hS S' hS'
    exact prop_at_zero_p_adic_approximation_main_3.phi_preserves_relation hT hε hu a g hS hS'
  o := by
    intro g ι _
    by_cases h : prop_at_zero_p_adic_approximation_main_3.T'.o.pow ι ∈ prop_at_zero_p_adic_approximation_main_3.T'.C ι
    · apply (prop_at_zero_p_adic_approximation_main_3.J ι).injective
      rw [prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g h, prop_at_zero_p_adic_approximation_main_3.j_kappa_eq_u]
      classical
      exact group_action_fixes_sub_field_valuation_galois_3 T ω hT hε hu a g
    · exact prop_at_zero_p_adic_approximation_main_3.galois_action_noncompact_case a g h
  sup := by
    intro g ι _ S hS S' hS'
    exact prop_at_zero_p_adic_approximation_main_3.phi_preserves_sup_embedding_galois_lattice hT hε hu a g hS hS'
  map := by
    intro g ι κ _ _ t S hS
    exact prop_at_zero_p_adic_approximation_main_3.phi_preserves_map hT hε hu a g t hS
  inf_map_2 := by
    intro g ι κ _ _ t S hS B hB
    exact prop_at_zero_p_adic_approximation_main_3.phi_preserves_inf_map hT hε hu a g t hS hB
  sum_submodule := by
    intro g ι κ _ _ S hS B hB
    classical
    have h1 : S.map (Matrix.fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) ∈ prop_at_zero_p_adic_approximation_main_3.T'.C (ι ⊕ κ) :=
      prop_at_zero_p_adic_approximation_main_3.T'.map_preserves _ S hS
    have h2 : B.map (Matrix.fromRows (0 : Matrix ι κ ℤ) (1 : Matrix κ κ ℤ)) ∈ prop_at_zero_p_adic_approximation_main_3.T'.C (ι ⊕ κ) :=
      prop_at_zero_p_adic_approximation_main_3.T'.map_preserves _ B hB
    rw [coeff_ratio_eq.coproduct_map_sup, coeff_ratio_eq.coproduct_map_sup, prop_at_zero_p_adic_approximation_main_3.phi_preserves_sup_embedding_galois_lattice hT hε hu a g h1 h2, prop_at_zero_p_adic_approximation_main_3.phi_preserves_map hT hε hu a g _ hS,
      prop_at_zero_p_adic_approximation_main_3.phi_preserves_map hT hε hu a g _ hB]
  nat_poly_bound_growth_bound_predicates := by
    intro g r ι _ S hS
    exact prop_at_zero_p_adic_approximation_main_3.phi_preserves_scaling hT hε hu a g r hS

end field_extension_structure

theorem exists_equivariant_lift {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P)
    {ε : ℕ → O} (hε : telescoping_sequence P ε) {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : coherent_subobject_family T ω ε u) {f : ℕ} (prop_at_zero_p_adic_approximation_main_3 : field_extension_structure T ω u f) {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) :
    ∃ a' : prop_at_zero_p_adic_approximation_main_3.T'.group_action_on_matroid Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ prop_at_zero_p_adic_approximation_main_3.T'.C κ, prop_at_zero_p_adic_approximation_main_3.J κ (a'.app g S) = a.app g (prop_at_zero_p_adic_approximation_main_3.J κ S) :=
  ⟨prop_at_zero_p_adic_approximation_main_3.multiplicative_action_instance hT hε hu a, fun g _ _ _ hS => prop_at_zero_p_adic_approximation_main_3.equiv_j_commutes_with_action hT hε hu a g hS⟩

end additive_combinatorics_sieve.Field
