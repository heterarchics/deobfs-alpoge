module
public import Proofs.matrix_subobject_actions
public import Proofs.basis_matrix_lift_properties
public import Proofs.scaled_power_increment_density

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem matrix_valuation_monotone (t : Matrix κ' κ O) (c : O) (N : ℕ) :
    subobject_map_matrix T ω t (scalar_matrix_subobject_map T ω c (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D))) ≤
      scalar_matrix_subobject_map T ω c (T.o.pow (κ' × D)) ⊔ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ' × D)) := by
  classical
  have h_valuation_eq : T.o.pow (κ × D) ∈ T.C (κ × D) := ring_like_structure_on_relation.pow_in_class
  have h_pow_in_class : T.o.pow (κ' × D) ∈ T.C (κ' × D) := ring_like_structure_on_relation.pow_in_class
  have hmo : (T.o.pow (κ × D)).map (at_4 ω t) ≤ T.o.pow (κ' × D) := scaled_increment_density.map_le_o_pow _ le_rfl
  simp only [scalar_matrix_subobject_map, subobject_map_matrix]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
  refine sup_le_sup ?_ ?_
  · have e : at_4 ω t * at_4 ω (c • (1 : Matrix κ κ O)) = at_4 ω (c • (1 : Matrix κ' κ' O)) * at_4 ω t := by
      rw [← map_multiplicative_on_matrix_product, ← map_multiplicative_on_matrix_product, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, e, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hmo
  · rw [← ring_like_structure_on_relation.phi_map_matrix_commutes _ _ h_valuation_eq]
    exact (ring_like_structure_on_relation.strict_mono_iff _ (T.map_preserves _ _ h_valuation_eq) h_pow_in_class).2 hmo

theorem matrix_valuation_leq_sub {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) (t : Matrix κ' κ O) :
    subobject_map_matrix T ω t (u κ) ≤ u κ' := by
  have h_cont_diff_6 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine ring_like_structure_on_relation.le_of_shift_le (T.map_preserves _ _ h_cont_diff_6) (hu κ').1 fun n => ?_
  simp only [ring_like_structure_on_relation.holds_for_small_eta]
  rw [(hu κ').2 n]
  calc subobject_map_matrix T ω t (u κ) ≤ subobject_map_matrix T ω t (u κ ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D))) :=
        matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ le_sup_left
    _ = subobject_map_matrix T ω t (scalar_matrix_subobject_map T ω (ε n) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D))) := by
        rw [(hu κ).2 n]
    _ ≤ _ := matrix_valuation_monotone T ω t (ε n) n

theorem group_action_fixes_sub_field_valuation_galois_2 {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) {Γ : Type} [Group Γ]
    (a : T.group_action_on_matroid Γ) (g : Γ) : a.app g (u κ) = u κ := by
  have h_valuation_eq : T.o.pow (κ × D) ∈ T.C (κ × D) := ring_like_structure_on_relation.pow_in_class
  have h_cont_diff_6 : u κ ∈ T.C (κ × D) := (hu κ).1
  have app_g_in_t : a.app g (u κ) ∈ T.C (κ × D) := a.mem g _ h_cont_diff_6
  have h_ball_bound_2 : ∀ n : ℕ, T.holds_for_small_eta n (a.app g (u κ)) = T.holds_for_small_eta n (u κ) := by
    intro n
    have h_map_algebra : T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.power_in_span _ _ h_valuation_eq
    have hsC : scalar_matrix_subobject_map T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.map_preserves _ _ h_valuation_eq
    simp only [ring_like_structure_on_relation.holds_for_small_eta]
    calc a.app g (u κ) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D)) = a.app g (u κ ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D))) := by
          rw [a.sup g _ h_cont_diff_6 _ h_map_algebra, a.smul_pow_decomposition]
      _ = a.app g (scalar_matrix_subobject_map T ω (ε n) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D))) := by
          rw [(hu κ).2 n]
      _ = scalar_matrix_subobject_map T ω (ε n) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D)) := by
          rw [a.sup g _ hsC _ h_map_algebra, a.smul_pow_decomposition]
          congr 1
          simp only [scalar_matrix_subobject_map, subobject_map_matrix]
          rw [a.map g _ _ h_valuation_eq, a.o g]
      _ = u κ ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D)) := ((hu κ).2 n).symm
  exact le_antisymm (ring_like_structure_on_relation.le_of_shift_le app_g_in_t h_cont_diff_6 fun n => (h_ball_bound_2 n).symm ▸ le_sup_left)
    (ring_like_structure_on_relation.le_of_shift_le h_cont_diff_6 app_g_in_t fun n => (h_ball_bound_2 n) ▸ le_sup_left)

end additive_combinatorics_sieve.Field
