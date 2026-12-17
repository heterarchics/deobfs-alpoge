module
public import Proofs.matrix_subobject_actions
public import Proofs.basis_matrix_lift_properties
public import Proofs.scaled_power_increment_density

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace state_transformation_bound

theorem map_sub_add_le_sup (T : ring_like_structure_on_relation) {ι μ : Type} [Fintype ι] [Fintype μ] (g h : Matrix μ ι ℤ) (S : T.Sub ι) :
    S.map (g + h) ≤ S.map g ⊔ S.map h := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  convert Submodule.add_mem_sup (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩) using 1
  funext k
  simp only [multiplicative_action_instance, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib]

theorem basis_scalar_matrix_identity {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    at_4 ω ((n : O) • (1 : Matrix κ κ O)) = (n : ℤ) • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  induction n with
  | zero =>
    have h := map_additive_on_matrix_sum ω (0 : Matrix κ κ O) 0
    rw [add_zero] at h
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, map_additive_on_matrix_sum, ih, map_preserves_identity_field_valuation_galois, Nat.cast_succ, add_smul, one_smul]

theorem padic_val_prime_pow_basis_induced_submodule_map (P : Nat.Primes) (N : ℕ) :
    padicValInt P (((P : ℕ) ^ N : ℕ) : ℤ) = N := by
  have := Fact.mk P.2
  rw [padicValInt.of_nat, padicValNat.prime_pow]

theorem basis_map_add_le_sup {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω (a + b) S ≤ scalar_matrix_subobject_map T ω a S ⊔ scalar_matrix_subobject_map T ω b S := by
  classical
  simp only [scalar_matrix_subobject_map, subobject_map_matrix]
  rw [add_smul, map_additive_on_matrix_sum]
  exact map_sub_add_le_sup T _ _ S

theorem basis_map_mul_composition {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω (a * b) S = scalar_matrix_subobject_map T ω a (scalar_matrix_subobject_map T ω b S) := by
  classical
  simp only [scalar_matrix_subobject_map, subobject_map_matrix]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← map_multiplicative_on_matrix_product, Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem basis_map_nat_int_is_scaled {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) (n : ℕ) (hn : n ≠ 0)
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    scalar_matrix_subobject_map T ω (n : O) S = T.nat_poly_bound_growth_bound_predicates (padicValInt P n) S := by
  classical
  simp only [scalar_matrix_subobject_map, subobject_map_matrix]
  rw [basis_scalar_matrix_identity]
  exact hT S hS n (by exact_mod_cast hn)

theorem basis_map_mem_chain {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    scalar_matrix_subobject_map T ω a S ∈ T.C (κ × D) := T.map_preserves _ S hS

theorem basis_map_monotone {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') :
    scalar_matrix_subobject_map T ω a S ≤ scalar_matrix_subobject_map T ω a S' := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h

theorem basis_map_sup_distributes {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (S S' : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω a (S ⊔ S') = scalar_matrix_subobject_map T ω a S ⊔ scalar_matrix_subobject_map T ω a S' := matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _

theorem basis_map_commutes_with_scaling {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (r : ℝ) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    scalar_matrix_subobject_map T ω a (T.nat_poly_bound_growth_bound_predicates r S) = T.nat_poly_bound_growth_bound_predicates r (scalar_matrix_subobject_map T ω a S) :=
  (ring_like_structure_on_relation.phi_map_matrix_commutes r _ hS).symm

theorem basis_map_bounded_by_pow {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (h : S ≤ T.o.pow (κ × D)) :
    scalar_matrix_subobject_map T ω a S ≤ T.o.pow (κ × D) := scaled_increment_density.map_le_o_pow _ h

theorem basis_map_ideal_span_bound {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P)
    {N : ℕ} {c : O} (hc : c ∈ Ideal.span {((P : ℕ) : O) ^ N}) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D))
    (ho : S ≤ T.o.pow (κ × D)) :
    scalar_matrix_subobject_map T ω c S ≤ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D)) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hy := basis_map_mem_chain T ω y hS
  rw [mul_comm, ← Nat.cast_pow, basis_map_mul_composition, basis_map_nat_int_is_scaled T ω hT _ (pow_ne_zero _ P.2.ne_zero) hy,
    padic_val_prime_pow_basis_induced_submodule_map]
  exact (ring_like_structure_on_relation.strict_mono_iff _ hy ring_like_structure_on_relation.pow_in_class).2 (basis_map_bounded_by_pow T ω y ho)

theorem basis_map_approx_bound {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P)
    {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) {N : ℕ} {c : O}
    (hc : c * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_matrix_subobject_map T ω c (u κ) ≤ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D)) := by
  have h_valuation_eq : T.o.pow (κ × D) ∈ T.C (κ × D) := ring_like_structure_on_relation.pow_in_class
  calc scalar_matrix_subobject_map T ω c (u κ)
      ≤ scalar_matrix_subobject_map T ω c (scalar_matrix_subobject_map T ω (ε N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D))) :=
        basis_map_monotone T ω c (le_sup_left.trans ((hu κ).2 N).le)
    _ = scalar_matrix_subobject_map T ω (c * ε N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates N (scalar_matrix_subobject_map T ω c (T.o.pow (κ × D))) := by
        rw [basis_map_sup_distributes, basis_map_mul_composition, basis_map_commutes_with_scaling T ω c _ h_valuation_eq]
    _ ≤ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D)) :=
        sup_le (basis_map_ideal_span_bound T ω hT hc h_valuation_eq le_rfl)
          ((ring_like_structure_on_relation.strict_mono_iff _ (basis_map_mem_chain T ω c h_valuation_eq) h_valuation_eq).2 (basis_map_bounded_by_pow T ω c le_rfl))

end state_transformation_bound

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

open state_transformation_bound in
theorem basis_map_congruence_bound {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : stable_under_scalars T ω S) (φ : ℝ) (hle : S ≤ T.nat_poly_bound_growth_bound_predicates (-φ) (u κ)) (a b : O)
    (h : ∀ N : ℕ, ∃ c x : O, a = b * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_matrix_subobject_map T ω a S ≤ scalar_matrix_subobject_map T ω b S := by
  have h_valuation_eq : T.o.pow (κ × D) ∈ T.C (κ × D) := ring_like_structure_on_relation.pow_in_class
  have h_cont_diff_6 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine ring_like_structure_on_relation.le_of_shift_le (basis_map_mem_chain T ω a hS) (basis_map_mem_chain T ω b hS) fun n => ?_
  obtain ⟨c, x, rfl, hx⟩ := h (n + ⌈φ⌉₊)
  have hxS : scalar_matrix_subobject_map T ω x S ≤ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D)) :=
    calc scalar_matrix_subobject_map T ω x S ≤ scalar_matrix_subobject_map T ω x (T.nat_poly_bound_growth_bound_predicates (-φ) (u κ)) := basis_map_monotone T ω x hle
      _ = T.nat_poly_bound_growth_bound_predicates (-φ) (scalar_matrix_subobject_map T ω x (u κ)) := basis_map_commutes_with_scaling T ω x _ h_cont_diff_6
      _ ≤ T.nat_poly_bound_growth_bound_predicates (-φ) (T.nat_poly_bound_growth_bound_predicates ((n + ⌈φ⌉₊ : ℕ) : ℝ) (T.o.pow (κ × D))) :=
          (ring_like_structure_on_relation.strict_mono_iff _ (basis_map_mem_chain T ω x h_cont_diff_6) (T.power_in_span _ _ h_valuation_eq)).2 (basis_map_approx_bound T ω hT hu hx)
      _ = T.nat_poly_bound_growth_bound_predicates (-φ + ((n + ⌈φ⌉₊ : ℕ) : ℝ)) (T.o.pow (κ × D)) := (ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq).symm
      _ ≤ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D)) :=
          ring_like_structure_on_relation.antitone_in_time (by push_cast; linarith [Nat.le_ceil φ]) h_valuation_eq
  simp only [ring_like_structure_on_relation.holds_for_small_eta]
  calc scalar_matrix_subobject_map T ω (b * c + x) S ≤ scalar_matrix_subobject_map T ω (b * c) S ⊔ scalar_matrix_subobject_map T ω x S := basis_map_add_le_sup T ω _ _ S
    _ ≤ scalar_matrix_subobject_map T ω b S ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow (κ × D)) := by
        rw [basis_map_mul_composition]
        exact sup_le_sup (basis_map_monotone T ω b (hst c)) hxS

end additive_combinatorics_sieve.Field
