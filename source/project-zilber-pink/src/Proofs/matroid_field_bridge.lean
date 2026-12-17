module
public import Proofs.galois_matrix_unramified_prime

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

abbrev toF {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι 𝔽 :=
  t.map (algebraMap O 𝔽)

abbrev tomain_hypotheses_bundle_automorphic_transfer_framework_2 {O : Type} [CommRing O] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι O :=
  t.map (Int.castRingHom O)

structure field_bridge_data (𝔽 O : Type) [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    (M : finite_strict_complete_distance.{0} 𝔽) (P : Nat.Primes) (𝔓 : Ideal O) where
  inj : Function.Injective (algebraMap O 𝔽)
  sub_unit_trivial : M.lift_sum_formula = 1
  T : ring_like_structure_on_relation
  distance_struct : distance_structure_entropy_decomposition_determinant.{0} O
  iso : ∀ (κ : Type) [Fintype κ], distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ ≃o T.Sub κ
  rel_commutes : ∀ {κ : Type} [Fintype κ] (A B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ), T.rel (iso κ A) (iso κ B) = distance_struct.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ),
    iso κ' (A.map (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) = (iso κ A).map t
  matrix_sub_bound : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    iso κ (B.preimage_2 (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) = (iso κ' B).preimage_2 t
  h_sub_mul_bound : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) (B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    iso (κ ⊕ κ') (A.sum_submodule B) = (iso κ A).sum_submodule (iso κ' B)
  field_bridge : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T.C κ'
  matrix_sieve_property : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ, ∀ S' ∈ T.C κ',
    S ⊓ iso κ (((iso κ').symm S').preimage_2 t) ∈ T.C κ
  iterated_derivation_submodule_power_bound : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    T.nat_poly_bound_growth_bound_predicates r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T.nat_poly_bound_growth_bound_predicates r S)).map t)
  field_reduction : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    ∀ S' ∈ T.C κ', T.nat_poly_bound_growth_bound_predicates r (S ⊓ iso κ (((iso κ').symm S').preimage_2 t)) =
      T.nat_poly_bound_growth_bound_predicates r S ⊓ iso κ (((iso κ').symm (T.nat_poly_bound_growth_bound_predicates r S')).preimage_2 t)
  matrix_property_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T.o.pow κ)).map t) ≤ T.o.pow κ'
  val : O → ℕ
  val_residue_exists : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  val_eq_one_4 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T.nat_poly_bound_growth_bound_predicates (val a : ℝ) S
  conjugate_tau : ∀ {κ : Type} [Fintype κ], M.Sub κ →o T.Sub κ
  approx_dual_basis : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), T.is_admissible_sub (conjugate_tau S) ∧ T.rank_in_subset (conjugate_tau S) = finite_strict_complete_distance.theta_log_map S
  sub_module_cond : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    conjugate_tau (S.sum_submodule S' : M.Sub (κ ⊕ κ')) = (conjugate_tau S).sum_submodule (conjugate_tau S')
  image_intersection : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ'),
    conjugate_tau (S ⊓ S'.preimage_2 (toF t)) = conjugate_tau S ⊓ iso κ (((iso κ').symm (conjugate_tau S')).preimage_2 t)
  op_commutes_with : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    iso κ' (((iso κ).symm (conjugate_tau S)).map t) ≤ conjugate_tau (S.map (toF t))

namespace field_bridge_data
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

def graph_is_open (t : Matrix κ' κ O) (S : B.T.Sub κ) : B.T.Sub κ' := B.iso κ' (((B.iso κ).symm S).map t)

def distance_bound_for_approximants_probabilistic_independence_bounds (t : Matrix κ' κ O) (S : B.T.Sub κ') : B.T.Sub κ := B.iso κ (((B.iso κ').symm S).preimage_2 t)

def valuation_subring_from_prime_ideal_valuation_galois_descent : theory_with_continuous_lub (M.Sub Unit) :=
  theory_with_continuous_lub.mk_theory_with_continuous_lub B.T B.sub_unit_trivial B.conjugate_tau (fun S => (B.approx_dual_basis S).1) (fun S => (B.approx_dual_basis S).2)

def delta_i (t : Matrix κ' κ O) (S : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.conjugate_tau (S.map (toF t))) (B.graph_is_open t (B.conjugate_tau S))

def prime_join_defect (S S' : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.conjugate_tau (S ⊔ S')) (B.conjugate_tau S ⊔ B.conjugate_tau S')

end field_bridge_data

structure reduction_data_field_valuation_galois {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : finite_strict_complete_distance.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) (ι : O →+* algebraic_closure_zmod P)
    (R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)) where
  ker : RingHom.ker ι = 𝔓
  top_val_eq_one_2 : R.lift_sum_formula = 1
  red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ
  preserves_lattice_configuration_box_element : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), finite_strict_complete_distance.theta_log_map (M := R) (red S) = finite_strict_complete_distance.theta_log_map S
  red_top_is_top_ring_hom_reduction_properties : red (⊤ : M.Sub Unit) = ⊤
  dual_map_preserves_submodule_join : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    red (S.sum_submodule S' : M.Sub (κ ⊕ κ')) = (red S).sum_submodule (red S')
  image_map_matrix_compatibility : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    (red S).map (t.map ι) ≤ red (S.map (toF t))
  matrix_sub_property_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    R.rel (red (S.map (toF t))) ((red S).map (t.map ι)) ≤ B.delta_i t S
  matrix_sub_property_3 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    finite_strict_complete_distance.theta_log_map (M := R) ((red S).map (t.map ι)) = B.T.rank_in_subset (B.graph_is_open t (B.conjugate_tau S))

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

def field_map (y : M.F) : R.F := step_function_structure_entropy_decomposition_determinant.map_step_function (Z.red (κ := Unit)) (fun S => Z.preserves_lattice_configuration_box_element S) Z.red_top_is_top_ring_hom_reduction_properties y

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
