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

abbrev tocomputable_with_exp_bound {O : Type} [CommRing O] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι O :=
  t.map (Int.castRingHom O)

structure field_bridge_data (𝔽 O : Type) [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    (M : finite_strict_complete_distance.{0} 𝔽) (P : Nat.Primes) (𝔓 : Ideal O) where
  inj : Function.Injective (algebraMap O 𝔽)
  sub_unit_trivial : M.top_val = 1
  T : ring_like_structure_on_relation
  distance_struct : distance_structure_entropy_decomposition_determinant.{0} O
  iso : ∀ (κ : Type) [Fintype κ], distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ ≃o T.Sub κ
  rel_commutes : ∀ {κ : Type} [Fintype κ] (A B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ), T.rel (iso κ A) (iso κ B) = distance_struct.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ),
    iso κ' (A.map (tocomputable_with_exp_bound t)) = (iso κ A).map t
  matrix_sub_bound : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    iso κ (B.preimage_2 (tocomputable_with_exp_bound t)) = (iso κ' B).preimage_2 t
  h_sub_mul_bound : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) (B : distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'),
    iso (κ ⊕ κ') (A.sum_submodule B) = (iso κ A).sum_submodule (iso κ' B)
  field_bridge : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T.C κ'
  matrix_sieve_property : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ, ∀ S' ∈ T.C κ',
    S ⊓ iso κ (((iso κ').symm S').preimage_2 t) ∈ T.C κ
  iterated_derivation_submodule_power_bound : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    T.power_2 r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T.power_2 r S)).map t)
  field_reduction : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    ∀ S' ∈ T.C κ', T.power_2 r (S ⊓ iso κ (((iso κ').symm S').preimage_2 t)) =
      T.power_2 r S ⊓ iso κ (((iso κ').symm (T.power_2 r S')).preimage_2 t)
  matrix_property : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T.o.pow κ)).map t) ≤ T.o.pow κ'
  val : O → ℕ
  val_residue_exists : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  val_eq_one_3 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T.power_2 (val a : ℝ) S
  stab_preserved_under : ∀ {κ : Type} [Fintype κ], M.Sub κ →o T.Sub κ
  approx_dual_basis : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), T.is_admissible_sub (stab_preserved_under S) ∧ T.rank_in_subset (stab_preserved_under S) = finite_strict_complete_distance.is_pow_of_succ S
  sub_module_cond : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    stab_preserved_under (S.sum_submodule S' : M.Sub (κ ⊕ κ')) = (stab_preserved_under S).sum_submodule (stab_preserved_under S')
  image_intersection : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ'),
    stab_preserved_under (S ⊓ S'.preimage_2 (toF t)) = stab_preserved_under S ⊓ iso κ (((iso κ').symm (stab_preserved_under S')).preimage_2 t)
  homomorphism_commutes_with_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    iso κ' (((iso κ).symm (stab_preserved_under S)).map t) ≤ stab_preserved_under (S.map (toF t))

namespace field_bridge_data
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

def entropy_dual_of (t : Matrix κ' κ O) (S : B.T.Sub κ) : B.T.Sub κ' := B.iso κ' (((B.iso κ).symm S).map t)

def bridge_backward_map (t : Matrix κ' κ O) (S : B.T.Sub κ') : B.T.Sub κ := B.iso κ (((B.iso κ').symm S).preimage_2 t)

def pair_equiv_fin_mul : theory_with_continuous_lub (M.Sub Unit) :=
  theory_with_continuous_lub.mk_theory_with_continuous_lub B.T B.sub_unit_trivial B.stab_preserved_under (fun S => (B.approx_dual_basis S).1) (fun S => (B.approx_dual_basis S).2)

def delta_i (t : Matrix κ' κ O) (S : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.stab_preserved_under (S.map (toF t))) (B.entropy_dual_of t (B.stab_preserved_under S))

def prime_join_defect (S S' : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.stab_preserved_under (S ⊔ S')) (B.stab_preserved_under S ⊔ B.stab_preserved_under S')

end field_bridge_data

structure reduction_data_field_valuation_galois {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : finite_strict_complete_distance.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) (ι : O →+* algebraic_closure_zmod P)
    (R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)) where
  ker : RingHom.ker ι = 𝔓
  top_val_eq_one_2 : R.top_val = 1
  red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ
  preserves_lattice_configuration_box_element : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), finite_strict_complete_distance.is_pow_of_succ (M := R) (red S) = finite_strict_complete_distance.is_pow_of_succ S
  red_preserves_top_additive_combinatorics_sieve : red (⊤ : M.Sub Unit) = ⊤
  image_respects_direct_sum_inclusion : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    red (S.sum_submodule S' : M.Sub (κ ⊕ κ')) = (red S).sum_submodule (red S')
  image_map_matrix_compatibility : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    (red S).map (t.map ι) ≤ red (S.map (toF t))
  matrix_sub_property_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    R.rel (red (S.map (toF t))) ((red S).map (t.map ι)) ≤ B.delta_i t S
  matrix_sub_property_3 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    finite_strict_complete_distance.is_pow_of_succ (M := R) ((red S).map (t.map ι)) = B.T.rank_in_subset (B.entropy_dual_of t (B.stab_preserved_under S))

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

def field_map (y : M.F) : R.F := step_function_structure_entropy_decomposition_determinant.map_step_function (Z.red (κ := Unit)) (fun S => Z.preserves_lattice_configuration_box_element S) Z.red_preserves_top_additive_combinatorics_sieve y

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
