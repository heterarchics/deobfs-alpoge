module
public import Proofs.function_space_module_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace function_space_module

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable {W : Type} [AddCommGroup W] [Module ℚ W]

variable (A : matroid_structure_entropy_decomposition_determinant_3)

def zmod_char_group_homomorphism (κ : Type) : Set (Submodule L (κ → function_space_type b A.M.W)) := {S | submodule_comap_uncurry b S ∈ A.M.D (κ × D)}

theorem submodule_index_is_galois_closed : DistinguishedSubmoduleSet L (function_space_type b A.M.W) (zmod_char_group_homomorphism b A) where
  bot_mem κ _ := by
    show submodule_comap_uncurry b ⊥ ∈ A.M.D (κ × D)
    rw [restrict_to_q_bot]; exact A.M.bot_mem _
  inf_mem := by
    intro κ _ S T hS hT
    show submodule_comap_uncurry b (S ⊓ T) ∈ A.M.D (κ × D)
    rw [restrict_to_q_inf]; exact A.M.inf_mem hS hT
  sup_mem := by
    intro κ _ S T hS hT
    show submodule_comap_uncurry b (S ⊔ T) ∈ A.M.D (κ × D)
    rw [restrict_to_q_sup]; exact A.M.sup_mem hS hT
  map_mem := by
    intro κ κ' _ _ t S hS
    show submodule_comap_uncurry b (S.map (multiplicative_action_instance (function_space_type b A.M.W) t)) ∈ A.M.D (κ' × D)
    rw [restrict_to_q_map]; exact A.M.map_mem _ hS
  mem_comap_of_mem_valuation_subring := by
    intro κ κ' _ _ t S hS
    show submodule_comap_uncurry b (S.comap (multiplicative_action_instance (function_space_type b A.M.W) t)) ∈ A.M.D (κ × D)
    rw [restrict_to_q_comap]; exact A.M.mem_comap_of_mem_valuation_subring _ hS

def galois_submodule_lattice : matroid_structure_entropy_decomposition_determinant_4.{0} L := matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound (function_space_type b A.M.W) (zmod_char_group_homomorphism b A) (submodule_index_is_galois_closed b A)

def lift_submodule_to_product {κ : Type} (S : (galois_submodule_lattice b A).Sub κ) : A.M.Sub (κ × D) := ⟨submodule_comap_uncurry b S.1, S.2⟩

variable {b A}

theorem lift_preserves_order {κ : Type} [Fintype κ] {S T : (galois_submodule_lattice b A).Sub κ} : lift_submodule_to_product b A S ≤ lift_submodule_to_product b A T ↔ S ≤ T :=
  restriction_le_iff b

theorem lift_is_injective_function_space_module {κ : Type} [Fintype κ] : Function.Injective (lift_submodule_to_product b A (κ := κ)) := fun _ _ h =>
  le_antisymm (lift_preserves_order.1 h.le) (lift_preserves_order.1 h.ge)

theorem lift_preserves_meet_function_space_module {κ : Type} [Fintype κ] (S T : (galois_submodule_lattice b A).Sub κ) :
    lift_submodule_to_product b A (S ⊓ T) = lift_submodule_to_product b A S ⊓ lift_submodule_to_product b A T := Subtype.ext (restrict_to_q_inf b S.1 T.1)

theorem lift_preserves_join_function_space_module {κ : Type} [Fintype κ] (S T : (galois_submodule_lattice b A).Sub κ) :
    lift_submodule_to_product b A (S ⊔ T) = lift_submodule_to_product b A S ⊔ lift_submodule_to_product b A T := Subtype.ext (restrict_to_q_sup b S.1 T.1)

theorem lift_preserves_bot {κ : Type} [Fintype κ] : lift_submodule_to_product b A (⊥ : (galois_submodule_lattice b A).Sub κ) = ⊥ :=
  Subtype.ext (restrict_to_q_bot b)

theorem support_of_top_is_top {κ : Type} [Fintype κ] : lift_submodule_to_product b A (⊤ : (galois_submodule_lattice b A).Sub κ) = ⊤ :=
  Subtype.ext (restrict_to_q_top b)

theorem support_map_matrix {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (galois_submodule_lattice b A).Sub κ) :
    lift_submodule_to_product b A (S.map t) = (lift_submodule_to_product b A S).map (at_4 b t) := Subtype.ext (restrict_to_q_map b t S.1)

theorem support_comap_matrix {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (galois_submodule_lattice b A).Sub κ') :
    lift_submodule_to_product b A (S.preimage_2 t) = (lift_submodule_to_product b A S).preimage_2 (at_4 b t) := Subtype.ext (restrict_to_q_comap b t S.1)

theorem scalar_matrix_map_le_self_function_space_module {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : Submodule L (κ → function_space_type b W)) :
    S.map (multiplicative_action_instance (function_space_type b W) (a • (1 : Matrix κ κ L))) ≤ S := by
  rintro y ⟨x, hx, rfl⟩
  rw [scalar_matrix_mul_id]
  exact S.smul_mem a hx

theorem map_single_matrix_le_self {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : (galois_submodule_lattice b A).Sub κ) :
    S.map (a • (1 : Matrix κ κ L)) ≤ S :=
  scalar_matrix_map_le_self_function_space_module a S.1

theorem support_satisfies_condition {κ : Type} [Fintype κ] [DecidableEq κ] (S : (galois_submodule_lattice b A).Sub κ) :
    filter_structure_shift_lift_convexity b A (lift_submodule_to_product b A S) := fun a => by
  rw [← support_map_matrix]
  exact lift_preserves_order.2 (map_single_matrix_le_self a S)

theorem scalar_map_stability {κ : Type} [Fintype κ] [DecidableEq κ] {S : A.M.Sub (κ × D)} (h : filter_structure_shift_lift_convexity b A S) (a : L) :
    (S.1 : Submodule ℚ (κ × D → A.M.W)).map (multiplicative_action_instance A.M.W (at_4 b (a • (1 : Matrix κ κ L)))) ≤ S.1 :=
  h a

def mk_sub_from_condition {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : filter_structure_shift_lift_convexity b A S) :
    (galois_submodule_lattice b A).Sub κ :=
  ⟨lift_to_l_submodule b (S.1 : Submodule ℚ (κ × D → A.M.W)) (scalar_map_stability h),
    (congrArg (· ∈ A.M.D (κ × D)) (restrict_lift_inverse b (S.1 : Submodule ℚ (κ × D → A.M.W)) (scalar_map_stability h))).mpr
      S.2⟩

theorem support_mk_inv {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : filter_structure_shift_lift_convexity b A S) :
    lift_submodule_to_product b A (mk_sub_from_condition S h) = S :=
  Subtype.ext (restrict_lift_inverse b (S.1 : Submodule ℚ (κ × D → A.M.W)) (scalar_map_stability h))

variable (b A)

end function_space_module

end additive_combinatorics_sieve.Field
