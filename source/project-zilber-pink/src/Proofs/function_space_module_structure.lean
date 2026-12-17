module
public import Proofs.galois_filtration_valuation_ext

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

def matrix_to_module_end_alg_hom (W : Type) [AddCommGroup W] [Module ℚ W] : Matrix D D ℚ →ₐ[ℚ] Module.End ℚ (D → W) where
  toFun t := multiplicative_action_instance W t
  map_one' := group_action_identity_group_action_lie_algebra_3
  map_mul' s t := group_action_mul_compat_group_action_lie_algebra s t
  map_zero' := matrix_to_linear_map_zero
  map_add' s t := matrix_to_linear_map_add s t
  commutes' r := by
    show multiplicative_action_instance W (algebraMap ℚ (Matrix D D ℚ) r) = algebraMap ℚ (Module.End ℚ (D → W)) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, matrix_to_linear_map_smul, group_action_identity_group_action_lie_algebra_3]
    rfl

def function_space_type (_b : Module.Basis D ℚ L) (W : Type) : Type := D → W

variable (W : Type) [AddCommGroup W] [Module ℚ W]

instance : AddCommGroup (function_space_type b W) := inferInstanceAs (AddCommGroup (D → W))

instance : Module ℚ (function_space_type b W) := inferInstanceAs (Module ℚ (D → W))

def field_to_end_ring_hom : L →+* Module.End ℚ (function_space_type b W) :=
  ((matrix_to_module_end_alg_hom (D := D) W).comp (Algebra.leftMulMatrix b)).toRingHom

instance : Module L (function_space_type b W) := Module.compHom (function_space_type b W) (field_to_end_ring_hom b W)

variable {W}

theorem smul_eq_smul_def (a : L) (y : function_space_type b W) :
    a • y = (multiplicative_action_instance W (Algebra.leftMulMatrix b a) (y : D → W) : D → W) := rfl

instance : IsScalarTower ℚ L (function_space_type b W) where
  smul_assoc q a y := by
    show multiplicative_action_instance W (Algebra.leftMulMatrix b (q • a)) (y : D → W) = q • multiplicative_action_instance W (Algebra.leftMulMatrix b a) y
    rw [map_smul]
    exact matrix_vec_mul_smul (W := W) q _ (y : D → W)

variable (W) in
def curry_pair_fn (κ : Type) : (κ → function_space_type b W) ≃ₗ[ℚ] (κ × D → W) where
  toFun x p := (x p.1 : D → W) p.2
  invFun y k := (fun c => y (k, c) : D → W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem currying_equiv_evaluation {κ : Type} (x : κ → function_space_type b W) (k : κ) (c : D) :
    curry_pair_fn b W κ x (k, c) = (x k : D → W) c := rfl

theorem eval_distributes_over_finset_sum {ι : Type} (s : Finset ι) (f : ι → function_space_type b W) (c : D) :
    ((∑ i ∈ s, f i : function_space_type b W) : D → W) c = ∑ i ∈ s, (f i : D → W) c :=
  Finset.sum_apply c s f

theorem matrix_mul_commutes_eval {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (x : κ → function_space_type b W) :
    curry_pair_fn b W κ' (multiplicative_action_instance (function_space_type b W) t x) = multiplicative_action_instance W (at_4 b t) (curry_pair_fn b W κ x) := by
  funext p
  obtain ⟨k, c⟩ := p
  rw [currying_equiv_evaluation, mulVec_apply_x, mulVec_apply_x, Fintype.sum_prod_type, eval_distributes_over_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (∑ c', Algebra.leftMulMatrix b (t k i) c c' • (x i : D → W) c') = _
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem scalar_matrix_mul_id {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (x : κ → function_space_type b W) :
    multiplicative_action_instance (function_space_type b W) (a • (1 : Matrix κ κ L)) x = a • x := by
  rw [matrix_vec_mul_smul, gl_rep_one]

def submodule_comap_uncurry {κ : Type} (S : Submodule L (κ → function_space_type b W)) : Submodule ℚ (κ × D → W) :=
  (S.restrictScalars ℚ).map (curry_pair_fn b W κ : (κ → function_space_type b W) →ₗ[ℚ] (κ × D → W))

theorem mem_restrict_to_q_iff {κ : Type} {S : Submodule L (κ → function_space_type b W)} {y : κ × D → W} :
    y ∈ submodule_comap_uncurry b S ↔ (curry_pair_fn b W κ).symm y ∈ S := by
  rw [submodule_comap_uncurry, Submodule.mem_map_equiv, Submodule.restrictScalars_mem]

theorem restriction_le_iff {κ : Type} {S T : Submodule L (κ → function_space_type b W)} :
    submodule_comap_uncurry b S ≤ submodule_comap_uncurry b T ↔ S ≤ T := by
  constructor
  · intro h x hx
    have hy : curry_pair_fn b W κ x ∈ submodule_comap_uncurry b S := by
      rw [mem_restrict_to_q_iff, LinearEquiv.symm_apply_apply]; exact hx
    have := h hy
    rwa [mem_restrict_to_q_iff, LinearEquiv.symm_apply_apply] at this
  · intro h y hy
    rw [mem_restrict_to_q_iff] at hy ⊢
    exact h hy

theorem restrict_to_q_inf {κ : Type} (S T : Submodule L (κ → function_space_type b W)) :
    submodule_comap_uncurry b (S ⊓ T) = submodule_comap_uncurry b S ⊓ submodule_comap_uncurry b T := by
  ext y
  simp only [Submodule.mem_inf, mem_restrict_to_q_iff]

theorem restrict_to_q_sup {κ : Type} (S T : Submodule L (κ → function_space_type b W)) :
    submodule_comap_uncurry b (S ⊔ T) = submodule_comap_uncurry b S ⊔ submodule_comap_uncurry b T := by
  have h : (S ⊔ T).restrictScalars ℚ = S.restrictScalars ℚ ⊔ T.restrictScalars ℚ :=
    map_sup (Submodule.restrictScalarsLatticeHom ℚ L (κ → function_space_type b W)) S T
  rw [submodule_comap_uncurry, submodule_comap_uncurry, submodule_comap_uncurry, h, Submodule.map_sup]

theorem restrict_to_q_bot {κ : Type} : submodule_comap_uncurry b (⊥ : Submodule L (κ → function_space_type b W)) = ⊥ := by
  ext y
  rw [mem_restrict_to_q_iff, Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

theorem restrict_to_q_top {κ : Type} : submodule_comap_uncurry b (⊤ : Submodule L (κ → function_space_type b W)) = ⊤ := by
  ext y
  simp only [mem_restrict_to_q_iff, Submodule.mem_top]

theorem restrict_to_q_map {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ → function_space_type b W)) :
    submodule_comap_uncurry b (S.map (multiplicative_action_instance (function_space_type b W) t)) = (submodule_comap_uncurry b S).map (multiplicative_action_instance W (at_4 b t)) := by
  ext y
  rw [mem_restrict_to_q_iff, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨curry_pair_fn b W κ x, ?_, ?_⟩
    · rw [mem_restrict_to_q_iff, LinearEquiv.symm_apply_apply]; exact hx
    · rw [← matrix_mul_commutes_eval, hxy, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz, hzy⟩
    rw [mem_restrict_to_q_iff] at hz
    refine ⟨(curry_pair_fn b W κ).symm z, hz, ?_⟩
    rw [← hzy, LinearEquiv.eq_symm_apply, matrix_mul_commutes_eval, LinearEquiv.apply_symm_apply]

theorem restrict_to_q_comap {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ' → function_space_type b W)) :
    submodule_comap_uncurry b (S.comap (multiplicative_action_instance (function_space_type b W) t)) = (submodule_comap_uncurry b S).comap (multiplicative_action_instance W (at_4 b t)) := by
  ext y
  rw [mem_restrict_to_q_iff, Submodule.mem_comap, Submodule.mem_comap, mem_restrict_to_q_iff]
  have h : (curry_pair_fn b W κ').symm (multiplicative_action_instance W (at_4 b t) y) = multiplicative_action_instance (function_space_type b W) t ((curry_pair_fn b W κ).symm y) := by
    rw [LinearEquiv.symm_apply_eq, matrix_mul_commutes_eval, LinearEquiv.apply_symm_apply]
  rw [h]

def lift_to_l_submodule {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (multiplicative_action_instance W (at_4 b (a • (1 : Matrix κ κ L)))) ≤ S) : Submodule L (κ → function_space_type b W) where
  carrier := {x | curry_pair_fn b W κ x ∈ S}
  add_mem' := by
    intro x y hx hy
    show curry_pair_fn b W κ (x + y) ∈ S
    rw [map_add]; exact S.add_mem hx hy
  zero_mem' := by
    show curry_pair_fn b W κ 0 ∈ S
    rw [map_zero]; exact S.zero_mem
  smul_mem' := by
    intro a x hx
    show curry_pair_fn b W κ (a • x) ∈ S
    rw [← scalar_matrix_mul_id, matrix_mul_commutes_eval]
    exact h a (Submodule.mem_map_of_mem hx)

theorem restrict_lift_inverse {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (multiplicative_action_instance W (at_4 b (a • (1 : Matrix κ κ L)))) ≤ S) : submodule_comap_uncurry b (lift_to_l_submodule b S h) = S := by
  ext y
  rw [mem_restrict_to_q_iff]
  show curry_pair_fn b W κ ((curry_pair_fn b W κ).symm y) ∈ S ↔ y ∈ S
  rw [LinearEquiv.apply_symm_apply]

end function_space_module

end additive_combinatorics_sieve.Field
