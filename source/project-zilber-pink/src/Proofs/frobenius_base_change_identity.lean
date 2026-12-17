module

public import Proofs.base_change_heights
public import Proofs.block_diag_submodule_rank
public import Proofs.matroid_entropy_localization

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
open galois_correspondence_rank

universe u

theorem finite_strict_complete_distance.BaseChange.frobenius_base_change_matrix_identity (P : Nat.Primes) [Fact P.1.Prime] {M : finite_strict_complete_distance.{u} (ZMod P.1)} {N : finite_strict_complete_distance.{u} (algebraic_closure_zmod P)}
    (B : finite_strict_complete_distance.BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (algebraic_closure_zmod P)) (A : M.Sub ι) :
    finite_strict_complete_distance.theta_log_map (M := N) ((B.app ι A).map (t.map (· ^ P.1))) = finite_strict_complete_distance.theta_log_map (M := N) ((B.app ι A).map t) := by
  classical
  let S : Set (algebraic_closure_zmod P) := Set.range fun q : κ × ι => t q.1 q.2
  let F : IntermediateField (ZMod P.1) (algebraic_closure_zmod P) := IntermediateField.adjoin (ZMod P.1) S
  have : FiniteDimensional (ZMod P.1) F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let b := Module.finBasis (ZMod P.1) F
  let q_parameter : Matrix κ ι F := fun k i => ⟨t k i, IntermediateField.subset_adjoin _ _ ⟨(k, i), rfl⟩⟩
  have : CharP (algebraic_closure_zmod P) P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) (algebraic_closure_zmod P)).injective P.1
  have : CharP F P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) F).injective P.1
  let σ : F →ₐ[ZMod P.1] F :=
    { frobenius F P.1 with
      commutes' := fun c => by
        change (algebraMap (ZMod P.1) F c) ^ P.1 = algebraMap (ZMod P.1) F c
        rw [← map_pow, ZMod.pow_card] }
  have h1 : q_parameter.map F.val = t := by ext k i; rfl
  have h2 : (q_parameter.map σ).map F.val = t.map (· ^ P.1) := by
    ext k i
    change ((σ (q_parameter k i) : F) : algebraic_closure_zmod P) = t k i ^ P.1
    change (((q_parameter k i) ^ P.1 : F) : algebraic_closure_zmod P) = t k i ^ P.1
    rfl
  have r1 := B.reg F b q_parameter A
  have r2 := B.reg F b (q_parameter.map σ) A
  have iterated_power_tower_bounded_height_finiteness := rank_algebraMap_swap_galois_correspondence_rank_3 (M := M) σ b b q_parameter A
  rw [h1] at r1
  rw [h2] at r2
  change _ = finite_strict_complete_distance.theta_log_map (M := M) ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ => A).map (blockExpand b q_parameter)) at r1
  change _ = finite_strict_complete_distance.theta_log_map (M := M) ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ => A).map (blockExpand b (q_parameter.map σ))) at r2
  have pos : (0 : ℝ) < Fintype.card (Fin (Module.finrank (ZMod P.1) F)) := by
    rw [Fintype.card_fin]
    exact_mod_cast Module.finrank_pos
  refine mul_left_cancel₀ pos.ne' ?_
  rw [r1, r2]
  exact mul_left_cancel₀ pos.ne' iterated_power_tower_bounded_height_finiteness

end entropy_decomposition_determinant
