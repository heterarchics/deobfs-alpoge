module

public import Proofs.gl2_zmod_perm_galois

@[expose] public section

namespace valuation_height_bounds_3

open scoped LinearAlgebra.Projectivization

variable {p : ℕ} [Fact p.Prime]

private theorem gl2_action_fixed_point_iff (g : GL (Fin 2) (ZMod p)) (v : Fin 2 → GaloisField p 2)
    (boolean_component_weight : v ≠ 0) :
    gl2_zmod_to_perm_galois p g (Projectivization.mk (GaloisField p 2) v boolean_component_weight) =
        Projectivization.mk (GaloisField p 2) v boolean_component_weight ↔
      ∃ a : GaloisField p 2,
        a • v = (g.val.map (algebraMap (ZMod p) (GaloisField p 2))).mulVec v := by
  change Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2)) g) •
      Projectivization.mk (GaloisField p 2) v boolean_component_weight = _ ↔ _
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  rfl

theorem gl2_action_kernel_is_center : (gl2_zmod_to_perm_galois p).ker = Subgroup.center (GL (Fin 2) (ZMod p)) := by
  ext g
  rw [MonoidHom.mem_ker, Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  constructor
  · intro hg
    have key (v : Fin 2 → GaloisField p 2) (boolean_component_weight : v ≠ 0) := (gl2_action_fixed_point_iff g v boolean_component_weight).1
      (by rw [hg]; rfl)
    obtain ⟨a, ha⟩ := key ![1, 0] (by simp)
    obtain ⟨b, hb⟩ := key ![0, 1] (by simp)
    obtain ⟨c, hc⟩ := key ![1, 1] (by simp)
    have hinj := (algebraMap (ZMod p) (GaloisField p 2)).injective
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    have h2 := congrFun hb 0
    have h3 := congrFun hb 1
    have h4 := congrFun hc 0
    have h5 := congrFun hc 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3 h4 h5
    refine ⟨g.val 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply hinj <;> simp <;> grind
  · rintro ⟨c, hc⟩
    refine Equiv.ext fun x ↦ ?_
    induction x using Projectivization.ind with
    | h v boolean_component_weight =>
      refine (gl2_action_fixed_point_iff g v boolean_component_weight).2 ⟨algebraMap (ZMod p) (GaloisField p 2) c, ?_⟩
      ext i
      fin_cases i <;> simp [← hc, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end valuation_height_bounds_3
