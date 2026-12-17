import Proofs.span_submodule_heights
import Proofs.root_of_unity_dft_identity
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P
open Matrix root_of_unity_height
open Fintype (card)

theorem eigenvalue_compat_implies_primitive_root_factorization (hk : tensor_extension_with_matrix_compatibility) : primitive_root_matrix_factorization := by
  intro ι T _ _ x L k l b h_q_4 curry_pair inj hl index_three lb hζ nonvanishing_persists hL hb
  choose P hP e using fun p : Fin (l * card ι + 1) × ι × Fin l => main_result_6_2 curry_pair hL hb hl.pos lb p.1 p.2.1 (inv_mem (pow_mem nonvanishing_persists p.2.2.1))
  refine ⟨_, fun j => P ((Fintype.equivFin _).symm j), ?_, fun j => hP _, fun a => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (card ι), pow_succ', sq]
    exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (Nat.le_mul_self _))
  · obtain ⟨c, i, r, poly_f, h1, h2, h3⟩ := from_avg curry_pair hk inj hl index_three lb hζ a
    have pr : IsPrimitiveRoot (h_q_4 ^ r.1) l := hζ.pow_of_coprime _ ((hl.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt poly_f r.2)).symm)
    have s : ∀ m : ℕ, a + b + m • b = a + (m + 1) • b := fun m => by rw [succ_nsmul', add_assoc]
    refine ⟨Fintype.equivFin _ (c, i, r), _, h_q_4 ^ r.1, h2, pr, ?_, ?_, h3⟩
    · simp only [Equiv.symm_apply_apply]
      exact e (c, i, r) a h1
    · have := e (c, i, r) (a + b) fun m => by rw [s]; exact h1 _
      simp only [s] at this
      rw [conditional_vector_value (pr.ne_zero hl.ne_zero) pr.pow_eq_one (fun m => x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b)) (by rw [lb, zero_nsmul])] at this
      simp only [Equiv.symm_apply_apply]
      exact this

end theta_abelian_variety_heights.P
