import Proofs.p_adic_valuation_galois_bounds
import Proofs.lie_adjugation_intertwining_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix almost_complex_lattice_automorphic.L
theorem adjoin_eigenvector_scalar {n : ℕ} {F : Type} [Field F] {A B : sq_matrix n F} (b : B ∈ Algebra.adjoin F {A}) (c : F) :
    ∃ c' : F, ∀ z, A *ᵥ z = c • z → B *ᵥ z = c' • z := by
  induction b using Algebra.adjoin_induction with
  | mem x h => exact ⟨c, h ▸ fun _ => id⟩
  | algebraMap r => exact ⟨r, fun z _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
  | add x y _ _ h h' => exact h.elim fun a h => h'.elim fun b h' => ⟨a + b, fun z e => by rw [add_mulVec, h z e, h' z e, add_smul]⟩
  | mul x y _ _ h h' => exact h.elim fun a h => h'.elim fun b h' => ⟨b * a, fun z e => by
      rw [← mulVec_mulVec, h' z e, mulVec_smul, h z e, smul_smul]⟩
theorem p_adic_torus_element_property_idempotent_eigenvalue_bounds (theta_log_map : lie_adjugation_intertwining.p_adic_log_spectrum_bound) : p_adic_torus_element_property_p_adic_valuation_galois_2 := fun D l hl g h2 property_N h => by
  have r1 := Padic.norm_p_lt_one (p := l)
  have height_zero_real : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hl.out.ne_zero)
  have b : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ‖(l : ℚ_[l])‖ (g - 1) := fun i j => (h i j).1
  have nat_poly_bound_growth_bound_predicates : ∀ {A : sq_matrix D.n ℚ_[l]}, matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 A → ∀ k, matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 (A ^ k) := fun {A} a k => by
    induction k with
    | zero => exact pow_zero A ▸ one_satisfies_p_adic_valuation_galois_2
    | succ k ih => exact pow_succ A k ▸ one_mul (1 : ℝ) ▸ ih.mul a one_pos.le one_pos.le
  have hm : ∀ k, parabolic_automorphism_structure D.L (g ^ k) := fun k => by
    induction k with
    | zero => exact fun x => by simp
    | succ k ih => exact pow_succ g k ▸ ih.mul property_N.2
  obtain ⟨⟨a, m⟩, k⟩ := theta_log_map D.n D.L l (g ^ l) ⟨_, D.mem⟩ ⟨⟨property_N.1.pow l, hm l⟩, nat_poly_bound_growth_bound_predicates (b.int r1.le) l,
    inv_pow' g l ▸ nat_poly_bound_growth_bound_predicates (fun i j => (h i j).2) l⟩
  obtain ⟨a1, -, a2⟩ := k a m
  have t := (to_transfer_data b height_zero_real.le r1.le l).1.add (b.smul l)
  rw [sub_add_cancel] at t
  replace a1 := Algebra.adjoin_le (Set.singleton_subset_iff.2 (pow_mem (Algebra.self_mem_adjoin_singleton _ g) l)) a1
  obtain ⟨c, hc⟩ := adjoin_eigenvector_scalar a1 1
  obtain ⟨c', hc'⟩ := adjoin_eigenvector_scalar (a2 fun i j => (t i j).trans_lt ((mul_lt_of_lt_one_left height_zero_real r1).trans_eq Padic.norm_p)) 0
  have f : g *ᵥ a = a := ad_L_injective_char_zero D.mem (property_N.1.mul_right_cancel ((property_N.2 a).symm.trans
    (Algebra.commute_of_mem_adjoin_singleton_of_commute a1 (Commute.refl g)).eq))
  have s : ad D.L _ a *ᵥ a = 0 := funext fun i => CharZero.eq_neg_self_iff.1 (congrFun (ad_antisymmetric_simultaneous_diagonalization_lie a a) i)
  simp only [zero_smul, one_smul] at hc hc'
  refine ⟨a, a1, fun z => ⟨fun e => matrix_power_fixpoint h2 hl.out.pos b ?_, fun e => ?_⟩⟩
  · rcases eq_or_ne a 0 with rfl | a0
    · have := hm l z
      have o : ∀ x, g ^ l *ᵥ x = c' • x := fun x => hc' x (by rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec])
      exact ad_L_injective_char_zero D.mem ((property_N.1.pow l).mul_right_cancel (this.symm.trans (mulVec_injective (funext fun x => by
        rw [← mulVec_mulVec, ← mulVec_mulVec, o, o, mulVec_smul]))))
    · rw [hc' z e, smul_left_injective _ a0 ((hc' a s).symm.trans ((exists_power_fixing f l).trans (one_smul _ a).symm)), one_smul]
  · rcases eq_or_ne a 0 with rfl | a0
    · rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
    · rw [hc z e, (smul_eq_zero.1 ((hc a f).symm.trans s)).resolve_right a0, zero_smul]

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
