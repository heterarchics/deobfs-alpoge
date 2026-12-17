module
public import Proofs.crt_bilinear_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

def zmod_modular_reduction {rho_image_in_ball : ℕ} (rho_image_in_adjoin : ℕ) (L : saturation_set → ZMod rho_image_in_ball) : saturation_set → ZMod rho_image_in_adjoin := fun ω => ((L ω).val : ZMod rho_image_in_adjoin)

def zmod_quotient_mod {rho_image_in_ball : ℕ} (rho_image_in_adjoin v : ℕ) [NeZero v] (L : saturation_set → ZMod rho_image_in_ball) : saturation_set → Fin v :=
  fun ω => ⟨((L ω).val / rho_image_in_adjoin) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩

theorem eq_of_mod_div_eq {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball] (rho_image_in_adjoin : ℕ) {x y : ZMod rho_image_in_ball} (h1 : x.val % rho_image_in_adjoin = y.val % rho_image_in_adjoin)
    (h2 : x.val / rho_image_in_adjoin = y.val / rho_image_in_adjoin) : x = y :=
  ZMod.val_injective _ (by rw [← Nat.mod_add_div x.val rho_image_in_adjoin, ← Nat.mod_add_div y.val rho_image_in_adjoin, h1, h2])

theorem div_lt_of_lt_mul_additive_combinatorics_sieve {a rho_image_in_adjoin v : ℕ} (h_coeff_bounded : 0 < rho_image_in_adjoin) (ha : a < rho_image_in_adjoin * v) : a / rho_image_in_adjoin < v :=
  (Nat.div_lt_iff_lt_mul h_coeff_bounded).2 (by rwa [mul_comm] at ha)

def zmod_crt_equiv_additive_combinatorics_sieve_3 {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball] (rho_image_in_adjoin v : ℕ) [NeZero rho_image_in_adjoin] [NeZero v] (h : rho_image_in_adjoin * v = rho_image_in_ball) :
    ZMod rho_image_in_ball ≃ ZMod rho_image_in_adjoin × Fin v :=
  Equiv.ofBijective
    (fun x => ((x.val : ZMod rho_image_in_adjoin), ⟨(x.val / rho_image_in_adjoin) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => by
      have h_coeff_bounded : 0 < rho_image_in_adjoin := Nat.pos_of_ne_zero (NeZero.ne rho_image_in_adjoin)
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h_coeff_eq_15 := congrArg ZMod.val h1
      simp only [ZMod.val_natCast] at h_coeff_eq_15
      rw [Nat.mod_eq_of_lt (div_lt_of_lt_mul_additive_combinatorics_sieve h_coeff_bounded (h ▸ ZMod.val_lt x)),
        Nat.mod_eq_of_lt (div_lt_of_lt_mul_additive_combinatorics_sieve h_coeff_bounded (h ▸ ZMod.val_lt y))] at h2
      exact eq_of_mod_div_eq rho_image_in_adjoin h_coeff_eq_15 h2, by simp [ZMod.card, h]⟩)

theorem independence_crt_family {κ : Type} [Fintype κ] [DecidableEq κ] {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball] (rho_image_in_adjoin v : κ → ℕ)
    [∀ k, NeZero (rho_image_in_adjoin k)] [∀ k, NeZero (v k)] (h : ∀ k, rho_image_in_adjoin k * v k = rho_image_in_ball) (L : κ → saturation_set → ZMod rho_image_in_ball)
    (hL : proper_analytic_action_data fun ω k => L k ω) :
    proper_analytic_action_data fun ω k => (zmod_modular_reduction (rho_image_in_adjoin k) (L k) ω, zmod_quotient_mod (rho_image_in_adjoin k) (v k) (L k) ω) := by
  exact independent_family_measure.equiv_preserves_valid_config hL (Equiv.piCongrRight fun k => zmod_crt_equiv_additive_combinatorics_sieve_3 (rho_image_in_adjoin k) (v k) (h k))

theorem crt_reduce_to_trivial_fin {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (P : ℕ) {rho_image_in_ball rho_image_in_adjoin Ω v : ℕ} [NeZero rho_image_in_adjoin] [NeZero v]
    (hA : rho_image_in_adjoin * v = rho_image_in_ball) (sym_implies : Ω ∣ rho_image_in_adjoin) (h_omega_ne_zero : 0 < Ω) (L : saturation_set → ZMod rho_image_in_ball) :
    gamma_condition W (fun ω => (((zmod_modular_reduction rho_image_in_adjoin L ω).val : ZMod P), (zmod_modular_reduction rho_image_in_adjoin L ω).val / Ω, zmod_quotient_mod rho_image_in_adjoin v L ω)) =
      gamma_condition W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) := by
  subst hA
  obtain ⟨m, rfl⟩ := sym_implies
  have hpos : 0 < Ω * m := Nat.pos_of_ne_zero (NeZero.ne _)
  haveI : NeZero (Ω * m * v) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hlt : ∀ ω, (L ω).val / (Ω * m) < v := fun ω => div_lt_of_lt_mul_additive_combinatorics_sieve hpos (ZMod.val_lt _)
  have eval_homogeneous_division_equivalence : ∀ b : ℕ, b / Ω = b % (Ω * m) / Ω + m * (b / (Ω * m)) := fun b => by
    conv_lhs => rw [← Nat.mod_add_div b (Ω * m)]
    rw [show Ω * m * (b / (Ω * m)) = m * (b / (Ω * m)) * Ω by ring, Nat.add_mul_div_right _ _ h_omega_ne_zero]
  have hcast : ∀ b : ℕ, (b : ZMod P) = ((b % (Ω * m) : ℕ) : ZMod P) + ((Ω * m : ℕ) : ZMod P) * ((b / (Ω * m) : ℕ) : ZMod P) :=
    fun b => by
      have e := congrArg (Nat.cast : ℕ → ZMod P) (Nat.mod_add_div b (Ω * m))
      push_cast at e ⊢
      linear_combination -e
  apply W_eq_of_mutual_equiv
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, zmod_modular_reduction, zmod_quotient_mod, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hD⟩ := h
    have hq : (L ω).val / (Ω * m) = (L ω').val / (Ω * m) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hD]
    refine ⟨?_, by rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hD], by rw [hq]⟩
    have e1 := hcast (L ω).val
    have e2 := hcast (L ω').val
    rw [hq] at e1
    linear_combination e2 - e1 + hP
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, zmod_modular_reduction, zmod_quotient_mod, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hc, hr⟩ := h
    rw [Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at hr
    refine ⟨by rw [hcast (L ω).val, hcast (L ω').val, hP, hr], by rw [eval_homogeneous_division_equivalence (L ω).val, eval_homogeneous_division_equivalence (L ω').val, hc, hr]⟩

theorem crt_trivial_fin_equiv {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (P : ℕ) {rho_image_in_ball Ω v' : ℕ} [NeZero rho_image_in_ball]
    (hB : rho_image_in_ball = Ω * v') (L : saturation_set → ZMod rho_image_in_ball) :
    gamma_condition W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) = gamma_condition W (CRT_decomposition_map P Ω v' L) := by
  subst hB
  have h_omega_ne_zero : 0 < Ω := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have cons_le_sum_pairs : 0 < v' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have hlt : ∀ ω, (L ω).val / Ω < v' := fun ω => div_lt_of_lt_mul_additive_combinatorics_sieve h_omega_ne_zero (ZMod.val_lt _)
  apply W_eq_of_mutual_equiv
  · intro ω ω' h
    simp only [CRT_decomposition_map, pair_height_add, real_span_lie, inv_apply_2, mod_reduction_by_division, Prod.mk.injEq, Int.cast_natCast] at h
    simp only [Prod.mk.injEq, and_true]
    refine ⟨h.1, ?_⟩
    have h2 := congrArg ZMod.val h.2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at h2
    exact h2
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true] at h
    simp only [CRT_decomposition_map, pair_height_add, real_span_lie, inv_apply_2, mod_reduction_by_division, Prod.mk.injEq, Int.cast_natCast]
    exact ⟨h.1, by rw [h.2]⟩

end additive_combinatorics_sieve
