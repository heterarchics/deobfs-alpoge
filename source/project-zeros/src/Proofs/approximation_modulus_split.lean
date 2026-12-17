module

public import Proofs.sieve_weighted_measure
public import Proofs.zmod_encode_decode
public import Proofs.measure_convolution_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.modulus_approximation_decomposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem density_selection_theorem {Γ : Type} [Fintype Γ] {q d s : ℕ} [NeZero q] [NeZero d] [NeZero s] (h_q_in_omega_set : d ≤ q)
    (hs : s = q / d) {B : product_finite_type → Γ} {X : product_finite_type → ZMod q} (hBX : uniform_random_variable (shifted_pair B X)) :
    ∃ X' : product_finite_type → ZMod (d * s), uniform_random_variable (shifted_pair B X') ∧ probability_x (fun o => lift_vec_to_O X o ≠ lift_vec_to_O X' o) ≤ (d : ℝ) / q := by
  classical
  have h_sq_le_mq_bound : d * s ≤ q := by rw [hs]; exact Nat.mul_div_le q d
  have lin_diff_eq : q - d * s ≤ d := by
    rw [hs]
    have h1 := Nat.div_add_mod q d
    have h2 := Nat.mod_lt q (Nat.pos_of_ne_zero (NeZero.ne d))
    have h3 : d * (q / d) ≤ q := Nat.mul_div_le q d
    omega
  let φ : ZMod q × ZMod (d * s) → ZMod (d * s) × ZMod q := fun p =>
    if p.1.val < d * s then (((p.1.val : ℕ) : ZMod (d * s)), ((p.2.val : ℕ) : ZMod q)) else (p.2, p.1)
  have hinj : Function.Injective φ := by
    rintro ⟨x1, e1⟩ ⟨c0_prime_bound, e2⟩ h
    have he1 : e1.val < q := lt_of_lt_of_le (ZMod.val_lt e1) h_sq_le_mq_bound
    have e2_intertwining : e2.val < q := lt_of_lt_of_le (ZMod.val_lt e2) h_sq_le_mq_bound
    simp only [φ] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      have ha' := congrArg ZMod.val ha
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at ha'
      rw [ZMod.val_natCast_of_lt he1, ZMod.val_natCast_of_lt e2_intertwining] at hb'
      exact Prod.ext (ZMod.val_injective q ha') (ZMod.val_injective _ hb')
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt he1] at hb'
      have := ZMod.val_lt e1
      omega
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt e2_intertwining] at hb'
      have := ZMod.val_lt e2
      omega
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext hb ha
  have hcard : Fintype.card (ZMod q × ZMod (d * s)) = Fintype.card (ZMod (d * s) × ZMod q) := by
    simp only [Fintype.card_prod, ZMod.card, mul_comm]
  let alg_equiv_of_bijective := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩)
  obtain ⟨E, hE, h_eisenstein_data⟩ := exists_independent_rename (ZMod (d * s)) (Z := shifted_pair B X) hBX.1
  have h_cubic : uniform_random_variable (shifted_pair (shifted_pair B X) E) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hBX, hE, h_eisenstein_data.symm⟩
  let Ψ : (Γ × ZMod q) × ZMod (d * s) ≃ (Γ × ZMod (d * s)) × ZMod q :=
    ((Equiv.prodAssoc Γ (ZMod q) (ZMod (d * s))).trans (Equiv.prodCongr (Equiv.refl Γ) alg_equiv_of_bijective)).trans
      (Equiv.prodAssoc Γ (ZMod (d * s)) (ZMod q)).symm
  have hΨ := indep_equiv_map h_cubic Ψ
  refine ⟨fun o => (φ (X o, E o)).1, ?_, ?_⟩
  · have h2 : uniform_random_variable (shifted_pair (shifted_pair B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) := by
      have heq : (shifted_pair (shifted_pair B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) =
          fun ω => Ψ (shifted_pair (shifted_pair B X) E ω) := by
        funext ω
        first | rfl | simp [pair, Ψ, alg_equiv_of_bijective]
      rw [heq]; exact hΨ
    exact indep_fst h2
  · have himp : ∀ o, lift_vec_to_O X o ≠ lift_vec_to_O (fun o => (φ (X o, E o)).1) o → d * s ≤ (X o).val := by
      intro o h
      by_contra hlt
      push_neg at hlt
      apply h
      simp only [lift_vec_to_O, φ, if_pos hlt]
      rw [ZMod.val_natCast_of_lt hlt]
    refine le_trans (additive_combinatorics_sieve.monotone_additive_combinatorics_sieve_4 himp) ?_
    have h_det_unit := pair_independent_snd hBX
    have hc := additive_combinatorics_sieve.zmod_encode_decode.outer_measure_fintype_bound h_det_unit (fun x : ZMod q => d * s ≤ x.val) d (by
      intro _
      calc (Finset.univ.filter fun x : ZMod q => d * s ≤ x.val).card
          ≤ (Finset.Ico (d * s) q).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_)
              (fun b _ b' _ h => ZMod.val_injective q h)
            have hb' := (Finset.mem_filter.1 hb).2
            have hlt := ZMod.val_lt b
            simp only [Finset.coe_Ico, Set.mem_Ico]
            omega
        _ = q - d * s := Nat.card_Ico _ _
        _ ≤ d := lin_diff_eq)
    rwa [ZMod.card] at hc

end spectral_character_approximation.jacobian_chart_compatibility_lifting.modulus_approximation_decomposition
