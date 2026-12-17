module

public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

private theorem lift_succ_le {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have fiber_product_construction : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.1.2 b))
  exact (Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num : 1 ≤ 99) b).trans (hG.2 b)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P)
    (hg : g ≤ g') : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem one_is_approximable_at_every_degree {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  simp [bounded_height_number_field_structure, Nat.one_le_two_pow]

private theorem degree_bound_coeff_option {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : bounded_height_number_field_structure g P) (k : ℕ) : bounded_height_number_field_structure g ((optionEquivLeft ℤ σ P).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ P k).trans hP.1, le_trans ?_ hP.2⟩
  set c := (optionEquivLeft ℤ σ P).coeff k with hc
  have hinj : Set.InjOn (fun d : σ →₀ ℕ => d.optionElim k) c.support :=
    fun a _ b _ hab => by simpa [Finsupp.some_optionElim] using congrArg Finsupp.some hab
  calc ∑ d ∈ c.support, (c.coeff d).natAbs
      = ∑ b ∈ c.support.image fun d => d.optionElim k, (P.coeff b).natAbs := by
        rw [Finset.sum_image hinj]
        simp [c, optionEquivLeft_coeff_coeff]
    _ ≤ ∑ b ∈ P.support, (P.coeff b).natAbs := by
        refine Finset.sum_le_sum_of_subset fun b hb => ?_
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hb
        simpa [c, optionEquivLeft_coeff_coeff] using hd

private theorem aeval_optionEquivLeft_eval2 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem main_result_55 : lift_preserves_prop_l_bounded_complexity_framework_2 := by
  intro G G' hG hR E g ι w T h h_w_mem_t hw hh hx
  obtain ⟨P, hP0, hPb, hPx⟩ :=
    (hR E g ι).1 w (aeval w h) hw ⟨h, 1, hh, one_is_approximable_at_every_degree g, by simp, by simp⟩
  set p := optionEquivLeft ℤ E.τ P with min_fac_def
  have hp : p ≠ 0 := by simpa [p] using hP0
  obtain ⟨m, hm⟩ : ∃ m, m = p.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hpq⟩ : Polynomial.X ^ m ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have zero_character_bounded_denominator : q.coeff 0 = p.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hpq]
    simp [Polynomial.coeff_X_pow_mul']
  refine ⟨q.coeff 0, zero_character_bounded_denominator ▸ mt Polynomial.trailingCoeff_eq_zero.1 hp,
    poly_degree_monotone_algebraic_independence_bounding (zero_character_bounded_denominator ▸ degree_bound_coeff_option hPb _) (lift_succ_le hG g), ?_⟩
  intro F _ w' hw' hh'
  have key : ∀ {A : Type} [CommRing A] (v : ι → A),
      aeval v (q.eval₂ (rename T).toRingHom h) = q.eval₂ (aeval (v ∘ T)).toRingHom (aeval v h) := by
    intro A _ v
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    congr 1
    exact ringHom_ext (fun r => by simp) fun i => by simp
  have hf : aeval w (q.eval₂ (rename T).toRingHom h) = 0 := by
    have hrel := aeval_optionEquivLeft_eval2 (aeval w h) E.y P
    rw [hPx, ← min_fac_def, hpq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hrel
    rw [key, h_w_mem_t]
    exact (mul_eq_zero.1 hrel.symm).resolve_left (pow_ne_zero _ hx)
  have h0 := key w'
  rw [hw' _ hf, hh', Polynomial.eval₂_at_zero] at h0
  exact h0.symm

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
