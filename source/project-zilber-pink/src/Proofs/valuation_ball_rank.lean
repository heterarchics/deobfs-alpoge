module
public import Proofs.graded_localization_algebra
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section

namespace bounded_height_framework.graded_localization_algebra

open MvPolynomial Cardinal

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem product_in_valuation_ball_graded_localization_algebra {y : ι → K} {κ : Type} (s : Finset κ) (u : κ → K) (n : κ → ℕ)
    (hu : ∀ i ∈ s, u i ∈ span_power B y (n i)) : ∏ i ∈ s, u i ∈ span_power B y (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    unfold span_power
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact product_in_valuation_ring_graded_localization_algebra (hu a (Finset.mem_insert_self a s))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem power_in_valuation_ball {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ span_power B y m) (k : ℕ) :
    s ^ k ∈ span_power B y (m * k) := by
  unfold span_power at hs ⊢
  rw [pow_mul]
  exact Submodule.pow_mem_pow _ hs k

theorem trdeg_bound_from_rank_growth [FaithfulSMul B K] {y : ι → K} (hy : ∀ a, y a ≠ 0) {C : ℕ}
    (h : ∀ m, 0 < m → Module.rank B (span_power B y m) ≤ (C * m ^ g : ℕ)) (c : ι) :
    Algebra.trdeg B (p_adic_lift_bound B y c) ≤ g := by
  have hinj := FaithfulSMul.algebraMap_injective B K
  have : Nontrivial B := (algebraMap B K).domain_nontrivial
  have : FaithfulSMul B (p_adic_lift_bound B y c) := by
    refine (faithfulSMul_iff_algebraMap_injective B (p_adic_lift_bound B y c)).2 fun a b hab => hinj ?_
    simpa using congrArg Subtype.val hab
  obtain ⟨κ, x, hx⟩ := exists_isTranscendenceBasis'.{0} B (p_adic_lift_bound B y c)
  rw [← hx.cardinalMk_eq_trdeg]
  by_contra hlt
  rw [not_le] at hlt
  have hle : #(Fin (g + 1)) ≤ #κ := by
    rw [Cardinal.mk_fin, Nat.cast_succ, ← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt hlt
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
  let t : Fin (g + 1) → K := fun i => (x (f i) : K)
  have hti : AlgebraicIndependent B t :=
    (hx.1.comp f f.injective).map' (f := (p_adic_lift_bound B y c).val) Subtype.val_injective
  have hmem : ∀ i, t i ∈ p_adic_lift_bound B y c := fun i => (x (f i)).2
  choose Nf nf_exists using fun i => localization_elem_times_pow_mem_graded hy (hmem i)
  obtain ⟨N, hN1, h_norm_bound_23⟩ : ∃ N, 1 ≤ N ∧ ∀ i, t i * y c ^ N ∈ span_power B y N :=
    ⟨1 + ∑ i, Nf i, le_add_right le_rfl, fun i => nf_exists i _
      (le_add_left (Finset.single_le_sum (fun j _ => Nat.zero_le (Nf j)) (Finset.mem_univ i)))⟩
  obtain ⟨A, hA⟩ : ∃ A, A = C * (N * (g + 1)) ^ g := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = A + 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = N * (g + 1) * d := ⟨_, rfl⟩
  have m_pos_x : 0 < M := by
    rw [hM]
    exact Nat.mul_pos (Nat.mul_pos hN1 (Nat.succ_pos g)) (by omega)
  let φ : (Fin (g + 1) → Fin d) → Fin (g + 1) →₀ ℕ :=
    fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  have hφ : Function.Injective φ := by
    intro e e' he
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have complex_sign_to_zmod2 : ∀ e, aeval t (monomial (φ e) (1 : B)) = ∏ i, t i ^ (e i : ℕ) := by
    intro e
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  have h_finite_set_3 : ∀ e, aeval t (monomial (φ e) (1 : B)) * y c ^ M ∈ span_power B y M := by
    intro e
    have hS : N * ∑ i, (e i : ℕ) ≤ M := by
      rw [hM, mul_assoc]
      refine Nat.mul_le_mul_left N ?_
      calc ∑ i, (e i : ℕ) ≤ ∑ _i : Fin (g + 1), d := Finset.sum_le_sum fun i _ => (e i).isLt.le
        _ = (g + 1) * d := by simp
    have H_product_rule : ∏ i, (t i * y c ^ N) ^ (e i : ℕ) ∈ span_power B y (N * ∑ i, (e i : ℕ)) := by
      rw [Finset.mul_sum]
      exact product_in_valuation_ball_graded_localization_algebra _ _ _ fun i _ => power_in_valuation_ball (h_norm_bound_23 i) _
    have heq : aeval t (monomial (φ e) (1 : B)) * y c ^ M =
        (∏ i, (t i * y c ^ N) ^ (e i : ℕ)) * y c ^ (M - N * ∑ i, (e i : ℕ)) := by
      rw [complex_sign_to_zmod2]
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        ← Finset.mul_sum, mul_assoc, ← pow_add, Nat.add_sub_cancel' hS]
    rw [heq]
    have := product_in_valuation_ring_graded_localization_algebra H_product_rule (power_in_valuation_ring (B := B) y c (M - N * ∑ i, (e i : ℕ)))
    rwa [Nat.add_sub_cancel' hS] at this
  have hli : LinearIndependent B fun e => aeval t (monomial (φ e) (1 : B)) * y c ^ M := by
    have h1 : LinearIndependent B fun e => (monomial (φ e) (1 : B) : MvPolynomial (Fin (g + 1)) B) := by
      have := (basisMonomials (Fin (g + 1)) B).linearIndependent.comp φ hφ
      rwa [coe_basisMonomials] at this
    have existence_of_differentiable_determinant_function : LinearMap.ker ((LinearMap.mulRight B (y c ^ M)).comp (aeval t).toLinearMap) = ⊥ := by
      refine LinearMap.ker_eq_bot.2 fun p q hpq => hti ?_
      exact mul_right_cancel₀ (pow_ne_zero M (hy c)) hpq
    exact h1.map' _ existence_of_differentiable_determinant_function
  let w : (Fin (g + 1) → Fin d) → span_power B y M := fun e => ⟨_, h_finite_set_3 e⟩
  have hw : LinearIndependent B w := LinearIndependent.of_comp (span_power B y M).subtype hli
  have hcard := hw.cardinal_le_rank.trans (h M m_pos_x)
  rw [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_le] at hcard
  have h2 : C * M ^ g = A * d ^ g := by
    rw [hM, hA, mul_pow]
    ring
  have h3 : d ^ (g + 1) = A * d ^ g + d ^ g := by
    rw [pow_succ, hd]
    ring
  have h4 : 0 < d ^ g := Nat.pow_pos (by omega)
  rw [h2, h3] at hcard
  omega

end bounded_height_framework.graded_localization_algebra
