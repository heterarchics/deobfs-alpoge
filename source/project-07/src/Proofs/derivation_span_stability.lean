module
public import Proofs.commuting_derivations_height
public import Proofs.iterated_derivation_annihilator

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance

open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance (product_eval jacobian_nonsingular)
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.jacobian_nonsingular (iterated_derivation_map_def iterated_derivation_cons_decomposition)
open Fintype (card)

variable {K : Type} [Field K] [CharZero K] {r : ℕ} {τ : Type}

private def deriv_span_submodule (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Submodule K (τ → K) :=
  Submodule.span K (iterated_derivation_map_def v x '' {p | p.1 < j})

private def deriv_stability_prop (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Prop :=
  ∀ a : Fin j → Fin r, iterated_derivation_map_def v x ⟨j, a⟩ ∈ deriv_span_submodule v x j

private theorem deriv_image_in_span (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (p : Σ m, Fin m → Fin r) (hp : p.1 < j) : iterated_derivation_map_def v x p ∈ deriv_span_submodule v x j :=
  Submodule.subset_span ⟨p, hp, rfl⟩

private theorem deriv_span_monotone (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ} (h : j ≤ k) :
    deriv_span_submodule v x j ≤ deriv_span_submodule v x k :=
  Submodule.span_mono (Set.image_mono fun _ hp => lt_of_lt_of_le hp h)

private theorem deriv_apply_increases_level (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (b : Fin r) {y : τ → K} (hy : y ∈ deriv_span_submodule v x j) :
    (fun l => v b (y l)) ∈ deriv_span_submodule v x (j + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨m, a⟩, hm, rfl⟩ := hy
    have hm' : m < j := hm
    have height_bound_bilinear : (fun l => v b (iterated_derivation_map_def v x ⟨m, a⟩ l)) = iterated_derivation_map_def v x ⟨m + 1, Fin.cons b a⟩ := by
      funext l
      simp only [iterated_derivation_map_def, iterated_derivation_cons_decomposition]
    rw [height_bound_bilinear]
    exact deriv_image_in_span v x _ (show m + 1 < j + 1 by omega)
  | zero =>
    convert (deriv_span_submodule v x (j + 1)).zero_mem using 1
    funext l
    simp
  | add y z _ _ hy hz =>
    have hsum : (fun l => v b ((y + z) l)) = (fun l => v b (y l)) + fun l => v b (z l) := by
      funext l
      simp
    rw [hsum]
    exact add_mem hy hz
  | smul k y hy' hy =>
    have H_product_rule : (fun l => v b ((k • y) l)) = k • (fun l => v b (y l)) + v b k • y := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Pi.add_apply]
      ring
    rw [H_product_rule]
    exact add_mem (Submodule.smul_mem _ _ hy)
      (Submodule.smul_mem _ _ (deriv_span_monotone v x (Nat.le_succ j) hy'))

private theorem deriv_stability_succ (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : deriv_stability_prop v x j) : deriv_stability_prop v x (j + 1) := by
  intro a
  have height_bound_bilinear : iterated_derivation_map_def v x ⟨j + 1, a⟩ = fun l => v (a 0) (iterated_derivation_map_def v x ⟨j, Fin.tail a⟩ l) := by
    funext l
    conv_lhs => rw [← Fin.cons_self_tail a]
    simp only [iterated_derivation_map_def, iterated_derivation_cons_decomposition]
  rw [height_bound_bilinear]
  exact deriv_apply_increases_level v x (a 0) (h _)

private theorem deriv_stability_le (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ}
    (h : deriv_stability_prop v x j) (hjk : j ≤ k) : deriv_stability_prop v x k := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact deriv_stability_succ v x ih

private theorem deriv_stability_implies_span_equality (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : deriv_stability_prop v x j) : deriv_span_submodule v x (j + 1) ≤ deriv_span_submodule v x j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨m, a⟩, hm, rfl⟩
  have hm' : m < j + 1 := hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
  · exact deriv_image_in_span v x _ hlt
  · exact h a

private theorem deriv_stability_implies_top (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (iterated_derivation_map_def v x)) = ⊤) {j : ℕ} (h : deriv_stability_prop v x j) :
    deriv_span_submodule v x j = ⊤ := by
  have hle : ∀ k, j ≤ k → deriv_span_submodule v x k ≤ deriv_span_submodule v x j := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih => exact (deriv_stability_implies_span_equality v x (deriv_stability_le v x h hjk)).trans ih
  refine eq_top_iff.mpr ?_
  rw [← htop]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact hle (max j (p.1 + 1)) (le_max_left _ _)
    (deriv_image_in_span v x p (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))

private theorem deriv_span_dim_bound [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (iterated_derivation_map_def v x)) = ⊤) (j : ℕ) :
    deriv_span_submodule v x j = ⊤ ∨ j ≤ Module.finrank K (deriv_span_submodule v x j) := by
  induction j with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ j ih =>
    by_cases hs : deriv_stability_prop v x j
    · left
      have hmono := deriv_span_monotone v x (Nat.le_succ j)
      rw [deriv_stability_implies_top v x htop hs] at hmono
      exact top_le_iff.mp hmono
    · right
      obtain ⟨a, ha⟩ := not_forall.mp hs
      have hlt : deriv_span_submodule v x j < deriv_span_submodule v x (j + 1) := by
        refine lt_of_le_of_ne (deriv_span_monotone v x (Nat.le_succ j)) fun heq => ha ?_
        rw [heq]
        exact deriv_image_in_span v x ⟨j, a⟩ (Nat.lt_succ_self j)
      rcases ih with h | h
      · exact (ha (by rw [h]; exact Submodule.mem_top)).elim
      · have := Submodule.finrank_lt_finrank_of_lt hlt
        omega

private theorem deriv_span_top_at_card [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (iterated_derivation_map_def v x)) = ⊤) : deriv_span_submodule v x (card τ) = ⊤ := by
  rcases deriv_span_dim_bound v x htop (card τ) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have hle := Submodule.finrank_le (deriv_span_submodule v x (card τ))
    rw [Module.finrank_fintype_fun_eq_card] at hle ⊢
    omega

theorem main_result_instance_derivation_lift_properties : jacobian_nonsingular_implies_nonvanishing_minor_derivation_lift_properties := by
  intro hW K _ _ r τ _ _ v x hx
  obtain ⟨m₀, a₀, det_bound_divisibility⟩ := hW K r τ v x hx
  have htop : Submodule.span K (Set.range (iterated_derivation_map_def v x)) = ⊤ := by
    have hli : LinearIndependent K fun b => iterated_derivation_map_def v x ⟨m₀ b, a₀ b⟩ :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det_bound_divisibility))
    have h1 := hli.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm
    refine top_le_iff.mp ?_
    rw [← h1]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun b => ⟨_, rfl⟩)
  obtain ⟨s, hs, h_deformation, hli⟩ := exists_linearIndependent K (iterated_derivation_map_def v x '' {p | p.1 < card τ})
  have h_in_ideal_prod : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → τ → K)) := by
    rw [Subtype.range_coe, h_deformation]
    exact (deriv_span_top_at_card v x htop).ge
  let e : τ ≃ s := (Pi.basisFun K τ).indexEquiv (Module.Basis.mk hli h_in_ideal_prod)
  have hmem : ∀ b, ∃ p : Σ m, Fin m → Fin r, p.1 < card τ ∧ iterated_derivation_map_def v x p = (e b : τ → K) :=
    fun b => hs (e b).2
  choose p hp hpe using hmem
  refine ⟨fun b => (p b).1, fun b => (p b).2, hp, ?_⟩
  have hM : (Matrix.of fun b l => product_eval (v ∘ (p b).2) (x l)) = Matrix.of fun b => (e b : τ → K) := by
    ext b l
    exact congrFun (hpe b) l
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
