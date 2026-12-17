import Proofs.valuation_covering_conditions

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.diophantine_approx_bound.W
open Set transcendence_main_conjectures.W

section base
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem integral_element_in_valuation_subring_diophantine_approximation_bound_2 (O : ValuationSubring K) (o : reduction_valuation_roth.Over k O) {x : K} (h : IsIntegral k x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap k K).codRestrict O o) (RingHom.id K) rfl)
  exact y.2

theorem valuation_is_trivial_on_algebraic_extension [Algebra.IsAlgebraic k K] (O : ValuationSubring K) (o : reduction_valuation_roth.Over k O) {x : K} (z : x ≠ 0) :
    O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, integral_element_in_valuation_subring_diophantine_approximation_bound_2 O o (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩).1
    (.of_mul_eq_one ⟨_, integral_element_in_valuation_subring_diophantine_approximation_bound_2 O o (Algebra.IsAlgebraic.isAlgebraic x⁻¹).isIntegral⟩ (Subtype.ext (mul_inv_cancel₀ z)))

theorem empty_transcendence_basis_implies_algebraic {z : Fin 0 → K} (tb : IsTranscendenceBasis k z) : Algebra.IsAlgebraic k K := by
  first
  | exact tb.isEmpty_iff_isAlgebraic.1 inferInstance
  | exact tb.h_instance_3.2 inferInstance
  | exact ⟨fun x => by
      by_contra hx
      have i : AlgebraicIndependent k ((↑) : ({x} : Set K) → K) := algebraicIndependent_unique_type_iff.2 (by simpa using hx)
      have := tb.2 {x} i (by simp)
      simp at this⟩

theorem height_one_le_diophantine_approximation_bound_2 {ι : Type} [Fintype ι] (z : ι → K) (O : ValuationSubring K) : 1 ≤ derivation_approximation_framework.ht z O := by
  unfold derivation_approximation_framework.ht
  exact le_max_left _ _

theorem approximation_bound_monotone_diophantine_approximation_bound_2 {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {x : κ → K} {c c' : ℕ} (h : hensel_lift_main k z c x) (e : c ≤ c') :
    hensel_lift_main k z c' x := by
  unfold hensel_lift_main at h ⊢
  obtain ⟨φ, phi_is_nonzero, hφ⟩ := h
  exact ⟨φ, phi_is_nonzero, fun O o => (hφ O o).trans (by
    first
    | exact pow_le_pow_right' (height_one_le_diophantine_approximation_bound_2 z O) e
    | exact pow_le_pow_right_of_le_one' (height_one_le_diophantine_approximation_bound_2 z O) e
    | exact (pow_le_pow_iff_right_of_lt_one₀ (height_one_le_diophantine_approximation_bound_2 z O) e))⟩
end base

theorem diophantine_bound_monotone {n s B B' : ℕ} (h : vanishing_ideal_cone_geometry n s B) (e : B ≤ B') : vanishing_ideal_cone_geometry n s B' := by
  unfold vanishing_ideal_cone_geometry derivation_approximation_framework.uniform_bound_alg_closed at h ⊢
  intro k K _ _ _ _ z θ T d
  obtain ⟨Ξ, c, m, v⟩ := h k K z θ T d
  exact ⟨Ξ, c.trans e, fun ξ hξ => approximation_bound_monotone_diophantine_approximation_bound_2 (m ξ hξ) e, v⟩

theorem diophantine_trivial_when_s_lt_n {n s B : ℕ} (e : s < n) : vanishing_ideal_cone_geometry n s B := by
  unfold vanishing_ideal_cone_geometry derivation_approximation_framework.uniform_bound_alg_closed
  intro k K _ _ _ _ z θ T d
  obtain ⟨hn, -⟩ := d
  omega

theorem diophantine_base_case {s B : ℕ} (b : 1 ≤ B) : vanishing_ideal_cone_geometry 0 s B := by
  unfold vanishing_ideal_cone_geometry derivation_approximation_framework.uniform_bound_alg_closed
  intro k K _ _ _ _ z θ T d
  obtain ⟨-, tb, top, -, -, valuation_subring_integral, -⟩ := d
  haveI := empty_transcendence_basis_implies_algebraic tb
  refine ⟨{1}, by rw [Finset.card_singleton]; exact b, fun ξ hξ => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hξ
    subst hξ
    unfold hensel_lift_main
    refine ⟨1, one_ne_zero, fun O o => ?_⟩
    have h1 : derivation_approximation_framework.ht ![(1 : K)] O ≤ 1 := by
      unfold derivation_approximation_framework.ht reduction_valuation_roth.value_group_of_family
      exact max_le le_rfl (Finset.sup_le fun i _ => by fin_cases i; simp)
    rw [map_one, one_mul]
    refine h1.trans ?_
    first
    | exact one_le_pow_of_one_le' (height_one_le_diophantine_approximation_bound_2 z O) B
    | exact one_le_pow' (height_one_le_diophantine_approximation_bound_2 z O)
    | exact (pow_zero (derivation_approximation_framework.ht z O)).symm.trans_le (pow_le_pow_right' (height_one_le_diophantine_approximation_bound_2 z O) (Nat.zero_le B))
  · intro O o
    have fg : (⊤ : IntermediateField k K).FG := by
      unfold IntermediateField.FG
      refine ⟨{θ}, ?_⟩
      rw [Finset.coe_singleton, ← top]
      simp
    refine ⟨{1}, 1, z, subset_rfl, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact O.one_mem, ?_⟩
    refine ⟨⟨Finset.mem_singleton_self 1, one_ne_zero, fun i => i.elim0⟩, fun O' o' _ _ τ hτ => ?_,
      ⟨fun i => i.elim0, ⟨fg, tb, fun a => a.elim0⟩, fun i => i.elim0⟩⟩
    rcases hτ with hτ | ⟨i, -⟩
    · exact valuation_is_trivial_on_algebraic_extension O' o' fun h0 => valuation_subring_integral (by subst h0; exact Finset.mem_coe.1 hτ)
    · exact i.elim0

theorem diophantine_main_bound (complexity_bound_axioms_assembly : inductive_bound_step) : ∀ n s, vanishing_ideal_cone_geometry n s (iterated_ack 6 (5 * n + 1) s) := by
  intro n
  induction n with
  | zero => intro s; exact diophantine_base_case (bounded_by_m.le_of_le_default (k := 6) (j := 0) (x := s) (a := 1))
  | succ n ih =>
    intro s
    refine diophantine_bound_monotone (complexity_bound_axioms_assembly n s _ (ih _)) ?_
    have hf : bounded_by_m 6 3 s ((s + 2) ^ (s + 2) ^ 9) := .pow (.step_succ .le_of_le_R) (.pow (.step_succ .le_of_le_R) .le_of_le_default)
    have hE : bounded_by_m 6 (5 * n + 1 + 3) s (iterated_ack 6 (5 * n + 1) ((s + 2) ^ (s + 2) ^ 9)) := bounded_by_m.ack_le_add_iter le_rfl hf
    have hs := bounded_by_m.add hE (hf.mono (by omega))
    exact (pow_two _).trans_le ((bounded_by_m.mul hs hs).mono (by omega))

end transcendence_main_conjectures.diophantine_approx_bound.W
