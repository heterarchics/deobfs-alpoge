import Proofs.submodule_rank_pair_property
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.norm_span_representation_bounds

open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)

theorem le_a_mul_sInf_of_le_a_mul {x a : ℝ≥0} {S : Set ℝ≥0} (hS : S.Nonempty) (h : ∀ s ∈ S, x ≤ a * s) :
    x ≤ a * sInf S := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨s, hs⟩ := hS
    simpa using h s hs
  · have ha' : 0 < a := pos_iff_ne_zero.mpr ha
    rw [mul_comm, ← div_le_iff₀ ha']
    exact le_csInf hS fun s hs => (div_le_iff₀ ha').mpr (by rw [mul_comm]; exact h s hs)

theorem span_member_has_finite_representation {A : Set V} {v : V} (frame_derivative_formula : v ∈ Submodule.span Ω A) :
    {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V), (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧
      v = ∑ i, c i • q i}.Nonempty := by
  obtain ⟨n, c, q, h⟩ := Submodule.mem_span_set'.mp frame_derivative_formula
  exact ⟨Finset.univ.sup fun i => b (c i), n, c, fun i => q i, fun i => (q i).2,
    fun i => Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i), h.symm⟩

theorem norm_le_bound_from_representation {A : Set V} {v : V} {s : ℝ≥0} {n : ℕ} (c : Fin n → Ω) (q : Fin n → V)
    (hq : ∀ i, q i ∈ A) (hc : ∀ i, b (c i) ≤ s) (frame_derivative_formula : v = ∑ i, c i • q i) : norm_closure b A v ≤ s :=
  csInf_le (OrderBot.bddBelow _) ⟨n, c, q, hq, hc, frame_derivative_formula⟩

theorem norm_le_a_mul_norm_from_all_reps {A : Set V} {v : V} (frame_derivative_formula : v ∈ Submodule.span Ω A) {x a : ℝ≥0}
    (h : ∀ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V) (s : ℝ≥0), (∀ i, q i ∈ A) → (∀ i, b (c i) ≤ s) →
      v = ∑ i, c i • q i → x ≤ a * s) :
    x ≤ a * norm_closure b A v :=
  le_a_mul_sInf_of_le_a_mul (span_member_has_finite_representation b frame_derivative_formula) fun _ ⟨n, c, q, hq, hc, hs⟩ => h n c q _ hq hc hs

theorem norm_sum_le_sup {r : ℕ} {e : Fin r → V} {ν : V → ℝ≥0} (h : orthogonal_basis b ν e) {n : ℕ} (c : Fin n → Ω)
    (w : Fin n → V) (hw : ∀ i, w i ∈ Submodule.span Ω (Set.range e)) {s s' : ℝ≥0}
    (hc : ∀ i, b (c i) ≤ s') (hν : ∀ i, ν (w i) ≤ s) : ν (∑ i, c i • w i) ≤ s' * s := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [h.witt_map_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have hmem : ∑ j ∈ t, c j • w j ∈ Submodule.span Ω (Set.range e) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hw j)
    refine (h.c_plus_8_le_C (Submodule.smul_mem _ _ (hw i)) hmem).trans (max_le ?_ ih)
    rw [h.smul _ (hw i)]
    exact mul_le_mul' (hc i) (hν i)

end bounded_height_framework.reduced_basis_valuation.Pair.norm_span_representation_bounds

namespace bounded_height_framework.reduced_basis_valuation.Pair

open scoped NNReal
open norm_span_representation_bounds

theorem main_result_46 : order_prop_single := by
  intro Ω V V' V'' _ _ _ _ _ _ _ b A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν W' f s h_intro_var_32 hA v frame_derivative_formula
    obtain ⟨r, e, rfl, h_witness_3⟩ := h_intro_var_32
    refine norm_le_a_mul_norm_from_all_reps b frame_derivative_formula fun n c q s' hq hc hrep => ?_
    subst hrep
    simp only [map_sum, map_smul]
    rw [mul_comm]
    exact norm_sum_le_sup b h_witness_3 c (fun i => f (q i)) (fun i => (hA _ (hq i)).1) hc fun i => (hA _ (hq i)).2
  · intro r e hli h_result_31 hypothesis_name a
    choose d hd h_q_in_omega_set using hypothesis_name
    apply le_antisymm
    · exact norm_le_bound_from_representation b a e h_result_31 (fun i => Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)) rfl
    · have h_deformation : ∑ i, a i • e i ∈ Submodule.span Ω A :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (h_result_31 i))
      refine (norm_le_a_mul_norm_from_all_reps b h_deformation (a := 1) fun n c q s hq hc hrep => ?_).trans_eq (one_mul _)
      rw [one_mul]
      refine Finset.sup_le fun i _ => ?_
      have hx : ∑ i, (∑ j, c j * d (q j) (hq j) i) • e i = ∑ j, c j • q j := by
        conv_rhs => rw [Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (h_q_in_omega_set (q j) (hq j))]
        simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
        exact Finset.sum_comm
      have h0 := Fintype.linearIndependent_iff.mp hli (fun i => a i - ∑ j, c j * d (q j) (hq j) i)
        (by simp only [sub_smul, Finset.sum_sub_distrib, hx, hrep, sub_self]) i
      rw [sub_eq_zero.mp h0]
      refine Valuation.map_sum_le b fun j _ => ?_
      rw [map_mul, ← mul_one s]
      exact mul_le_mul' (hc j) (hd (q j) (hq j) i)
  · intro A₁ hA₁ v frame_derivative_formula
    refine csInf_le_csInf (OrderBot.bddBelow _) (span_member_has_finite_representation b frame_derivative_formula) ?_
    rintro s ⟨n, c, q, hq, hc, h⟩
    exact ⟨n, c, q, fun i => hA₁ (hq i), hc, h⟩
  · intro A' A'' f hf v frame_derivative_formula v' hv'
    rw [mul_comm]
    refine norm_le_a_mul_norm_from_all_reps b frame_derivative_formula fun n c q s hq hc hrep => ?_
    rw [mul_comm]
    refine norm_le_a_mul_norm_from_all_reps b hv' fun m c' q' s' hq' hc' eventually_nhdd => ?_
    subst hrep eventually_nhdd
    have hsum : f (∑ i, c i • q i) (∑ j, c' j • q' j) =
        ∑ p : Fin n × Fin m, (c p.1 * c' p.2) • f (q p.1) (q' p.2) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
        mul_smul, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    refine norm_le_bound_from_representation b (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => f (q (finProdFinEquiv.symm k).1) (q' (finProdFinEquiv.symm k).2))
      (fun k => hf _ (hq _) _ (hq' _)) (fun k => ?_) ?_
    · rw [map_mul]
      exact mul_le_mul' (hc _) (hc' _)
    · rw [hsum]
      exact (Equiv.sum_comp finProdFinEquiv.symm
        (fun p : Fin n × Fin m => (c p.1 * c' p.2) • f (q p.1) (q' p.2))).symm

end bounded_height_framework.reduced_basis_valuation.Pair
