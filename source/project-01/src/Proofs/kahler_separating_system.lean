import Proofs.kaehler_det_valuation
set_option autoImplicit false

noncomputable section

namespace ideal_saturation_main_theorems.kahler_separating_system
open Set
open derivation_frame_existence.zeta_theta_valuation_subring hiding dual_basis_structure_galois_valuation_descent implies_loc adjoin_contained_in_valuation_subring
variable {k E ι : Type} [Field k] [Field E] [Algebra k E] {p : ℕ} {A : Subalgebra k E}

def dual_basis_structure_galois_valuation_descent (p : ℕ) (A : Subalgebra k E) (e σ : E) : Prop := ∃ (D : Fin p → Derivation k E E) (z : Fin p → E), (∀ b, (∀ a ∈ A, D b a ∈ A) ∧ D b e / e ∈ A) ∧
  ∀ b i, D b (z i) / z i = if b = i then σ else 0
theorem implies_loc [Finite ι] {γ : ι → E} (hA : A = Algebra.adjoin k (range γ)) (fr : ∀ D : Derivation k E E, (∀ l, D (γ l) = 0) → ∀ w, D w = 0) {τ z : Fin p → E}
    {δ : Fin p → Derivation k E E} (hδ : ∀ a b, δ a (τ b) = if a = b then 1 else 0) (q : PrimeSpectrum A) {n : Fin p → ℕ} {e : E} (e0 : e ≠ 0)
    (hz : ∀ i, z i ∈ left_right_mul q ∧ z i ≠ 0) (sp : ∀ w ∈ left_right_mul q, ∃ c : Fin p → E, (∀ i, c i ∈ left_right_mul q) ∧ KaehlerDifferential.D k E w = ∑ i, c i • KaehlerDifferential.D k E (z i))
    (u₁ : (∏ i, z i ^ n i) / e ∈ left_right_mul q) (sum_problem_instance_parameters : e / ∏ i, z i ^ n i ∈ left_right_mul q) : ∃ σ : A, σ ∉ q.asIdeal ∧ dual_basis_structure_galois_valuation_descent p A e σ := by
  have derivation_expansion : ∀ w ∈ left_right_mul q, ∃ c : Fin p → E, (∀ i, c i ∈ left_right_mul q) ∧ ∀ D : Derivation k E E, D w = ∑ i, c i * D (z i) := fun w m => (sp w m).imp fun c h => ⟨h.1, fun D => by
    simpa only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using congrArg D.liftKaehlerDifferential h.2⟩
  have block_map : ∀ l, γ l ∈ left_right_mul q := fun l => ⟨1, q.2.one_notMem, mul_mem (one_mem A) (hA.ge (Algebra.subset_adjoin ⟨l, rfl⟩))⟩
  obtain ⟨d, hd⟩ := global_map (z := z) hδ fun D o => fr D fun l => let ⟨c, _, h⟩ := derivation_expansion _ (block_map l); by simp [h, o]
  have scalar_mul_filtration_step : ∀ i, ∀ w ∈ left_right_mul q, z i * d i w ∈ left_right_mul q := fun i w m => by
    obtain ⟨c, a, h⟩ := derivation_expansion w m
    simpa [h, hd] using mul_mem (hz i).1 (a i)
  have eval_composed_with_w_is_zero : ∀ i j, z i * d i (z j) / z j = if i = j then 1 else 0 := fun i j => by
    rcases eq_or_ne i j with rfl | o
    · simp [hd, (hz i).2]
    · simp [hd, o, o.symm]
  have r_log_bound : ∀ i, z i * d i e / e ∈ left_right_mul q := fun i => by
    let Q : Submonoid E :=
      { carrier := {w | w ≠ 0 ∧ z i * d i w / w ∈ left_right_mul q}
        one_mem' := ⟨one_ne_zero, by simp⟩
        mul_mem' := fun {x y} a b => ⟨mul_ne_zero a.1 b.1, mem_of_eq_of_mem (by
          rw [(d i).leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ a.1 b.1]
          ring) (show _ ∈ (left_right_mul q : Set E) from add_mem a.2 b.2)⟩ }
    have m : ∏ j, z j ^ n j ∈ Q := prod_mem fun j _ => pow_mem (show z j ∈ Q from ⟨(hz j).2, by
      rw [eval_composed_with_w_is_zero]
      split_ifs
      exacts [one_mem _, zero_mem _]⟩) _
    have t := mul_mem (show e / ∏ j, z j ^ n j ∈ Q from ⟨div_ne_zero e0 m.1, by
      rw [div_eq_mul_inv _ (e / _), inv_div]
      exact mul_mem (scalar_mul_filtration_step i _ sum_problem_instance_parameters) u₁⟩) m
    rw [div_mul_cancel₀ _ m.1] at t
    exact t.2
  obtain ⟨σ, s0, s⟩ := den q (y := fun l : Fin p × Option ι => l.2.elim (z l.1 * d l.1 e / e) fun j => z l.1 * d l.1 (γ j)) fun l => by
    rcases l with ⟨i, _ | j⟩
    exacts [r_log_bound i, scalar_mul_filtration_step i _ (block_map j)]
  refine ⟨σ, s0, fun i => (σ : E) • z i • d i, z, fun i => ⟨fun a m => ?_, mem_of_eq_of_mem (mul_div_assoc _ _ _) (show _ ∈ (A : Set E) from s (i, none))⟩, fun i j => ?_⟩
  · show ((σ : E) • z i • d i) a ∈ A
    generalize hD : (σ : E) • z i • d i = D
    have g : ∀ l, D (γ l) ∈ A := fun l => hD ▸ s (i, some l)
    induction hA.le m using Algebra.adjoin_induction with
    | mem _ t => exact t.choose_spec ▸ g _
    | algebraMap c => exact (D.map_algebraMap c).symm ▸ zero_mem A
    | add x y u v a b => exact (map_add D x y).symm ▸ add_mem (a (hA.ge u)) (b (hA.ge v))
    | mul x y u v a b => exact (D.leibniz x y).symm ▸ add_mem (mul_mem (hA.ge u) (b (hA.ge v))) (mul_mem (hA.ge v) (a (hA.ge u)))
  · refine (mul_div_assoc _ _ _).trans ?_
    show _ * (z i * d i (z j) / z j) = _
    rw [eval_composed_with_w_is_zero, mul_ite, mul_one, mul_zero]
end ideal_saturation_main_theorems.kahler_separating_system
