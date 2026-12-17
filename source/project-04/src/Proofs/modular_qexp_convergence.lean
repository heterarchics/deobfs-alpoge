module
public import Proofs.qexp_companion_eisenstein

@[expose] public section
namespace valuation_height_bounds_4

open UpperHalfPlane

variable {N : ℕ} {I J : AddSubgroup ℂ} {f g : ℍ → ℂ}

private theorem qexp_weakly_holomorphic.coeff_sequence_shift {A : ℕ} {β : ℕ → ℂ} (h : qexp_weakly_holomorphic N A f β) (k : ℕ) :
    qexp_weakly_holomorphic N (A + k) f fun n => if k ≤ n then β (n - k) else 0 := by
  refine ⟨h.1, fun τ => ?_⟩
  rw [← hasSum_nat_add_iff' k]
  have hz : ∑ i ∈ Finset.range k,
      (if k ≤ i then β (i - k) else 0) * Function.Periodic.qParam N τ ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hz, sub_zero]
  have := (h.2 τ).mul_left (Function.Periodic.qParam N τ ^ k)
  convert this using 1
  · funext n
    simp only [le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel]
    ring
  · ring

private theorem qexp_convergent_in_add_subgroup.exists_elem_val_eq_neg_gauge {A' : ℕ} (hf : qexp_convergent_in_add_subgroup N I f) :
    ∃ (A : ℕ) (β : ℕ → ℂ), A' ≤ A ∧ (∀ n, β n ∈ I) ∧ qexp_weakly_holomorphic N A f β := by
  obtain ⟨A, β, hβ, h⟩ := hf
  refine ⟨A + A', _, Nat.le_add_left _ _, fun n => ?_, h.coeff_sequence_shift A'⟩
  split_ifs
  · exact hβ _
  · exact I.zero_mem


theorem qexp_convergent_in_add_subgroup.const {c : ℂ} (hc : c ∈ I) : qexp_convergent_in_add_subgroup N I fun _ => c := by
  refine ⟨0, fun n => if n = 0 then c else 0, fun n => ?_, mdifferentiable_const, fun τ => ?_⟩
  · dsimp only
    split_ifs
    · exact hc
    · exact I.zero_mem
  · convert hasSum_ite_eq 0 c using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · simp

theorem qexp_convergent_in_add_subgroup.add (hf : qexp_convergent_in_add_subgroup N I f) (hg : qexp_convergent_in_add_subgroup N I g) :
    qexp_convergent_in_add_subgroup N I fun τ => f τ + g τ := by
  obtain ⟨A, β, hβ, h⟩ := hf
  obtain ⟨B, γ, hAB, hγ, h'⟩ := hg.exists_elem_val_eq_neg_gauge (A' := A)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAB
  have h₁ := h.coeff_sequence_shift k
  refine ⟨A + k, fun n => (if k ≤ n then β (n - k) else 0) + γ n, fun n => I.add_mem ?_ (hγ n),
    h₁.1.add h'.1, fun τ => ?_⟩
  · split_ifs
    · exact hβ _
    · exact I.zero_mem
  · convert (h₁.2 τ).add (h'.2 τ) using 1
    · funext n
      ring
    · ring

theorem qexp_convergent_in_add_subgroup.rel_neg_x (hf : qexp_convergent_in_add_subgroup N I f) : qexp_convergent_in_add_subgroup N I fun τ => -f τ := by
  obtain ⟨A, β, hβ, h⟩ := hf
  refine ⟨A, fun n => -β n, fun n => I.neg_mem (hβ n), h.1.neg, fun τ => ?_⟩
  convert (h.2 τ).neg using 1
  · funext n
    ring
  · ring

theorem qexp_convergent_in_add_subgroup.sub_2 (hf : qexp_convergent_in_add_subgroup N I f) (hg : qexp_convergent_in_add_subgroup N I g) :
    qexp_convergent_in_add_subgroup N I fun τ => f τ - g τ := by
  simpa only [sub_eq_add_neg] using hf.add hg.rel_neg_x

theorem qexp_convergent_in_add_subgroup.growth_bound_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, qexp_convergent_in_add_subgroup N I (f i)) : qexp_convergent_in_add_subgroup N I fun τ => ∑ i ∈ s, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (qexp_convergent_in_add_subgroup.const (N := N) I.zero_mem : qexp_convergent_in_add_subgroup N I fun _ => (0 : ℂ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem q_param_modular_like (S : Subring ℂ) :
    qexp_convergent_in_add_subgroup N S.toAddSubgroup fun τ => Function.Periodic.qParam N τ := by
  refine ⟨0, fun n => if n = 1 then 1 else 0, fun n => ?_, ?_, fun τ => ?_⟩
  · dsimp only
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · exact Function.Periodic.differentiable_qParam.comp_mdifferentiable mdifferentiable_coe
  · convert hasSum_ite_eq 1 (Function.Periodic.qParam N τ) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · simp

end valuation_height_bounds_4
