import Mathlib
import Proofs.transcendence_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.A

open Filter Topology MvPolynomial

variable {C : IntermediateField ℚ ℂ} {ι : Type}

inductive closure_under_ops_analytic_closure_operations (C : IntermediateField ℚ ℂ) {ι : Type} (f : ι → ℂ → ℂ) : (ℂ → ℂ) → Prop
  | const (c : C) : closure_under_ops_analytic_closure_operations C f fun _ => (c : ℂ)
  | gen (i : ι) : closure_under_ops_analytic_closure_operations C f (f i)
  | add {g h : ℂ → ℂ} : closure_under_ops_analytic_closure_operations C f g → closure_under_ops_analytic_closure_operations C f h → closure_under_ops_analytic_closure_operations C f fun s => g s + h s
  | mul {g h : ℂ → ℂ} : closure_under_ops_analytic_closure_operations C f g → closure_under_ops_analytic_closure_operations C f h → closure_under_ops_analytic_closure_operations C f fun s => g s * h s
  | inv {g : ℂ → ℂ} : closure_under_ops_analytic_closure_operations C f g → g 0 ≠ 0 → closure_under_ops_analytic_closure_operations C f fun s => (g s)⁻¹
  | congr {g h : ℂ → ℂ} : closure_under_ops_analytic_closure_operations C f g → g =ᶠ[𝓝 0] h → closure_under_ops_analytic_closure_operations C f h

theorem closure_under_ops_analytic_closure_operations.int_neg_primrec {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : closure_under_ops_analytic_closure_operations C f g) : closure_under_ops_analytic_closure_operations C f fun s => -g s :=
  ((closure_under_ops_analytic_closure_operations.const (-1)).mul h).congr (Eventually.of_forall fun s => by simp)

theorem closure_under_ops_analytic_closure_operations.sub_2 {f : ι → ℂ → ℂ} {g h : ℂ → ℂ} (hg : closure_under_ops_analytic_closure_operations C f g) (hh : closure_under_ops_analytic_closure_operations C f h) : closure_under_ops_analytic_closure_operations C f fun s => g s - h s :=
  (hg.add hh.int_neg_primrec).congr (Eventually.of_forall fun s => by simp [sub_eq_add_neg])

theorem closure_under_ops_analytic_closure_operations.padic_alg_cl_nat_cast {f : ι → ℂ → ℂ} (n : ℕ) : closure_under_ops_analytic_closure_operations C f fun _ => (n : ℂ) :=
  (closure_under_ops_analytic_closure_operations.const (n : C)).congr (Eventually.of_forall fun s => by simp)

theorem closure_under_ops_analytic_closure_operations.pow {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : closure_under_ops_analytic_closure_operations C f g) (n : ℕ) : closure_under_ops_analytic_closure_operations C f fun s => g s ^ n := by
  induction n with
  | zero => exact (closure_under_ops_analytic_closure_operations.padic_alg_cl_nat_cast 1).congr (Eventually.of_forall fun s => by simp)
  | succ n ih => exact (ih.mul h).congr (Eventually.of_forall fun s => by simp [pow_succ])

theorem closure_under_ops_analytic_closure_operations.aeval {κ : Type} {f : ι → ℂ → ℂ} {g : κ → ℂ → ℂ} (hg : ∀ k, closure_under_ops_analytic_closure_operations C f (g k)) (H : MvPolynomial κ C) :
    closure_under_ops_analytic_closure_operations C f fun s => aeval (fun k => g k s) H := by
  induction H using MvPolynomial.induction_on with
  | C c => exact (closure_under_ops_analytic_closure_operations.const c).congr (Eventually.of_forall fun s => by simp)
  | add p q hp hq => exact (hp.add hq).congr (Eventually.of_forall fun s => by simp)
  | mul_X p k hp => exact (hp.mul (hg k)).congr (Eventually.of_forall fun s => by simp)

theorem closure_under_ops_analytic_closure_operations.and_of_pred {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) 0) {g : ℂ → ℂ} (h : closure_under_ops_analytic_closure_operations C f g) :
    AnalyticAt ℂ g 0 := by
  induction h with
  | const c => exact analyticAt_const
  | gen i => exact hf i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h0 a => exact a.inv h0
  | congr _ e a => exact a.congr e

theorem closure_under_ops_analytic_closure_operations.hensel_derivative_val_one_factorization (D : Derivation C ℂ ℂ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) 0 ∧ D (f i 0) = deriv (f i) 0 ∧ closure_under_ops_analytic_closure_operations C f (deriv (f i))) {g : ℂ → ℂ}
    (h : closure_under_ops_analytic_closure_operations C f g) : D (g 0) = deriv g 0 ∧ closure_under_ops_analytic_closure_operations C f (deriv g) := by
  have and_of_pred : ∀ {g : ℂ → ℂ}, closure_under_ops_analytic_closure_operations C f g → ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ g s := fun h =>
    (h.and_of_pred fun i => (hf i).1).eventually_analyticAt.mono fun _ hs => hs.differentiableAt
  induction h with
  | const c =>
    refine ⟨by simpa using D.map_algebraMap c, (closure_under_ops_analytic_closure_operations.const 0).congr (Eventually.of_forall fun s => by simp)⟩
  | gen i => exact (hf i).2
  | @add g h hg hh a b =>
    have e : (fun s => deriv g s + deriv h s) =ᶠ[𝓝 0] deriv fun s => g s + h s := by
      filter_upwards [and_of_pred hg, and_of_pred hh] with s h1 h2 using (deriv_fun_add h1 h2).symm
    exact ⟨by rw [← e.self_of_nhds, map_add, a.1, b.1], (a.2.add b.2).congr e⟩
  | @mul g h hg hh a b =>
    have e : (fun s => deriv g s * h s + g s * deriv h s) =ᶠ[𝓝 0] deriv fun s => g s * h s := by
      filter_upwards [and_of_pred hg, and_of_pred hh] with s h1 h2 using (deriv_fun_mul h1 h2).symm
    refine ⟨?_, ((a.2.mul hh).add (hg.mul b.2)).congr e⟩
    rw [← e.self_of_nhds, D.leibniz, a.1, b.1]
    simp only [smul_eq_mul]
    ring
  | @inv g hg h0 a =>
    have e : (fun s => -deriv g s * ((g s)⁻¹ * (g s)⁻¹)) =ᶠ[𝓝 0] deriv fun s => (g s)⁻¹ := by
      filter_upwards [and_of_pred hg, (hg.and_of_pred fun i => (hf i).1).continuousAt.eventually_ne h0] with s h1 h2
      rw [deriv_fun_inv'' h1 h2]
      field_simp
    refine ⟨?_, (a.2.int_neg_primrec.mul ((hg.inv h0).mul (hg.inv h0))).congr e⟩
    rw [← e.self_of_nhds, D.leibniz_inv, a.1]
    simp only [smul_eq_mul]
    ring
  | @congr g h _ e a => exact ⟨by rw [← e.self_of_nhds, a.1, e.deriv_eq], a.2.congr e.deriv⟩

theorem closure_under_ops_analytic_closure_operations.zero_2 (D : Derivation C ℂ ℂ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) 0 ∧ D (f i 0) = deriv (f i) 0 ∧ closure_under_ops_analytic_closure_operations C f (deriv (f i))) {g : ℂ → ℂ}
    (h : closure_under_ops_analytic_closure_operations C f g) (h0 : g 0 = 0) : ∀ᶠ s in 𝓝 (0 : ℂ), g s = 0 := by
  have key : ∀ n : ℕ, ∀ g : ℂ → ℂ, closure_under_ops_analytic_closure_operations C f g → g 0 = 0 → (n : ℕ∞) ≤ analyticOrderAt g 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => by simp
    | succ n ih =>
      intro g h h0
      obtain ⟨h1, h2⟩ := h.hensel_derivative_val_one_factorization D hf
      have h3 := (h.and_of_pred fun i => (hf i).1).analyticOrderAt_deriv_add_one
      simp only [h0, sub_zero] at h3
      rw [← h3, Nat.cast_succ]
      exact add_le_add (ih _ h2 (by rw [← h1, h0, map_zero])) le_rfl
  exact analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n g h h0)

end transcendence_approximation_main.A

namespace transcendence_approximation_main

open Filter Topology MvPolynomial transcendence_approximation_main.A

theorem taylor_coefficient_uniqueness_transcendence_approximation_main : degree_bound_with_logarithmic_growth := by
  intro C D ι f A B h H h0
  refine closure_under_ops_analytic_closure_operations.zero_2 D (f := f) (fun i => ⟨(h i).1, (h i).2.2.1, ?_⟩) (closure_under_ops_analytic_closure_operations.aeval closure_under_ops_analytic_closure_operations.gen H) h0
  have hB := closure_under_ops_analytic_closure_operations.aeval (C := C) (f := f) closure_under_ops_analytic_closure_operations.gen (B i)
  refine ((closure_under_ops_analytic_closure_operations.aeval closure_under_ops_analytic_closure_operations.gen (A i)).mul (hB.inv (h i).2.1)).congr ?_
  filter_upwards [(h i).2.2.2, (hB.and_of_pred fun i => (h i).1).continuousAt.eventually_ne (h i).2.1] with s h1 h2
  rw [← h1, mul_inv_cancel_right₀ h2]

end transcendence_approximation_main
