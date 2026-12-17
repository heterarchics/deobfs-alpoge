module
public import Proofs.modular_invariant_axioms
public import Proofs.q_expansion_algebra

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem qexp_base_case_valuation_height_bounds_5_2 (p : ℕ) :
    qexp_weakly_holomorphic p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem qexp_weakly_holomorphic.qexp_sub_constant {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : qexp_weakly_holomorphic p B f φ) (c : ℂ) :
    qexp_weakly_holomorphic p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem qexp_weakly_holomorphic.mul {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : qexp_weakly_holomorphic p a f φ) (hg : qexp_weakly_holomorphic p b g ψ) :
    qexp_weakly_holomorphic p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.hassum_cauchy_product (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private theorem qexp_single_factor_power (h_w_le_lift : theta_q_expansion_existence) {p : ℕ} [Fact p.Prime]
    (A : Subring ℂ) (hA : (cyclotomic_subring p : Set ℂ) ⊆ A) {v : Fin 2 → ZMod p}
    (fatou_component : v ≠ 0) {c : ℂ} (hc : c ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      qexp_weakly_holomorphic p B (fun z => ((power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p v z - c) ^ μ) φ := by
  obtain ⟨β, hβ, exp_nilpotent_intertiner⟩ := h_w_le_lift 0 p v fatou_component
  have h1 := exp_nilpotent_intertiner.qexp_sub_constant c
  have h_a_plus_two_ge_one : ∀ n, (β n - if n = p then c else 0) ∈ A := fun n =>
    A.sub_mem (hA (hβ n)) (by split_ifs; exacts [hc, A.zero_mem])
  induction μ with
  | zero =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using qexp_base_case_valuation_height_bounds_5_2 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | succ k ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih
    refine ⟨B + p, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      φ x.1 * (β x.2 - if x.2 = p then c else 0),
      fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (h_a_plus_two_ge_one _), ?_⟩
    simpa only [pow_succ] using h.mul h1

theorem qexp_product_of_powers (h_w_le_lift : theta_q_expansion_existence) {p : ℕ} [Fact p.Prime] (A : Subring ℂ)
    (hA : (cyclotomic_subring p : Set ℂ) ⊆ A) {ι : Type} (s : Finset ι) (v : ι → Fin 2 → ZMod p)
    (fatou_component : ∀ i ∈ s, v i ≠ 0) (c : ι → ℂ) (hc : ∀ i ∈ s, c i ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      qexp_weakly_holomorphic p B (fun z => ∏ i ∈ s, ((power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p (v i) z - c i) ^ μ) φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using qexp_base_case_valuation_height_bounds_5_2 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | insert i s hi ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih (fun j hj => fatou_component j (Finset.mem_insert_of_mem hj))
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    obtain ⟨B', ψ, hψ, h'⟩ := qexp_single_factor_power h_w_le_lift A hA
      (fatou_component i (Finset.mem_insert_self i s)) (hc i (Finset.mem_insert_self i s)) μ
    refine ⟨B' + B, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, ψ x.1 * φ x.2,
      fun n => A.sum_mem fun x _ => A.mul_mem (hψ _) (hφ _), ?_⟩
    simpa only [Finset.prod_insert hi] using h'.mul h

end valuation_height_bounds_4
