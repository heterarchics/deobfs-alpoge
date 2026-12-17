import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.analytic_order_zeros

namespace invariant_function_structure
namespace Core
namespace zero_factorization_log_deriv

open Complex Filter Topology Metric

private theorem analytic_factorization_at_root (G : ℂ → ℂ) (hG : Differentiable ℂ G) (ρ : ℂ) (n : ℕ)
    (hn : analyticOrderAt G ρ = n) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ z, G z = (z - ρ) ^ n * q z) ∧ q ρ ≠ 0 := by
  classical
  obtain ⟨g₀, h_analytic_order, h_g0_bound, homogeneous_form_eval_diophantine_approximation_main_2⟩ := ((hG.analyticAt ρ).analyticOrderAt_eq_natCast).1 hn
  let q : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else G z / (z - ρ) ^ n
  have h_q_norm_lt_rho : q ρ = g₀ ρ := by simp [q]
  have h_q_ne_zero_2 : ∀ z, z ≠ ρ → q z = G z / (z - ρ) ^ n := fun z hz => by simp [q, hz]
  have heq : q =ᶠ[𝓝 ρ] g₀ := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with z hz
    by_cases h : z = ρ
    · rw [h]; exact h_q_norm_lt_rho
    · rw [h_q_ne_zero_2 z h, hz, smul_eq_mul]
      have : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      field_simp
  refine ⟨q, ?_, ?_, ?_⟩
  · intro z
    by_cases h : z = ρ
    · rw [h]
      exact (heq.differentiableAt_iff).2 h_analytic_order.differentiableAt
    · have h_eventually_in_u : q =ᶠ[𝓝 z] fun w => G w / (w - ρ) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds h] with w hw
        exact h_q_ne_zero_2 w hw
      rw [h_eventually_in_u.differentiableAt_iff]
      exact (hG z).div ((differentiableAt_id.sub_const ρ).pow n)
        (pow_ne_zero _ (sub_ne_zero.mpr h))
  · intro z
    by_cases h : z = ρ
    · rw [h, h_q_norm_lt_rho]
      have := homogeneous_form_eval_diophantine_approximation_main_2.self_of_nhds
      rw [smul_eq_mul] at this
      exact this
    · rw [h_q_ne_zero_2 z h]
      have : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      field_simp
  · rw [h_q_norm_lt_rho]; exact h_g0_bound

theorem finite_zero_factorization (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (Z : Finset ℂ) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ ρ ∈ Z, F ρ = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, F s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g s) ∧
      ∀ s : ℂ, g s = 0 → F s = 0 ∧ s ∉ Z := by
  classical
  have key : ∀ Z : Finset ℂ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, F s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g s) ∧
      ∀ s : ℂ, g s = 0 → F s = 0 ∧ s ∉ Z := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => exact ⟨F, hF, fun s => by simp, fun s hs => ⟨hs, by simp⟩⟩
    | insert σ Z hσ ih =>
      obtain ⟨g, hg, hFg, hg0⟩ := ih
      have h_divides_2 : Differentiable ℂ (fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) := by
        fun_prop
      have h_stabilizer_comap : (∏ ρ ∈ Z, (σ - ρ) ^ analyticOrderNatAt F ρ) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro ρ hρ
        exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hσ (h ▸ hρ)))
      have h_f_eq_enreal : F = (fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g :=
        funext fun s => hFg s
      have add_order_eq_n_2 : analyticOrderAt g σ = (analyticOrderNatAt F σ : ℕ∞) := by
        rw [analytic_order_nat_cast_eq F hF s₀ h₀ σ]
        conv_rhs => rw [h_f_eq_enreal]
        rw [analyticOrderAt_mul (h_divides_2.analyticAt σ) (hg.analyticAt σ),
          ((h_divides_2.analyticAt σ).analyticOrderAt_eq_zero).2 h_stabilizer_comap, zero_add]
      obtain ⟨q, hq, hgq, h_cov_witness⟩ := analytic_factorization_at_root g hg σ _ add_order_eq_n_2
      refine ⟨q, hq, fun s => ?_, fun s hs => ?_⟩
      · rw [Finset.prod_insert hσ, hFg s, hgq s]; ring
      · have hgs : g s = 0 := by rw [hgq s, hs, mul_zero]
        obtain ⟨h1, h2⟩ := hg0 s hgs
        refine ⟨h1, ?_⟩
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => h_cov_witness (h ▸ hs), h2⟩
  exact key Z

end zero_factorization_log_deriv
end Core
end invariant_function_structure
