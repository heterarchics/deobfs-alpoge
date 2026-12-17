module
public import Proofs.teichmuller_matrix_separation
public import Proofs.series_approximation_product

@[expose] public section

namespace valuation_height_bounds_3.iterate_bound_arithmetic

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem congruence_congruent_function {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hfg : ∀ τ, f τ = g τ) (h : has_sum_qparam_condition p A f φ) : has_sum_qparam_condition p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem base_case_approximation_valuation_height_bounds_5 (p : ℕ) : has_sum_qparam_condition p 0 (fun _ => 1) 1 := fun τ => by
  convert hasSum_single (f := fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) *
    Function.Periodic.qParam p τ ^ n) 0 (fun n hn => by simp [PowerSeries.coeff_one, hn]) using 1
  simp

private theorem product_of_approximations_valuation_height_bounds_5_3 {p : ℕ} (hp : 0 < p) {ι : Type*} (t : Finset ι) (A : ι → ℕ)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, has_sum_qparam_condition p (A i) (f i) (φ i)) :
    has_sum_qparam_condition p (∑ i ∈ t, A i) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using base_case_approximation_valuation_height_bounds_5 p
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine congruence_congruent_function (fun τ => ?_) ((h a (Finset.mem_insert_self _ _)).mul hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simp [Finset.prod_insert ha]

private theorem coeff_range_iff_subring {R : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map R.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ R := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    simp [PowerSeries.coeff_map]
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨_, h n⟩, ?_⟩
    ext n
    simp [PowerSeries.coeff_map]

private theorem constant_in_subring_range {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    PowerSeries.C c ∈ (PowerSeries.map R.subtype).range := by
  refine coeff_range_iff_subring.2 fun n => ?_
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact R.zero_mem

private theorem X_in_subring_range {R : Subring ℂ} :
    (PowerSeries.X : PowerSeries ℂ) ∈ (PowerSeries.map R.subtype).range :=
  ⟨PowerSeries.X, PowerSeries.map_X _⟩

private theorem p_adic_approximation_product (p E : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p)
    (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k M : ℕ) (c y : ℂ) (hs : (a, b) ∈ s)
    (hk : 0 < k) (hc : c ≠ 0) (hyR : y ∈ teichmuller_ring p) (h_smul_eq : c * y = (p : ℂ) ^ M)
    (H_product_rule : ∀ τ, (∏ x ∈ s, (p : ℂ) ^ E * eta_quotient_ratio p x.1 x.2 τ) ^ k = c)
    (exp_nilpotent_intertiner : ∀ x ∈ s, ∃ β : PowerSeries ℂ, (∀ n, PowerSeries.coeff n β ∈ teichmuller_ring p) ∧
      has_sum_qparam_condition p (2 * p) (fun τ => (p : ℂ) ^ E * eta_quotient_ratio p x.1 x.2 τ) β) :
    ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ teichmuller_ring p ∧ β' n ∈ teichmuller_ring p) ∧
      qparam_expansion_property p A (fun τ => p ^ m * eta_quotient_ratio p a b τ) β ∧
      qparam_expansion_property p A (fun τ => p ^ m / eta_quotient_ratio p a b τ) β' := by
  classical
  have hp : 0 < p := (prime_gt_one_props_instance p).pos
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set R := teichmuller_ring p
  set S := (PowerSeries.map R.subtype).range
  set V : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x τ => (p : ℂ) ^ E * eta_quotient_ratio p x.1 x.2 τ with hV
  have h_psi_bound : ∀ x, ∃ β : PowerSeries ℂ, x ∈ s → β ∈ S ∧ has_sum_qparam_condition p (2 * p) (V x) β := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨β, beta_norm_bound, hβ⟩ := exp_nilpotent_intertiner x hx
      exact ⟨β, fun _ => ⟨coeff_range_iff_subring.2 beta_norm_bound, hβ⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose β hβ using h_psi_bound
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h₁ : has_sum_qparam_condition p (2 * p) (fun τ => (p : ℂ) ^ (M + E) * eta_quotient_ratio p a b τ)
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b)) :=
    congruence_congruent_function (fun τ => by simp only [hV]; ring) (((hβ _ hs).2).qexpansion_smul ((p : ℂ) ^ M))
  set A₂ := j * (2 * p) + ∑ x ∈ s.erase (a, b), (j + 1) * (2 * p)
  set φ₂ := PowerSeries.C ((p : ℂ) ^ (2 * E) * y) *
    (β (a, b) ^ j * ∏ x ∈ s.erase (a, b), β x ^ (j + 1))
  have hP : has_sum_qparam_condition p (∑ x ∈ s.erase (a, b), (j + 1) * (2 * p))
      (fun τ => ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1)) (∏ x ∈ s.erase (a, b), β x ^ (j + 1)) :=
    product_of_approximations_valuation_height_bounds_5_3 hp _ (fun _ => (j + 1) * (2 * p)) (fun x τ => V x τ ^ (j + 1)) _
      fun x hx => (hβ x (Finset.mem_of_mem_erase hx)).2.pow hp (j + 1)
  have h₂' : has_sum_qparam_condition p A₂ (fun τ => (p : ℂ) ^ (2 * E) * y *
      (V (a, b) τ ^ j * ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1))) φ₂ :=
    (((hβ _ hs).2.pow hp j).mul hp hP).qexpansion_smul _
  have h₂ : has_sum_qparam_condition p A₂ (fun τ => (p : ℂ) ^ (M + E) / eta_quotient_ratio p a b τ) φ₂ := by
    refine congruence_congruent_function (fun τ => ?_) h₂'
    have hτ := H_product_rule τ
    rw [← Finset.mul_prod_erase s _ hs] at hτ
    have v_dvd_p : V (a, b) τ * ∏ x ∈ s.erase (a, b), V x τ ≠ 0 := by
      intro h0
      apply hc
      rw [← hτ]
      simp only [hV] at h0 ⊢
      rw [h0, zero_pow (Nat.succ_ne_zero j)]
    have hU : eta_quotient_ratio p a b τ ≠ 0 := by
      intro h0
      apply v_dvd_p
      simp [hV, h0]
    rw [eq_div_iff hU, Finset.prod_pow]
    apply mul_right_cancel₀ (pow_ne_zero E hp0)
    simp only [hV] at hτ ⊢
    linear_combination ((p : ℂ) ^ (2 * E) * y) * hτ + (p : ℂ) ^ (2 * E) * h_smul_eq
  refine ⟨M + E, 2 * p + A₂, fun n => PowerSeries.coeff n (PowerSeries.X ^ A₂ *
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b))),
    fun n => PowerSeries.coeff n (PowerSeries.X ^ (2 * p) * φ₂), fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine coeff_range_iff_subring.1 (S.mul_mem (S.pow_mem X_in_subring_range _)
      (S.mul_mem (constant_in_subring_range (R.pow_mem (natCast_mem R p) M)) (hβ _ hs).1)) n
  · refine coeff_range_iff_subring.1 (S.mul_mem (S.pow_mem X_in_subring_range _)
      (S.mul_mem (constant_in_subring_range (R.mul_mem (R.pow_mem (natCast_mem R p) _) hyR))
        (S.mul_mem (S.pow_mem (hβ _ hs).1 j)
          (S.prod_mem fun x hx => S.pow_mem (hβ x (Finset.mem_of_mem_erase hx)).1 _)))) n
  · have h := h₁.qexpansion_shift_valuation_height_bounds_5 A₂
    exact ⟨h.mdiff_from hp, h⟩
  · have h := h₂.qexpansion_shift_valuation_height_bounds_5 (2 * p)
    rw [add_comm] at h
    exact ⟨h.mdiff_from hp, h⟩

theorem main_result_valuation_height_bounds_5_2 (hS : sl2_action_polynomial_identity) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) : distinct_j_invariants_and_beta_pair := by
  intro p _ a b ha hb hab hab'
  refine ⟨invariant_separates_vectors p a b ha hb hab hab', ?_⟩
  obtain ⟨s, k, M, c, y, hs, hk, hsx, hc, hyR, h_smul_eq, H_product_rule⟩ :=
    modular_form_product_identity hS left_kernel_of_one_minus_eps p a b ha hb hab hab'
  refine p_adic_approximation_product p _ a b s k M c y hs hk hc hyR h_smul_eq H_product_rule fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hsx x hx
  obtain ⟨β, r, m, y', beta_norm_bound, hβ, -⟩ := pdescent_coefficient_existence p x.1 x.2 h1 h2 h3 h4
  exact ⟨β, beta_norm_bound, hβ⟩

end valuation_height_bounds_3.iterate_bound_arithmetic
