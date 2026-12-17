import Proofs.bounded_degree_vanishing_polynomial
import Proofs.homogeneous_cone_vanishing
import Proofs.scaled_eval_image_decomp
import Proofs.homogeneous_kernel_vanishing
import Proofs.homogeneous_poly_nonvanishing_2

namespace multivariable_power_series_bounds

open MvPolynomial matrix_quadratic_forms

open private tower_inequality_step_multivariable_power_series_bounds_2 homogeneous_poly_support_degree_multivariable_power_series_bounds_2 aeval_monomial_coeff_linear from Proofs.homogeneous_poly_nonvanishing_2

section

variable {σ : Type} (O : Subring ℂ)

def integer_coefficient_subring (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {a | ∀ d, MvPowerSeries.coeff d a ∈ O}
  mul_mem' := fun ha hb d => by
    classical
    rw [MvPowerSeries.coeff_mul]
    exact sum_mem fun p _ => mul_mem (ha p.1) (hb p.2)
  one_mem' := fun d => by
    classical
    rw [MvPowerSeries.coeff_one]
    split_ifs
    exacts [one_mem _, zero_mem _]
  add_mem' := fun ha hb d => by
    rw [map_add]
    exact add_mem (ha d) (hb d)
  zero_mem' := fun d => by
    rw [map_zero]
    exact zero_mem _
  neg_mem' := fun ha d => by
    rw [map_neg]
    exact neg_mem (ha d)

variable [Fintype σ] (H : Set (σ → ℂ))

def bounded_function_subring : Subring ((σ → ℂ) → ℂ) where
  carrier := {F | ∃ a ∈ integer_coefficient_subring O σ, mv_power_series_has_sum_on_set H a F}
  mul_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a * b, mul_mem ha hb, h.mul k⟩
  one_mem' := ⟨MvPowerSeries.C 1, by rw [map_one]; exact one_mem _, mv_power_series_has_sum_on_set.const 1⟩
  add_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a + b, add_mem ha hb, h.add k⟩
  zero_mem' := ⟨MvPowerSeries.C 0, by rw [map_zero]; exact zero_mem _, mv_power_series_has_sum_on_set.const 0⟩
  neg_mem' := fun ⟨a, ha, h⟩ => ⟨-a, neg_mem ha, fun ξ hξ => by simpa using (h ξ hξ).neg⟩

variable {O H}

theorem bounded_function_subring_congruence {F G : (σ → ℂ) → ℂ} (h : F ∈ bounded_function_subring O H) (e : ∀ ξ ∈ H, F ξ = G ξ) :
    G ∈ bounded_function_subring O H := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun ξ hξ => e ξ hξ ▸ h ξ hξ⟩

theorem constant_function_in_subring_multivariable_power_series_bounds {z : ℂ} (hz : z ∈ O) : (fun _ => z) ∈ bounded_function_subring O H := by
  classical
  refine ⟨MvPowerSeries.C z, fun d => ?_, mv_power_series_has_sum_on_set.const z⟩
  rw [MvPowerSeries.coeff_C]
  split_ifs
  exacts [hz, zero_mem _]

end

theorem linear_system_integer_coefficient_reduction (O : Subring ℂ) {ρ υ : Type} (s : Finset υ) {b : ℕ} (hb : 0 < b) {A : ρ → υ → ℂ}
    (hA : ∀ r, ∀ u ∈ s, is_sum_of_finite_order_roots b (A r u)) (hO : ∀ r u, A r u ∈ O) {q : υ → ℂ}
    (hq : ∀ r, ∑ u ∈ s, A r u * q u = 0) {o : υ} (ho : o ∈ s) (kernel_nonzero : q o ≠ 0) :
    ∃ c : υ → ℂ, (∀ r, ∑ u ∈ s, A r u * c u = 0) ∧ c o ≠ 0 ∧
      (∀ u, is_sum_of_finite_order_roots ((2 * b * (s.card + 1)) ^ 3 ^ s.card) (c u)) ∧ ∀ u, c u ∈ O := by
  classical
  induction hn : s.card generalizing s b A with
  | zero => simp [Finset.card_eq_zero.1 hn] at ho
  | succ n ih =>
    by_cases hp : ∀ r, ∀ u ∈ s, u ≠ o → A r u = 0
    · refine ⟨fun u => if u = o then 1 else 0, fun r => ?_, by simp, fun u => ?_, fun u => ?_⟩
      · have h := hq r
        rw [Finset.sum_eq_single_of_mem o ho fun u hu k => by rw [hp r u hu k, zero_mul]] at h ⊢
        rw [(mul_eq_zero.1 h).resolve_right kernel_nonzero, zero_mul]
      · beta_reduce
        split_ifs
        exacts [(is_sum_of_finite_order_roots.is_of_fin_order_one IsOfFinOrder.one).mono (Nat.one_le_pow _ _ (by positivity)), .zero_2]
      · beta_reduce
        split_ifs
        exacts [one_mem _, zero_mem _]
    push Not at hp
    obtain ⟨r₀, u₀, h_u0_le_u, height_bounded_of_strict, hp⟩ := hp
    have hc : (s.erase u₀).card = n := by rw [Finset.card_erase_of_mem h_u0_le_u, hn, Nat.add_sub_cancel]
    have key (x : υ → ℂ) (r) : ∑ u ∈ s.erase u₀, (A r₀ u₀ * A r u + -(A r u₀ * A r₀ u)) * x u =
        A r₀ u₀ * ∑ u ∈ s.erase u₀, A r u * x u - A r u₀ * ∑ u ∈ s.erase u₀, A r₀ u * x u := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := ih (s.erase u₀) (b := b * b + b * b) (by positivity)
      (A := fun r u => A r₀ u₀ * A r u + -(A r u₀ * A r₀ u))
      (fun r u hu => ((hA r₀ u₀ h_u0_le_u).mul (hA r u (Finset.mem_of_mem_erase hu))).add
        ((hA r u₀ h_u0_le_u).mul (hA r₀ u (Finset.mem_of_mem_erase hu))).int_neg_primrec)
      (fun r u => add_mem (mul_mem (hO _ _) (hO _ _)) (neg_mem (mul_mem (hO _ _) (hO _ _))))
      (fun r => by
        have h₁ := hq r
        have h₂ := hq r₀
        rw [← Finset.add_sum_erase _ _ h_u0_le_u] at h₁ h₂
        rw [key]
        linear_combination A r₀ u₀ * h₁ - A r u₀ * h₂)
      (Finset.mem_erase.2 ⟨height_bounded_of_strict.symm, ho⟩) hc
    refine ⟨fun u => if u = u₀ then -∑ v ∈ s.erase u₀, A r₀ v * c v else A r₀ u₀ * c u, fun r => ?_,
      by simp [height_bounded_of_strict.symm, hp, hc₂], fun u => ?_, fun u => ?_⟩
    · have h := hc₁ r
      rw [key, Finset.mul_sum] at h
      rw [← Finset.add_sum_erase _ _ h_u0_le_u, ← h, sub_eq_neg_add]
      refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun u hu => ?_)
      simp only [Finset.ne_of_mem_erase hu, ite_false, mul_left_comm]
    · refine is_sum_of_finite_order_roots.mono ?_ (tower_inequality_step_multivariable_power_series_bounds_2 b n)
      beta_reduce
      split_ifs
      · refine (is_sum_of_finite_order_roots.finsum_x fun v boolean_component_weight => (hA r₀ v (Finset.mem_of_mem_erase boolean_component_weight)).mul (hc₃ v)).int_neg_primrec.mono ?_
        rw [hc]
        exact Nat.mul_le_mul_right _ n.le_succ
      · exact ((hA r₀ u₀ h_u0_le_u).mul (hc₃ u)).mono (Nat.le_mul_of_pos_left _ n.succ_pos)
    · beta_reduce
      split_ifs
      exacts [neg_mem (sum_mem fun v _ => mul_mem (hO _ _) (hc₄ v)), mul_mem (hO _ _) (hc₄ u)]

variable {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)

theorem System.system_value_in_power_series_ring {O : Subring ℂ} (kernel_nonzero : X.span_set.Nonempty) {s : S} {i : ι}
    (h : (fun ξ => X.value s ξ i) ∈ bounded_function_subring O X.domain) : X.power_series_ratio s i ∈ integer_coefficient_subring O σ := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨-, -, ξ, hξ, -⟩ := kernel_nonzero
  have e : X.power_series_ratio s i - a = 0 := mv_power_series_has_sum_on_set.maps_to_zero
    (fun η hη => by simpa only [map_sub, sub_mul, sub_self] using (X.system_power_series_domain_membership s i η hη).sub (h η hη)) X.isOpen
    ⟨ξ, hξ⟩ fun η hη t => X.floor_scaled_value_in_interval η hη t (by simp)
  rwa [sub_eq_zero.1 e]

theorem System.homogeneous_polynomial_coefficient_reduction {τ : Type} [Fintype τ] {O : Subring ℂ}
    (hO : ∀ s i, (fun ξ => X.value s ξ i) ∈ bounded_function_subring O X.domain) (kernel_nonzero : X.span_set.Nonempty) (y : τ → ι)
    (hτ : Fintype.card τ ≤ B + 1) {P : MvPolynomial τ ℂ} (hP : P.IsHomogeneous (complexity_bound_B B))
    (h : ∀ p ∈ X.span_set, eval (fun o => p (y o)) P = 0) {e : τ →₀ ℕ} (he : P.coeff e ≠ 0) :
    ∃ Q : MvPolynomial τ ℂ, Q.IsHomogeneous (complexity_bound_B B) ∧ Q.coeff e ≠ 0 ∧
      is_sum_of_finite_order_roots (auxiliary_degree_bound_multivariable_power_series_bounds B) (Q.coeff e) ∧ (∀ d, Q.coeff d ∈ O) ∧
        ∀ p ∈ X.span_set, eval (fun o => p (y o)) Q = 0 := by
  classical
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := linear_system_integer_coefficient_reduction O
    (ρ := S × {d : σ →₀ ℕ // d.degree ≤ B ^ 2 * complexity_bound_B B})
    P.support (b := (B ^ 2 * complexity_bound_B B + 2) ^ (2 * B * complexity_bound_B B)) (by positivity)
    (A := fun r u => MvPowerSeries.coeff r.2.1 (aeval (X.power_series_ratio r.1 ∘ y) (monomial u (1 : ℂ))))
    (fun r u hu => (mv_power_series_aeval_divisibility (fun o => X.system_coefficient_degree_bound r.1 (y o)) u r.2.1).mono (by
      rw [homogeneous_poly_support_degree_multivariable_power_series_bounds_2 hP hu]
      refine (Nat.pow_le_pow_left (Nat.add_le_add_right r.2.2 2) _).trans (Nat.pow_le_pow_right (by omega) ?_)
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by have := X.sym2_card_le_succ_sq; omega)))
    (fun r u => by
      have k : aeval (X.power_series_ratio r.1 ∘ y) (monomial u (1 : ℂ)) ∈ integer_coefficient_subring O σ := by
        rw [aeval_monomial, map_one, one_mul]
        exact prod_mem fun o _ => pow_mem (X.system_value_in_power_series_ring kernel_nonzero (hO r.1 (y o))) _
      exact k _)
    (q := P.coeff) (fun r => by
      rw [← aeval_monomial_coeff_linear, ← P.as_sum, ← aeval_rename,
        X.aeval_vanishing_from_eval kernel_nonzero fun p hp => (eval_rename y p P).trans (h p hp), map_zero])
    (mem_support_iff.2 he) he
  have hQ : (∑ u ∈ P.support, monomial u (c u)).IsHomogeneous (complexity_bound_B B) :=
    .sum _ _ _ fun u hu => isHomogeneous_monomial _ (homogeneous_poly_support_degree_multivariable_power_series_bounds_2 hP hu)
  have co_intertwining (d) : (∑ u ∈ P.support, monomial u (c u)).coeff d = if d ∈ P.support then c d else 0 := by
    simp [coeff_monomial]
  refine ⟨_, hQ, by rwa [co_intertwining, ite_eq_left (mem_support_iff.2 he)], ?_, fun d => ?_, fun p hp => ?_⟩
  · rw [co_intertwining, ite_eq_left (mem_support_iff.2 he)]
    have hl := multivariate_polynomial_support_card_bound hτ hP
    refine (hc₃ e).mono ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hl)))
  · rw [co_intertwining]
    split_ifs
    exacts [hc₄ d, zero_mem _]
  · refine (eval_rename y p _).symm.trans (X.specialization_transfer_root hQ.rename_isHomogeneous (fun s d hd => ?_) p hp)
    rw [aeval_rename, aeval_monomial_coeff_linear]
    exact hc₁ (s, ⟨d, hd⟩)

theorem System.polynomial_of_mvar_eval {κ : Type} [Fintype κ] {ζ : ℂ} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1)
    (hO : ∀ s i, (fun ξ => X.value s ξ i) ∈ bounded_function_subring (Algebra.adjoin ℤ {ζ}).toSubring X.domain)
    {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.injectivity_condition y)
    (hl : X.compactness_condition y (y l)) (kernel_nonzero : ∃ p ∈ X.span_set, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    exists_bounded_degree_vanishing_polynomial (auxiliary_degree_bound_multivariable_power_series_bounds B ^ n) (complexity_bound_B B * n) X.span_set (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := kernel_nonzero
  have cone_eval_polynomial_analytic (s : S) : AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
    analyticAt_pi_iff.2 fun i => (X.system_power_series_domain_membership s i).analytic_on_h_congruence X.isOpen ξ hξ
  obtain ⟨G, h₁, h₂, h₃⟩ := homogeneous_polynomial_vanishing_on_cone (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.subset_cone_is_cone y f) (by simp [add_comm]) (r := complexity_bound_B B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.local_analytic_section_existence_System cone_eval_polynomial_analytic hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.closure_membership_nonvanishing cone_eval_polynomial_analytic (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', index_map_x, neg_varpi_le_xi, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' index_map_x f‖ ≤ C * ‖(c * d) • (X.value s' index_map_x ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' index_map_x neg_varpi_le_xi) (norm_nonneg _))
    (System.zero_set_closed_on_analytic_system cone_eval_polynomial_analytic) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := existence_nonzero_homogeneous_vanishing_polynomial_multivariable_power_series_bounds σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄, h5_witness⟩ := X.homogeneous_polynomial_coefficient_reduction hO ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (complexity_bound_B B)) h₂
  refine exists_bounded_degree_vanishing_polynomial.root_of_unity_scaling hn hζ k₁ k₂ k₃ k₄ fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (h5_witness p hp)
  cases o <;> rfl

end multivariable_power_series_bounds
