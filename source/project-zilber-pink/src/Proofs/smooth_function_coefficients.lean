import Mathlib
import Proofs.theta_product_vanishing
import Proofs.matrix_differentiability_2
import Proofs.holomorphic_convex_vanishing
import Proofs.symmetric_perturbation_chain

set_option autoImplicit false
noncomputable section
namespace automorphic_forms.is_regular_zero
open Matrix Complex MvPolynomial matrix_quadratic_form_bounds

variable {g : ℕ} {W : Set (triplet_structure g)} {Δ : Subgroup (multiplicative_submultiplicative g)}

section subalgebra_extension_existence

variable {M : ℕ}

private lemma constant_function_is_smooth_period_domain_smoothness_and_growth (c : ℂ) : growth_condition_period_domain_smoothness_and_growth W Δ M 0 fun _ => c := by
  refine ⟨differentiableOn_const c, fun _ _ _ _ s _ => by simp, ‖c‖, fun τ _ => by simp⟩

private lemma zero_function_is_smooth_period_domain_smoothness_and_growth (k : ℕ) : growth_condition_period_domain_smoothness_and_growth W Δ M k fun _ => 0 := by
  refine ⟨differentiableOn_const 0, fun _ _ _ _ s _ => by simp, 0, fun τ _ => by simp⟩

private lemma sum_preserves_condition {k : ℕ} {u v : triplet_structure g → ℂ} (hu : growth_condition_period_domain_smoothness_and_growth W Δ M k u) (boolean_component_weight : growth_condition_period_domain_smoothness_and_growth W Δ M k v) :
    growth_condition_period_domain_smoothness_and_growth W Δ M k fun τ => u τ + v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := boolean_component_weight.bdd
  refine ⟨hu.jet_implies.add boolean_component_weight.jet_implies, fun τ hτ τ' hτ' s h => ?_, C₁ + C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, boolean_component_weight.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ + v τ‖ ≤ ‖u τ‖ + ‖v τ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖rational_theta_series M τ‖ ^ k + C₂ * ‖rational_theta_series M τ‖ ^ k := add_le_add (hC₁ τ hτ) (hC₂ τ hτ)
      _ = (C₁ + C₂) * ‖rational_theta_series M τ‖ ^ k := by ring

private lemma smooth_product {a b : ℕ} {u v : triplet_structure g → ℂ} (hu : growth_condition_period_domain_smoothness_and_growth W Δ M a u) (boolean_component_weight : growth_condition_period_domain_smoothness_and_growth W Δ M b v) :
    growth_condition_period_domain_smoothness_and_growth W Δ M (a + b) fun τ => u τ * v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := boolean_component_weight.bdd
  refine ⟨hu.jet_implies.mul boolean_component_weight.jet_implies, fun τ hτ τ' hτ' s h => ?_, C₁ * C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, boolean_component_weight.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ * v τ‖ = ‖u τ‖ * ‖v τ‖ := norm_mul _ _
      _ ≤ (C₁ * ‖rational_theta_series M τ‖ ^ a) * (C₂ * ‖rational_theta_series M τ‖ ^ b) :=
        mul_le_mul (hC₁ τ hτ) (hC₂ τ hτ) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ τ hτ))
      _ = C₁ * C₂ * ‖rational_theta_series M τ‖ ^ (a + b) := by ring

end subalgebra_extension_existence

section Line

variable {κ : Type}

private def row_update_single (b : κ → ℕ) (u : κ → triplet_structure g → ℂ) (τ : triplet_structure g) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (u i τ) * Polynomial.X ^ b i

private lemma mv_to_univariate_eval_eq_matrix_quadratic_form_bounds (b : κ → ℕ) (u : κ → triplet_structure g → ℂ) (τ : triplet_structure g) (P : MvPolynomial κ ℂ) (s : ℂ) :
    (row_update_single b u τ P).eval s = eval (fun i => s ^ b i * u i τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [row_update_single]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp only [row_update_single, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

private lemma coeff_bounded_by_M {M : ℕ} {b : κ → ℕ} {u : κ → triplet_structure g → ℂ}
    (hu : ∀ i, growth_condition_period_domain_smoothness_and_growth W Δ M (b i) (u i)) (P : MvPolynomial κ ℂ) (k : ℕ) :
    growth_condition_period_domain_smoothness_and_growth W Δ M k fun τ => (row_update_single b u τ P).coeff k := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C a =>
    rcases k with _ | k
    · have h : (fun τ => (row_update_single b u τ (C a)).coeff 0) = fun _ => a := by
        funext τ
        simp [row_update_single]
      rw [h]
      exact constant_function_is_smooth_period_domain_smoothness_and_growth a
    · have h : (fun τ => (row_update_single b u τ (C a)).coeff (k + 1)) = fun _ => 0 := by
        funext τ
        simp [row_update_single]
      rw [h]
      exact zero_function_is_smooth_period_domain_smoothness_and_growth _
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add]
    exact sum_preserves_condition (hp k) (hq k)
  | mul_X p i hp =>
    have key : ∀ τ, (row_update_single b u τ (p * X i)).coeff k =
        if b i ≤ k then (row_update_single b u τ p).coeff (k - b i) * u i τ else 0 := by
      intro τ
      have h : row_update_single b u τ (p * X i) =
          row_update_single b u τ p * Polynomial.X ^ b i * Polynomial.C (u i τ) := by
        rw [map_mul]
        simp only [row_update_single, aeval_X]
        ring
      rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
    simp_rw [key]
    by_cases h : b i ≤ k
    · simp only [h, ↓reduceIte]
      have := smooth_product (hp (k - b i)) (hu i)
      rwa [Nat.sub_add_cancel h] at this
    · simp only [h, ↓reduceIte]
      exact zero_function_is_smooth_period_domain_smoothness_and_growth k

private lemma coeff_vanishes_above_degree_matrix_quadratic_form_bounds [Fintype κ] (b : κ → ℕ) (u : κ → triplet_structure g → ℂ) (τ : triplet_structure g)
    (P : MvPolynomial κ ℂ) (k : ℕ) (hk : (∑ i, b i) * P.totalDegree < k) :
    (row_update_single b u τ P).coeff k = 0 := by
  classical
  rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro α hα
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt _ hk
  rw [row_update_single, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  have log_height_bound_2 : ∀ i, ((Polynomial.C (u i τ) * Polynomial.X ^ b i) ^ α i).natDegree ≤
      α i * ∑ j, b j := fun i =>
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i))))
  calc _ ≤ ∑ i ∈ α.support, α i * ∑ j, b j := Finset.sum_le_sum fun i _ => log_height_bound_2 i
    _ = (∑ j, b j) * α.sum fun _ e => e := by rw [← Finset.sum_mul, mul_comm, Finsupp.sum]
    _ ≤ (∑ j, b j) * P.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hα)

private lemma coeff_zero_implies_vanishing_ideal (b : κ → ℕ) (u : κ → triplet_structure g → ℂ) (X : Set (triplet_structure g))
    (P : MvPolynomial κ ℂ) (h : ∀ k, ∀ τ ∈ X, (row_update_single b u τ P).coeff k = 0) :
    P ∈ vanishingIdeal ℂ (span_membership_set b u X) := by
  rw [mem_vanishingIdeal_iff]
  rintro x ⟨s, -, τ, hτ, hx⟩
  have has_deriv_at_smul_single : row_update_single b u τ P = 0 := Polynomial.ext fun k => by simpa using h k τ hτ
  have hx' : x = fun i => s ^ b i * u i τ := funext hx
  subst hx'
  show eval _ P = 0
  rw [← mv_to_univariate_eval_eq_matrix_quadratic_form_bounds, has_deriv_at_smul_single, Polynomial.eval_zero]

end Line

private lemma homogeneous_poly_theta_linear_dependence {κ : Type} [Fintype κ] {M : ℕ} {b : κ → ℕ} {u : κ → triplet_structure g → ℂ}
    (hu : ∀ i, growth_condition_period_domain_smoothness_and_growth W Δ M (b i) (u i)) (X : Set (triplet_structure g)) (m C : ℕ)
    (hE : ∀ k : ℕ, ∃ E : Finset (triplet_structure g), ↑E ⊆ X ∧ E.card ≤ C * (k + 1) ^ m ∧
      ∀ v, growth_condition_period_domain_smoothness_and_growth W Δ M k v → (∀ τ ∈ E, v τ = 0) → ∀ τ ∈ X, v τ = 0)
    (q : Fin (m + 1 + 1) → MvPolynomial κ ℂ) :
    ∃ R : MvPolynomial (Fin (m + 1 + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (span_membership_set b u X) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (∑ i, b i) * ∑ j, (q j).totalDegree := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = C * (e + 1) ^ (m + 1) := ⟨_, rfl⟩
  choose E _ term_yjlhqc trunc_error_bound_2 using hE
  let mon : (Fin (m + 1 + 1) → Fin (L + 1)) → (Fin (m + 1 + 1) →₀ ℕ) :=
    fun f => Finsupp.equivFunOnFinite.symm fun j => (f j : ℕ)
  have h_nat_degree_bound_3 : Function.Injective mon := by
    intro f f' h
    funext j
    exact Fin.ext (by simpa [mon] using DFunLike.congr_fun h j)
  let ψ : ((Fin (m + 1 + 1) → Fin (L + 1)) → ℂ) →ₗ[ℂ] MvPolynomial (Fin (m + 1 + 1)) ℂ :=
    Fintype.linearCombination ℂ fun f => monomial (mon f) (1 : ℂ)
  let Λ : ((Fin (m + 1 + 1) → Fin (L + 1)) → ℂ) →ₗ[ℂ] ((Σ k : Fin (e * L + 1), ↥(E k)) → ℂ) :=
    LinearMap.pi fun p => (Polynomial.lcoeff ℂ (p.1 : ℕ)) ∘ₗ (row_update_single b u p.2.1).toLinearMap ∘ₗ
      (aeval q).toLinearMap ∘ₗ ψ
  have hcard : Module.finrank ℂ ((Σ k : Fin (e * L + 1), ↥(E k)) → ℂ) <
      Module.finrank ℂ ((Fin (m + 1 + 1) → Fin (L + 1)) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc ∑ k : Fin (e * L + 1), Fintype.card ↥(E k)
        ≤ ∑ _k : Fin (e * L + 1), C * (e * L + 1) ^ m := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Fintype.card_coe]
          have := k.isLt
          exact (term_yjlhqc k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = C * (e * L + 1) ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ]; ring
      _ ≤ C * ((e + 1) * (L + 1)) ^ (m + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = L * (L + 1) ^ (m + 1) := by rw [hL, mul_pow]; ring
      _ < (L + 1) * (L + 1) ^ (m + 1) := mul_lt_mul_of_pos_right (Nat.lt_succ_self L) (by positivity)
      _ = (L + 1) ^ (m + 1 + 1) := by ring
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) hcard)
  rw [LinearMap.mem_ker] at hc
  have htd : (aeval q (ψ c)).totalDegree ≤ L * ∑ j, (q j).totalDegree := by
    simp only [ψ, Fintype.linearCombination_apply, map_sum, map_smul]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
    refine (totalDegree_smul_le _ _).trans ?_
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans ?_
    simp only [mon, Finsupp.coe_equivFunOnFinite_symm]
    exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (f j).isLt)
  refine ⟨ψ c, fun h0 => hc0 ?_, coeff_zero_implies_vanishing_ideal b u X _ fun k τ hτ => ?_⟩
  · funext f
    have := congrArg (fun p => p.coeff (mon f)) h0
    simpa [ψ, Fintype.linearCombination_apply, coeff_sum, coeff_monomial, h_nat_degree_bound_3.eq_iff] using this
  by_cases hk : k ≤ e * L
  · refine trunc_error_bound_2 k _ (coeff_bounded_by_M hu (aeval q (ψ c)) k) (fun τ' hτ' => ?_) τ hτ
    have := congrFun hc ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨τ', hτ'⟩⟩
    simpa [Λ] using this
  · refine coeff_vanishes_above_degree_matrix_quadratic_form_bounds b u τ _ k ?_
    calc (∑ i, b i) * (aeval q (ψ c)).totalDegree ≤ (∑ i, b i) * (L * ∑ j, (q j).totalDegree) :=
          Nat.mul_le_mul_left _ htd
      _ = e * L := by rw [he]; ring
      _ < k := by omega

private lemma vanishing_ideal_is_prime_matrix_quadratic_form_bounds {κ : Type} {b : κ → ℕ} {u : κ → triplet_structure g → ℂ}
    {X : Set (triplet_structure g)} {τ₀ : triplet_structure g} {m : ℕ} {D : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → triplet_structure g}
    (hΦ : refined_local_solution_data X τ₀ m D Φ) (homogeneous_ideal_mem : prime_coprime_property) (hu : ∀ i, DifferentiableOn ℂ (fun w => u i (Φ w)) D) :
    (vanishingIdeal ℂ (span_membership_set b u X)).IsPrime := by
  classical
  set D' : Set (Fin (m + 1) → ℂ) := {v | 0 < (v 0).re ∧ Fin.tail v ∈ D}
  have htail : Differentiable ℂ fun v : Fin (m + 1) → ℂ => Fin.tail v :=
    differentiable_pi.2 fun j => differentiable_apply j.succ
  have hopen : IsOpen D' :=
    (isOpen_lt continuous_const (continuous_re.comp (continuous_apply 0))).inter
      (hΦ.op.preimage htail.continuous)
  have hconv : Convex ℝ D' := by
    intro v boolean_component_weight w hw a c ha hc hac
    refine ⟨?_, hΦ.conv boolean_component_weight.2 hw.2 ha hc hac⟩
    simp only [Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul]
    rcases (show 0 < a ∨ 0 < c by
      rcases ha.lt_or_eq with h | h
      exacts [Or.inl h, Or.inr (by linarith)]) with ha' | hc'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' boolean_component_weight.1) (mul_nonneg hc hw.1.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha boolean_component_weight.1.le) (mul_pos hc' hw.1)
  let pt : (Fin (m + 1) → ℂ) → κ → ℂ := fun v i => v 0 ^ b i * u i (Φ (Fin.tail v))
  have hdiff : ∀ P : MvPolynomial κ ℂ, DifferentiableOn ℂ (fun v => aeval (pt v) P) D' := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp only [aeval_C]; exact differentiableOn_const _
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, aeval_X]
      refine hp.mul (((differentiable_apply 0).pow _).differentiableOn.mul ?_)
      exact (hu i).comp htail.differentiableOn fun v boolean_component_weight => boolean_component_weight.2
  have existence_special_eigenvector : ∀ v ∈ D', pt v ∈ span_membership_set b u X := by
    intro v boolean_component_weight
    refine ⟨v 0, fun h => by simpa [h] using boolean_component_weight.1, Φ (Fin.tail v), ?_, fun i => rfl⟩
    rw [← hΦ.g_S_bound]
    exact ⟨_, boolean_component_weight.2, rfl⟩
  have hinf : Set.Infinite {t : ℂ | 0 < t.re} := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) + 1)) ?_ ?_
    · intro a c h
      exact_mod_cast (add_left_injective (1 : ℂ)) h
    · intro n
      show 0 < ((n : ℂ) + 1).re
      simp only [add_re, natCast_re, one_re]
      positivity
  have key : ∀ P : MvPolynomial κ ℂ, (∀ v ∈ D', aeval (pt v) P = 0) →
      P ∈ vanishingIdeal ℂ (span_membership_set b u X) := by
    intro P hP
    rw [mem_vanishingIdeal_iff]
    rintro x ⟨s, -, τ, hτ, hx⟩
    rw [← hΦ.g_S_bound] at hτ
    obtain ⟨w, hw, rfl⟩ := hτ
    have has_deriv_at_smul_single : row_update_single b u (Φ w) P = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun t ht => ?_)
      have boolean_component_weight : (Fin.cons t w : Fin (m + 1) → ℂ) ∈ D' := by
        refine ⟨by simpa using ht, by simpa using hw⟩
      have := hP _ boolean_component_weight
      simp only [pt, Fin.cons_zero, Fin.tail_cons] at this
      show (row_update_single b u (Φ w) P).eval t = 0
      rw [mv_to_univariate_eval_eq_matrix_quadratic_form_bounds]
      simpa [MvPolynomial.coe_aeval_eq_eval] using this
    have hxe : x = fun i => s ^ b i * u i (Φ w) := funext hx
    subst hxe
    have := mv_to_univariate_eval_eq_matrix_quadratic_form_bounds b u (Φ w) P s
    rw [has_deriv_at_smul_single, Polynomial.eval_zero] at this
    simpa [MvPolynomial.coe_aeval_eq_eval] using this.symm
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    have h0 : (0 : Fin (m + 1) → ℂ) + Pi.single 0 1 ∈ D' := by
      refine ⟨by simp, ?_⟩
      have : Fin.tail ((0 : Fin (m + 1) → ℂ) + Pi.single 0 1) = 0 := by
        funext j
        simp [Fin.tail, Fin.succ_ne_zero]
      rw [this]
      exact hΦ.zero
    simpa using h _ (existence_special_eigenvector _ h0)
  · rw [mem_vanishingIdeal_iff] at hPQ
    have hmul : ∀ v ∈ D', aeval (pt v) P * aeval (pt v) Q = 0 := fun v boolean_component_weight => by
      simpa using hPQ _ (existence_special_eigenvector v boolean_component_weight)
    rcases (homogeneous_ideal_mem (m + 1) D' _ hopen hconv (hdiff P)).2 _ (hdiff Q) hmul with h | h
    · exact Or.inl (key P h)
    · exact Or.inr (key Q h)

theorem invariant_subspace_under_lie_action {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} (hL : filtration_pair g M 𝒯) {𝔩 : Lie g} {τ₀ : triplet_structure g} (hN : compatible_tau_lie 𝔩 τ₀)
    (hΔ : admissible_subgroup_condition M (shifted_set 𝔩 τ₀) Δ) {κ : Type} [Fintype κ] (b : κ → ℕ) (u : κ → triplet_structure g → ℂ)
    (hu : ∀ i, growth_condition_period_domain_smoothness_and_growth (shifted_set 𝔩 τ₀) Δ M (b i) (u i)) : (vanishingIdeal ℂ (span_membership_set b u (shifted_set 𝔩 τ₀))).IsPrime ∧
    ∀ q : Fin (product_height 𝔩 τ₀ + 1 + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (product_height 𝔩 τ₀ + 1 + 1)) ℂ,
      R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (span_membership_set b u (shifted_set 𝔩 τ₀)) := by
  obtain ⟨D, Φ, hΦ⟩ := main_result_10 g 𝔩 τ₀ hN
  refine ⟨vanishing_ideal_is_prime_matrix_quadratic_form_bounds hΦ main_module_assembly fun i => differentiable_composition hΦ (hu i).jet_implies, fun q => ?_⟩
  obtain ⟨C, hC⟩ := is_lift_unique hL hN hΔ
  exact homogeneous_poly_theta_linear_dependence hu _ _ C hC q

end automorphic_forms.is_regular_zero
