import Mathlib
import Proofs.monomial_span_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.monomial_span_algebraic_closure

open Finset

noncomputable section

variable {n : ℕ} (τ : ℂ → Fin n → ℂ) (symmetric_positive_definite_imaginary : Finset ℂ) (x : ℂ → Fin 8 → ℤ)

theorem gen_mem_span {D E : ℕ} {S' : Finset (Fin n)} (β : Fin 8 → ℕ)
    (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) (a : Fin n → ℕ) (ha : ∀ k, k ∉ S' → a k = 0)
    (hE : ∀ k, a k ≤ E) : (fun u : symmetric_positive_definite_imaginary => mono τ x β a (u : ℂ)) ∈ span_of_monomials τ symmetric_positive_definite_imaginary x D E S' :=
  Submodule.subset_span ⟨β, hβ, a, ha, hE, rfl⟩

theorem set_membership_respects_parameters {D E D' E' : ℕ} {S' : Finset (Fin n)} {f : symmetric_positive_definite_imaginary → ℂ}
    (h : f ∈ span_of_monomials τ symmetric_positive_definite_imaginary x D E S') (hD : D = D') (hE : E = E') : f ∈ span_of_monomials τ symmetric_positive_definite_imaginary x D' E' S' :=
  hD ▸ hE ▸ h

theorem mono_multiplication_law (β β' : Fin 8 → ℕ) (a a' : Fin n → ℕ) (u : ℂ) :
    mono τ x β a u * mono τ x β' a' u = mono τ x (β + β') (a + a') u := by
  simp only [mono, monomial_product_monomial_span_quadratic_relation, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem set_closed_under_multiplication_monomial_span_algebraic_closure {D E D' E' : ℕ} {S' : Finset (Fin n)} {f g : symmetric_positive_definite_imaginary → ℂ}
    (hf : f ∈ span_of_monomials τ symmetric_positive_definite_imaginary x D E S') (hg : g ∈ span_of_monomials τ symmetric_positive_definite_imaginary x D' E' S') :
    f * g ∈ span_of_monomials τ symmetric_positive_definite_imaginary x (D + D') (E + E') S' := by
  have key : span_of_monomials τ symmetric_positive_definite_imaginary x D E S' * span_of_monomials τ symmetric_positive_definite_imaginary x D' E' S' ≤ span_of_monomials τ symmetric_positive_definite_imaginary x (D + D') (E + E') S' := by
    unfold span_of_monomials
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro _ ⟨f, ⟨β, hβ, a, ha, h_root_set, rfl⟩, g, ⟨β', hβ', a', ha', h_coeff_eq_4, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨β + β', ?_, a + a', ?_, ?_, ?_⟩
    · rw [Finset.Nat.mem_antidiagonalTuple] at hβ hβ' ⊢
      simp [Finset.sum_add_distrib, hβ, hβ']
    · intro k hk
      simp [ha k hk, ha' k hk]
    · intro k
      exact Nat.add_le_add (h_root_set k) (h_coeff_eq_4 k)
    · funext u
      exact mono_multiplication_law τ x β β' a a' u
  exact key (Submodule.mul_mem_mul hf hg)

theorem one_mem_WL {S' : Finset (Fin n)} : (1 : symmetric_positive_definite_imaginary → ℂ) ∈ span_of_monomials τ symmetric_positive_definite_imaginary x 0 0 S' := by
  have h := gen_mem_span τ symmetric_positive_definite_imaginary x (S' := S') (D := 0) (E := 0) (0 : Fin 8 → ℕ) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => le_refl _)
  convert h using 1
  funext u
  simp [mono, monomial_product_monomial_span_quadratic_relation]

theorem graded_algebra_pow {S' : Finset (Fin n)} {p : symmetric_positive_definite_imaginary → ℂ} (hp : p ∈ span_of_monomials τ symmetric_positive_definite_imaginary x 1 1 S') (m : ℕ) :
    p ^ m ∈ span_of_monomials τ symmetric_positive_definite_imaginary x m m S' := by
  induction m with
  | zero => simpa using one_mem_WL τ symmetric_positive_definite_imaginary x
  | succ m ih =>
    rw [pow_succ]
    exact set_closed_under_multiplication_monomial_span_algebraic_closure τ symmetric_positive_definite_imaginary x ih hp

theorem coordinate_function_in_set {E : ℕ} {S' : Finset (Fin n)} (j : Fin 8) :
    (fun u : symmetric_positive_definite_imaginary => ((x u j : ℤ) : ℂ)) ∈ span_of_monomials τ symmetric_positive_definite_imaginary x 1 E S' := by
  have h := gen_mem_span τ symmetric_positive_definite_imaginary x (S' := S') (D := 1) (E := E) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => Nat.zero_le _)
  convert h using 1
  funext u
  simp [mono, monomial_product_monomial_span_quadratic_relation, Pi.single_apply]

theorem coordinate_times_tau_in_set {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n) (hk : k ∈ S') :
    (fun u : symmetric_positive_definite_imaginary => ((x u j : ℤ) : ℂ) * τ u k) ∈ span_of_monomials τ symmetric_positive_definite_imaginary x 1 1 S' := by
  have h := gen_mem_span τ symmetric_positive_definite_imaginary x (S' := S') (D := 1) (E := 1) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) (Pi.single k 1)
    (fun l hl => by
      have : l ≠ k := fun h => hl (h ▸ hk)
      simp [this])
    (fun l => by
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl])
  convert h using 1
  funext u
  simp [mono, monomial_product_monomial_span_quadratic_relation, Pi.single_apply]

theorem coordinate_times_tau_general {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n)
    (hk : k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ symmetric_positive_definite_imaginary, τ u k = w) :
    (fun u : symmetric_positive_definite_imaginary => ((x u j : ℤ) : ℂ) * τ u k) ∈ span_of_monomials τ symmetric_positive_definite_imaginary x 1 1 S' := by
  rcases hk with hk | ⟨w, hw⟩
  · exact coordinate_times_tau_in_set τ symmetric_positive_definite_imaginary x j k hk
  · have h := Submodule.smul_mem _ w (coordinate_function_in_set τ symmetric_positive_definite_imaginary x (E := 1) (S' := S') j)
    convert h using 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hw u u.2, mul_comm]

theorem mono_factor_out_tau (β : Fin 8 → ℕ) (a : Fin n → ℕ) (v : Fin n) (u : ℂ) :
    mono τ x β a u = mono τ x β (Function.update a v 0) u * τ u v ^ (a v) := by
  unfold mono
  rw [Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ a k),
    Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ Function.update a v 0 k)]
  have h : ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ Function.update a v 0 k =
      ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ a k := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (by simpa using hk)]
  rw [h]
  simp only [Function.update_self, pow_zero, one_mul]
  ring

theorem quadratic_relation_decomposition {S' : Finset (Fin n)} (v : Fin n) {p p' p'' : symmetric_positive_definite_imaginary → ℂ}
    (hp : p ∈ span_of_monomials τ symmetric_positive_definite_imaginary x 1 1 S') (hp' : p' ∈ span_of_monomials τ symmetric_positive_definite_imaginary x 1 1 S') (hp'' : p'' ∈ span_of_monomials τ symmetric_positive_definite_imaginary x 1 1 S')
    (hrel : ∀ u : symmetric_positive_definite_imaginary, p u * τ u v ^ 2 = p' u * τ u v + p'' u) (m : ℕ) :
    ∃ A ∈ span_of_monomials τ symmetric_positive_definite_imaginary x m m S', ∃ B ∈ span_of_monomials τ symmetric_positive_definite_imaginary x m m S',
      ∀ u : symmetric_positive_definite_imaginary, p u ^ m * τ u v ^ m = A u + B u * τ u v := by
  induction m with
  | zero =>
    refine ⟨1, one_mem_WL τ symmetric_positive_definite_imaginary x, 0, Submodule.zero_mem _, fun u => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨A, hA, B, hB, hAB⟩ := ih
    refine ⟨B * p'', set_closed_under_multiplication_monomial_span_algebraic_closure τ symmetric_positive_definite_imaginary x hB hp'', A * p + B * p',
      Submodule.add_mem _ (set_closed_under_multiplication_monomial_span_algebraic_closure τ symmetric_positive_definite_imaginary x hA hp) (set_closed_under_multiplication_monomial_span_algebraic_closure τ symmetric_positive_definite_imaginary x hB hp'), fun u => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply]
    linear_combination (p u * τ u v) * hAB u + B u * hrel u

theorem submodule_rank_bound_monomial_span_algebraic_closure (V W : Submodule ℂ (symmetric_positive_definite_imaginary → ℂ)) (c valuation_bound_polynomial_eval_matrix_transcendence : symmetric_positive_definite_imaginary → ℂ) (hc : ∀ u, c u ≠ 0)
    (h : V.map (LinearMap.mulLeft ℂ c) ≤ W ⊔ W.map (LinearMap.mulLeft ℂ valuation_bound_polynomial_eval_matrix_transcendence)) :
    Module.finrank ℂ V ≤ 2 * Module.finrank ℂ W := by
  have hinj : Function.Injective (LinearMap.mulLeft ℂ c) := by
    intro f g hfg
    funext u
    have := congrFun hfg u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply] at this
    exact mul_left_cancel₀ (hc u) this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj V)]
  calc Module.finrank ℂ (V.map (LinearMap.mulLeft ℂ c))
      ≤ Module.finrank ℂ ↥(W ⊔ W.map (LinearMap.mulLeft ℂ valuation_bound_polynomial_eval_matrix_transcendence)) := Submodule.finrank_mono h
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ valuation_bound_polynomial_eval_matrix_transcendence)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ W :=
        Nat.add_le_add_left (Submodule.finrank_map_le _ _) _
    _ = 2 * Module.finrank ℂ W := by ring

theorem finrank_sum_bound {ι : Type} [DecidableEq ι] (s : Finset ι) (N : ι → Submodule ℂ (symmetric_positive_definite_imaginary → ℂ)) :
    ∀ V : Submodule ℂ (symmetric_positive_definite_imaginary → ℂ), V ≤ ⨆ i ∈ s, N i →
      Module.finrank ℂ V ≤ ∑ i ∈ s, Module.finrank ℂ (N i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro V hV
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, le_bot_iff] at hV
    subst hV
    simp
  | insert a s ha ih =>
    intro V hV
    rw [Finset.iSup_insert] at hV
    rw [Finset.sum_insert ha]
    calc Module.finrank ℂ V ≤ Module.finrank ℂ ↥(N a ⊔ ⨆ i ∈ s, N i) := Submodule.finrank_mono hV
      _ ≤ Module.finrank ℂ (N a) + Module.finrank ℂ ↥(⨆ i ∈ s, N i) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ _ := Nat.add_le_add_left (ih _ le_rfl) _

theorem function_space_finrank_bound (D E : ℕ) (S' : Finset (Fin n)) :
    Module.finrank ℂ (span_of_monomials τ symmetric_positive_definite_imaginary x D E S') ≤
      (E + 1) ^ S'.card * Module.finrank ℂ (span_of_monomials τ symmetric_positive_definite_imaginary x D 0 ∅) := by
  classical
  let A : Finset (Fin n → ℕ) :=
    Fintype.piFinset (fun k => if k ∈ S' then Finset.range (E + 1) else {0})
  let N : (Fin n → ℕ) → Submodule ℂ (symmetric_positive_definite_imaginary → ℂ) := fun a =>
    (span_of_monomials τ symmetric_positive_definite_imaginary x D 0 ∅).map (LinearMap.mulLeft ℂ (fun u : symmetric_positive_definite_imaginary => ∏ k, τ u k ^ a k))
  have hle : span_of_monomials τ symmetric_positive_definite_imaginary x D E S' ≤ ⨆ a ∈ A, N a := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, hβ, a, ha, h_root_set, rfl⟩
    have h_succ_le_pow_two : a ∈ A := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hk : k ∈ S'
      · simp only [hk, if_true, Finset.mem_range]
        exact Nat.lt_succ_of_le (h_root_set k)
      · simp only [hk, if_false, Finset.mem_singleton]
        exact ha k hk
    refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem h_succ_le_pow_two ?_)
    refine ⟨fun u : symmetric_positive_definite_imaginary => mono τ x β 0 (u : ℂ),
      gen_mem_span τ symmetric_positive_definite_imaginary x β hβ 0 (fun _ _ => rfl) (fun _ => le_refl _), ?_⟩
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, mono, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one]
    ring
  calc Module.finrank ℂ (span_of_monomials τ symmetric_positive_definite_imaginary x D E S') ≤ ∑ a ∈ A, Module.finrank ℂ (N a) :=
        finrank_sum_bound symmetric_positive_definite_imaginary A N _ hle
    _ ≤ ∑ _a ∈ A, Module.finrank ℂ (span_of_monomials τ symmetric_positive_definite_imaginary x D 0 ∅) :=
        Finset.sum_le_sum (fun a _ => Submodule.finrank_map_le _ _)
    _ = A.card * Module.finrank ℂ (span_of_monomials τ symmetric_positive_definite_imaginary x D 0 ∅) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (E + 1) ^ S'.card * Module.finrank ℂ (span_of_monomials τ symmetric_positive_definite_imaginary x D 0 ∅) := by
        congr 1
        rw [Fintype.card_piFinset]
        have hc : ∀ k, (if k ∈ S' then Finset.range (E + 1) else ({0} : Finset ℕ)).card =
            if k ∈ S' then E + 1 else 1 := by
          intro k
          split_ifs <;> simp
        simp only [hc]
        rw [Fintype.prod_ite_mem, Finset.prod_const]

theorem integral_step_zero_fn (a b : ℤ) (t : ℂ) (ht : 0 < t.im) (h : (a : ℂ) * t + b = 0) : a = 0 ∧ b = 0 := by
  have hasFDeriv_im_of_hasDerivAt : (a : ℝ) * t.im = 0 := by simpa using congrArg Complex.im h
  have ha : a = 0 := by
    rcases mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt with h1 | h1
    · exact_mod_cast h1
    · linarith
  subst ha
  refine ⟨rfl, ?_⟩
  simpa using h

end

end abc_analytic_foundation.H.monomial_span_algebraic_closure

namespace abc_analytic_foundation.H

open abc_analytic_foundation.H.monomial_span_algebraic_closure

theorem finrank_insert_bound_under_quadratic_relation : finrank_insert_bound := by
  intro n τ symmetric_positive_definite_imaginary x S' v D E hq
  obtain ⟨p, p', p'', hp, hp', hp'', kernel_nonzero, hrel⟩ := hq
  refine submodule_rank_bound_monomial_span_algebraic_closure symmetric_positive_definite_imaginary _ (span_of_monomials τ symmetric_positive_definite_imaginary x (D + E) (2 * E) S') (p ^ E) (fun u : symmetric_positive_definite_imaginary => τ u v)
    (fun u => pow_ne_zero _ (kernel_nonzero u)) ?_
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨β, hβ, a, ha, h_root_set, rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := quadratic_relation_decomposition τ symmetric_positive_definite_imaginary x v hp hp' hp'' hrel (a v)
  have hm : a v ≤ E := h_root_set v
  set g' : symmetric_positive_definite_imaginary → ℂ := fun u => mono τ x β (Function.update a v 0) (u : ℂ) with hg'
  have g_in_span : g' ∈ span_of_monomials τ symmetric_positive_definite_imaginary x D E S' := by
    refine gen_mem_span τ symmetric_positive_definite_imaginary x β hβ _ (fun k hk => ?_) (fun k => ?_)
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]
        exact ha k (by simp [hkv, hk])
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]; exact h_root_set k
  have h_mul_ne_zero_2 := graded_algebra_pow τ symmetric_positive_definite_imaginary x hp (E - a v)
  have h1 : g' * p ^ (E - a v) * A ∈ span_of_monomials τ symmetric_positive_definite_imaginary x (D + E) (2 * E) S' :=
    set_membership_respects_parameters τ symmetric_positive_definite_imaginary x (set_closed_under_multiplication_monomial_span_algebraic_closure τ symmetric_positive_definite_imaginary x (set_closed_under_multiplication_monomial_span_algebraic_closure τ symmetric_positive_definite_imaginary x g_in_span h_mul_ne_zero_2) hA) (by omega) (by omega)
  have h2 : g' * p ^ (E - a v) * B ∈ span_of_monomials τ symmetric_positive_definite_imaginary x (D + E) (2 * E) S' :=
    set_membership_respects_parameters τ symmetric_positive_definite_imaginary x (set_closed_under_multiplication_monomial_span_algebraic_closure τ symmetric_positive_definite_imaginary x (set_closed_under_multiplication_monomial_span_algebraic_closure τ symmetric_positive_definite_imaginary x g_in_span h_mul_ne_zero_2) hB) (by omega) (by omega)
  have heq : (LinearMap.mulLeft ℂ (p ^ E)) (fun u : symmetric_positive_definite_imaginary => mono τ x β a (u : ℂ)) =
      g' * p ^ (E - a v) * A + (LinearMap.mulLeft ℂ (fun u : symmetric_positive_definite_imaginary => τ u v)) (g' * p ^ (E - a v) * B) := by
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hg']
    rw [mono_factor_out_tau τ x β a v]
    have house_pow_le_pow_house : p u ^ E = p u ^ (E - a v) * p u ^ a v := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [house_pow_le_pow_house]
    linear_combination (mono τ x β (Function.update a v 0) (u : ℂ) * p u ^ (E - a v)) * hAB u
  rw [SetLike.mem_coe, Submodule.mem_comap, heq]
  exact Submodule.add_mem_sup h1 (Submodule.mem_map_of_mem h2)

theorem sufficient_condition_implies_quadratic_relation : sufficient_condition_monomial_span_quadratic_relation := by
  intro n τ symmetric_positive_definite_imaginary x s i k v S' ratio_le_sum_cross hasFDeriv_im_of_hasDerivAt hrel aeval_homogeneous_scalar_mul_polynomial_kernel_quotient hk hi
  have zero_adjoined_range : ∀ a b : Fin 2, (fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) a b : ℤ) : ℂ)) ∈ span_of_monomials τ symmetric_positive_definite_imaginary x 1 1 S' :=
    fun a b => coordinate_function_in_set τ symmetric_positive_definite_imaginary x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩
  have h_weighted_bound_4 : ∀ (a b : Fin 2) (w : Fin n), (w ∈ S' ∨ ∃ c : ℂ, ∀ u ∈ symmetric_positive_definite_imaginary, τ u w = c) →
      (fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) a b : ℤ) : ℂ) * τ u w) ∈ span_of_monomials τ symmetric_positive_definite_imaginary x 1 1 S' :=
    fun a b w hw => coordinate_times_tau_general τ symmetric_positive_definite_imaginary x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩ w hw
  by_cases hik : i = k
  ·
    subst hik
    have tendsto_v : v = i := by rcases ratio_le_sum_cross with h | h <;> exact h
    subst tendsto_v
    refine ⟨fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 1 0 : ℤ) : ℂ),
      fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 0 0 : ℤ) : ℂ) - ((extract_2x2_block s (x u) 1 1 : ℤ) : ℂ),
      fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 0 1 : ℤ) : ℂ), zero_adjoined_range 1 0, Submodule.sub_mem _ (zero_adjoined_range 0 0) (zero_adjoined_range 1 1),
      zero_adjoined_range 0 1, ?_, ?_⟩
    · intro u h0
      have hr := (hrel u u.2).2
      have k_nonneg_2 : ((extract_2x2_block s (x u) 1 0 : ℤ) : ℂ) = 0 := h0
      have hc : extract_2x2_block s (x u) 1 0 = 0 := by exact_mod_cast k_nonneg_2
      rw [k_nonneg_2] at hr
      have h' : ((extract_2x2_block s (x u) 0 0 - extract_2x2_block s (x u) 1 1 : ℤ) : ℂ) * τ u v + ((extract_2x2_block s (x u) 0 1 : ℤ) : ℂ) = 0 := by
        push_cast
        linear_combination hr
      obtain ⟨matrix_det_norm_lower_bound, hb⟩ := integral_step_zero_fn _ _ _ (hasFDeriv_im_of_hasDerivAt u u.2).1 h'
      apply aeval_homogeneous_scalar_mul_polynomial_kernel_quotient rfl u u.2
      refine ⟨extract_2x2_block s (x u) 0 0, ?_⟩
      rw [Matrix.scalar_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hc, hb]
      omega
    · intro u
      have hr := (hrel u u.2).2
      simp only
      linear_combination -hr
  · rcases ratio_le_sum_cross with rfl | rfl
    ·
      have orthogonality_condition := hi hik rfl
      refine ⟨(fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 0 0 : ℤ) : ℂ)) - (fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 1 0 : ℤ) : ℂ) * τ u k),
        (fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 1 1 : ℤ) : ℂ) * τ u k) - (fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.sub_mem _ (zero_adjoined_range 0 0) (h_weighted_bound_4 1 0 k orthogonality_condition),
        Submodule.sub_mem _ (h_weighted_bound_4 1 1 k orthogonality_condition) (zero_adjoined_range 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.sub_apply] at h0
        have h' : ((-extract_2x2_block s (x u) 1 0 : ℤ) : ℂ) * τ u k + ((extract_2x2_block s (x u) 0 0 : ℤ) : ℂ) = 0 := by
          push_cast
          linear_combination h0
        obtain ⟨hc, ha⟩ := integral_step_zero_fn _ _ _ (hasFDeriv_im_of_hasDerivAt u u.2).2 h'
        have det_bound_divisibility := (hrel u u.2).1
        rw [Matrix.det_fin_two] at det_bound_divisibility
        have hc' : extract_2x2_block s (x u) 1 0 = 0 := by omega
        rw [ha, hc'] at det_bound_divisibility
        simp at det_bound_divisibility
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.sub_apply, Pi.zero_apply, add_zero]
        linear_combination τ u v * hr
    ·
      have hic := hk hik rfl
      refine ⟨(fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 1 0 : ℤ) : ℂ) * τ u i) + (fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 1 1 : ℤ) : ℂ)),
        (fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 0 0 : ℤ) : ℂ) * τ u i) + (fun u : symmetric_positive_definite_imaginary => ((extract_2x2_block s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.add_mem _ (h_weighted_bound_4 1 0 i hic) (zero_adjoined_range 1 1),
        Submodule.add_mem _ (h_weighted_bound_4 0 0 i hic) (zero_adjoined_range 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.add_apply] at h0
        obtain ⟨hc, hd⟩ := integral_step_zero_fn _ _ _ (hasFDeriv_im_of_hasDerivAt u u.2).1 h0
        have det_bound_divisibility := (hrel u u.2).1
        rw [Matrix.det_fin_two, hc, hd] at det_bound_divisibility
        simp at det_bound_divisibility
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.add_apply, Pi.zero_apply, add_zero]
        linear_combination -(τ u v) * hr

end abc_analytic_foundation.H
