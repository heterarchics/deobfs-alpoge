import Mathlib
import Proofs.local_field_compatibility
set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Polynomial
section
variable {p : ℕ} (e : Loc p)

theorem valuation_sub_triangle_ineq (x y : ℂ) : e.v.ν (x - y) ≤ max (e.v.ν x) (e.v.ν y) := by
  have h := e.v.le_add_dup x (-y)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at h

theorem valuation_strict_dominance_p_adic_valuation_galois_2 {x y : ℂ} (h : e.v.ν y < e.v.ν x) : e.v.ν (x + y) = e.v.ν x := by
  apply le_antisymm
  · exact (e.v.le_add_dup x y).trans (max_le le_rfl h.le)
  · have h2 : e.v.ν x ≤ max (e.v.ν (x + y)) (e.v.ν y) := by
      have := valuation_sub_triangle_ineq e (x + y) y
      rwa [add_sub_cancel_right] at this
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

theorem valuation_unequal_max {x y : ℂ} (h : e.v.ν x ≠ e.v.ν y) :
    e.v.ν (x + y) = max (e.v.ν x) (e.v.ν y) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [add_comm, valuation_strict_dominance_p_adic_valuation_galois_2 e h1, max_eq_right h1.le]
  · rw [valuation_strict_dominance_p_adic_valuation_galois_2 e h1, max_eq_left h1.le]

theorem valuation_finset_sum_bound {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) ≤ B) → e.v.ν (∑ i ∈ s, t i) ≤ B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (e.v.le_add_dup _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem valuation_nat_bound_p_adic_valuation_galois_2 (n : ℕ) : e.v.ν (n : ℂ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (e.v.le_add_dup _ _).trans (max_le ih (by simp))

theorem valuation_int_bound (n : ℤ) : e.v.ν (n : ℂ) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact_mod_cast valuation_nat_bound_p_adic_valuation_galois_2 e m
  · push_cast; rw [AbsoluteValue.map_neg]; exact valuation_nat_bound_p_adic_valuation_galois_2 e m

theorem valuation_of_prime : e.v.ν (p : ℂ) = (p : ℝ)⁻¹ := e.v.hp.2

theorem valuation_of_prime_pos : 0 < e.v.ν (p : ℂ) := by
  rw [valuation_of_prime e]; exact inv_pos.2 (by exact_mod_cast e.v.hp.1.pos)

theorem valuation_of_prime_lt_one : e.v.ν (p : ℂ) < 1 := by
  rw [valuation_of_prime e]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)

theorem valuation_of_coprime_nat_p_adic_valuation_galois_2 (n : ℕ) (h : n.Coprime p) : e.v.ν (n : ℂ) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 h
  have h1 : ((u : ℂ) * n + (w : ℂ) * p) = 1 := by exact_mod_cast huw
  apply le_antisymm (valuation_nat_bound_p_adic_valuation_galois_2 e n)
  have h2 := e.v.le_add_dup ((u : ℂ) * n) ((w : ℂ) * p)
  rw [h1, AbsoluteValue.map_one, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at h2
  have h3 : e.v.ν (w : ℂ) * e.v.ν (p : ℂ) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (e.v.ν.nonneg _) (valuation_int_bound e w)) (valuation_of_prime_lt_one e)
  rcases le_max_iff.1 h2 with h4 | h4
  · exact le_trans h4 (mul_le_of_le_one_left (e.v.ν.nonneg _) (valuation_int_bound e u))
  · exact absurd h4 (not_le.2 h3)

theorem mem_ring_of_int_iff_valuation_le_one (a : e.K) : a ∈ e.W ↔ e.v.ν (a : ℂ) ≤ 1 := by
  unfold Loc.W; rw [ValuationSubring.mem_comap]; exact e.valuation_power_set_bound _

theorem valuation_of_unit (b : e.W) (hb : IsUnit b) : e.v.ν ((b : e.K) : ℂ) = 1 := by
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  have h0 : ((b : e.K) : ℂ) * ((c : e.K) : ℂ) = 1 := by
    have := congrArg (fun x : e.W => ((x : e.K) : ℂ)) hc
    simpa using this
  have h1 : e.v.ν ((b : e.K) : ℂ) * e.v.ν ((c : e.K) : ℂ) = 1 := by
    rw [← AbsoluteValue.map_mul, h0, AbsoluteValue.map_one]
  have hb1 := (mem_ring_of_int_iff_valuation_le_one e b).1 b.2
  have hc1 := (mem_ring_of_int_iff_valuation_le_one e c).1 c.2
  have corollary_Q := e.v.ν.nonneg ((b : e.K) : ℂ)
  have hc0 := e.v.ν.nonneg ((c : e.K) : ℂ)
  apply le_antisymm hb1
  nlinarith

theorem prime_coercion_compat : ((p : e.W) : e.K) = (p : e.K) := by simp

theorem valuation_of_integral_nonzero_is_power (hW : loc_global_hypotheses) (a : e.W) (ha : a ≠ 0) :
    ∃ n : ℕ, e.v.ν ((a : e.K) : ℂ) = e.v.ν (p : ℂ) ^ n := by
  classical
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have norm_pos_x : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext; rw [prime_coercion_compat e]; exact e.hϖ
  rw [norm_pos_x] at hmax
  have hmem : ∀ n : ℕ, ∀ x : e.W, x ∈ ((Ideal.span {(p : e.W)}) ^ n • ⊤ : Submodule e.W e.W) ↔
      ∃ b : e.W, b * (p : e.W) ^ n = x := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hex : ∃ n : ℕ, ¬ ∃ b : e.W, b * (p : e.W) ^ n = a := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    apply ha
    apply hc.toIsHausdorff.haus'
    intro n
    rw [SModEq.zero, hmem]
    exact kernel_nonzero n
  have reduce_polynomial_identity_to_S : ∃ m, (∃ b : e.W, b * (p : e.W) ^ m = a) ∧ ¬ ∃ b : e.W, b * (p : e.W) ^ (m + 1) = a := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    obtain ⟨n, hn⟩ := hex
    have cubic_diophantine_bound_for_helper_fn : ∀ n : ℕ, ∃ b : e.W, b * (p : e.W) ^ n = a := by
      intro n
      induction n with
      | zero => exact ⟨a, by simp⟩
      | succ n ih => exact kernel_nonzero n ih
    exact hn (cubic_diophantine_bound_for_helper_fn n)
  obtain ⟨m, ⟨b, hb⟩, hnot⟩ := reduce_polynomial_identity_to_S
  have hbu : IsUnit b := by
    rw [← IsLocalRing.notMem_maximalIdeal, hmax, Ideal.mem_span_singleton']
    rintro ⟨c, hc'⟩
    apply hnot
    refine ⟨c, ?_⟩
    rw [← hb, ← hc', mul_assoc, ← pow_succ']
  subst hb
  refine ⟨m, ?_⟩
  have := valuation_of_unit e b hbu
  push_cast
  rw [AbsoluteValue.map_mul, this, one_mul, AbsoluteValue.map_pow]

theorem valuation_of_field_nonzero_is_power (hW : loc_global_hypotheses) (a : e.K) (ha : a ≠ 0) :
    ∃ k : ℤ, e.v.ν (a : ℂ) = e.v.ν (p : ℂ) ^ k := by
  rcases e.W.mem_or_inv_mem a with h | h
  · have h0 : (⟨a, h⟩ : e.W) ≠ 0 := fun h0 => ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := valuation_of_integral_nonzero_is_power e hW ⟨a, h⟩ h0
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  · have h0 : (⟨a⁻¹, h⟩ : e.W) ≠ 0 := fun h0 => inv_ne_zero ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := valuation_of_integral_nonzero_is_power e hW ⟨a⁻¹, h⟩ h0
    refine ⟨-(n : ℤ), ?_⟩
    have h1 : e.v.ν ((a⁻¹ : e.K) : ℂ) = (e.v.ν (a : ℂ))⁻¹ := by
      rw [Subfield.coe_inv, map_inv₀]
    rw [zpow_neg, zpow_natCast, ← hn]
    change _ = (e.v.ν ((a⁻¹ : e.K) : ℂ))⁻¹
    rw [h1, inv_inv]

theorem root_of_valuation_eq_prime_has_val_in_unit_interval (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ)) :
    0 < e.v.ν w ∧ e.v.ν w < 1 := by
  have hp1 := valuation_of_prime_lt_one e
  have hp0 := valuation_of_prime_pos e
  refine ⟨?_, ?_⟩
  · rcases (e.v.ν.nonneg w).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hε.ne'] at hw; linarith
  · by_contra h
    push Not at h
    have : 1 ≤ e.v.ν w ^ ε := one_le_pow₀ h
    linarith

theorem valuation_exponents_unique_below_epsilon (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    (a b : ℂ) (ha : a ∈ e.K) (hb : b ∈ e.K) (ha0 : a ≠ 0) (corollary_Q : b ≠ 0) (i j : ℕ) (hi : i < ε)
    (hj : j < ε) (h : e.v.ν (a * w ^ i) = e.v.ν (b * w ^ j)) : i = j := by
  obtain ⟨k, hk⟩ := valuation_of_field_nonzero_is_power e hW ⟨a, ha⟩ (fun h0 => ha0 (by simpa using congrArg Subtype.val h0))
  obtain ⟨l, hl⟩ := valuation_of_field_nonzero_is_power e hW ⟨b, hb⟩ (fun h0 => corollary_Q (by simpa using congrArg Subtype.val h0))
  obtain ⟨h0, h1⟩ := root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε w hw
  change e.v.ν a = _ at hk
  change e.v.ν b = _ at hl
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    hk, hl, ← hw] at h
  have key : ∀ (m : ℤ) (n : ℕ), (e.v.ν w ^ ε) ^ m * e.v.ν w ^ n = e.v.ν w ^ ((ε : ℤ) * m + n) := by
    intro m n
    rw [zpow_add₀ h0.ne', zpow_mul, zpow_natCast, zpow_natCast]
  rw [key, key] at h
  have h2 := zpow_right_injective₀ h0 h1.ne h
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hj' : (j : ℤ) < ε := by exact_mod_cast hj
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have exists_compatible_beta : k = l := by
    rcases lt_trichotomy k l with hlt | heq | hgt
    · exfalso
      have : (ε : ℤ) * k ≤ ε * l - ε := by nlinarith
      linarith
    · exact heq
    · exfalso
      have : (ε : ℤ) * l ≤ ε * k - ε := by nlinarith
      linarith
  subst exists_compatible_beta
  have : (i : ℤ) = j := by linarith
  exact_mod_cast this

theorem distinct_valuation_sum_bound {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i ≠ 0 → t j ≠ 0 → e.v.ν (t i) ≠ e.v.ν (t j)) →
      (∀ j ∈ s, e.v.ν (t j) ≤ e.v.ν (∑ i ∈ s, t i)) ∧
        ((∑ i ∈ s, t i) = 0 ∨ ∃ j ∈ s, e.v.ν (∑ i ∈ s, t i) = e.v.ν (t j)) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih hd
    have ih' := ih (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha]
    by_cases hypotheses_imply_all_satisfying : t a = 0
    · rw [hypotheses_imply_all_satisfying, zero_add]
      refine ⟨?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [hypotheses_imply_all_satisfying, AbsoluteValue.map_zero]; exact e.v.ν.nonneg _
        · exact ih'.1 j hj
      · rcases ih'.2 with h | ⟨j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, h⟩
    · by_cases hS : (∑ i ∈ s, t i) = 0
      · rw [hS, add_zero]
        refine ⟨?_, Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩⟩
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · have := ih'.1 j hj
          rw [hS, AbsoluteValue.map_zero] at this
          exact this.trans (e.v.ν.nonneg _)
      · obtain ⟨j, hj, h_mem_filter_10⟩ := ih'.2.resolve_left hS
        have hj0 : t j ≠ 0 := by
          intro h0
          apply hS
          have : e.v.ν (∑ i ∈ s, t i) = 0 := by rw [h_mem_filter_10, h0, AbsoluteValue.map_zero]
          exact e.v.ν.eq_zero.1 this
        have h_val_lt_one_2 : a ≠ j := fun h => ha (h ▸ hj)
        have kernel_nonzero : e.v.ν (t a) ≠ e.v.ν (∑ i ∈ s, t i) := by
          rw [h_mem_filter_10]
          exact hd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) h_val_lt_one_2 hypotheses_imply_all_satisfying hj0
        have hmax := valuation_unequal_max e kernel_nonzero
        refine ⟨?_, Or.inr ?_⟩
        · intro i hi
          rw [hmax]
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact le_max_left _ _
          · exact (ih'.1 i hi).trans (le_max_right _ _)
        · rcases le_total (e.v.ν (t a)) (e.v.ν (∑ i ∈ s, t i)) with h | h
          · exact ⟨j, Finset.mem_insert_of_mem hj, by rw [hmax, max_eq_right h, h_mem_filter_10]⟩
          · exact ⟨a, Finset.mem_insert_self a s, by rw [hmax, max_eq_left h]⟩

theorem distinct_valuation_polynomial_sum_bound (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (c : ι → ℂ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) (hfl : ∀ i ∈ s, f i < ε) (hc : ∀ i ∈ s, c i ∈ e.K) :
    (∀ j ∈ s, e.v.ν (c j * w ^ f j) ≤ e.v.ν (∑ i ∈ s, c i * w ^ f i)) ∧
      ((∑ i ∈ s, c i * w ^ f i) = 0 ∨
        ∃ j ∈ s, e.v.ν (∑ i ∈ s, c i * w ^ f i) = e.v.ν (c j * w ^ f j)) := by
  apply distinct_valuation_sum_bound e (fun i => c i * w ^ f i) s
  intro i hi j hj hij hti main_theorem_conjugation_vanishing heq
  have hci : c i ≠ 0 := fun h0 => hti (by simp [h0])
  have hcj : c j ≠ 0 := fun h0 => main_theorem_conjugation_vanishing (by simp [h0])
  exact hij (hf i hi j hj (valuation_exponents_unique_below_epsilon e hW ε hε w hw (c i) (c j) (hc i hi) (hc j hj) hci hcj (f i) (f j)
    (hfl i hi) (hfl j hj) heq))

theorem minpoly_of_radical_is_binomial (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (A : Type) [Field A] [Algebra A ℂ]
    (hA : ∀ a : A, algebraMap A ℂ a ∈ e.K) (w : ℂ) (hw : w ^ ε = p) :
    minpoly A w = X ^ ε - C (p : A) := by
  have remaining_component : e.v.ν w ^ ε = e.v.ν (p : ℂ) := by rw [← AbsoluteValue.map_pow, hw]
  have homogeneous_form_eval_diophantine_approximation_main_2 : aeval w (X ^ ε - C (p : A)) = 0 := by simp [hw]
  have hmo : (X ^ ε - C (p : A)).Monic := monic_X_pow_sub_C _ hε.ne'
  have hint : IsIntegral A w := ⟨_, hmo, by rw [← aeval_def]; exact homogeneous_form_eval_diophantine_approximation_main_2⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmo (minpoly.dvd A w homogeneous_form_eval_diophantine_approximation_main_2) ?_).symm
  rw [natDegree_X_pow_sub_C]
  by_contra hlt
  push Not at hlt
  have h0 : aeval w (minpoly A w) = 0 := minpoly.aeval A w
  rw [aeval_eq_sum_range] at h0
  simp_rw [Algebra.smul_def] at h0
  have h3 := (distinct_valuation_polynomial_sum_bound e hW ε hε w remaining_component (Finset.range ((minpoly A w).natDegree + 1)) id
    (fun i => algebraMap A ℂ ((minpoly A w).coeff i)) (fun i _ j _ h => h)
    (fun i hi => by rw [Finset.mem_range] at hi; show i < ε; omega) (fun i _ => hA _)).1
    (minpoly A w).natDegree (by simp)
  simp only [id_eq] at h3
  rw [h0] at h3
  have hc : (minpoly A w).coeff (minpoly A w).natDegree = 1 := minpoly.monic hint
  rw [hc, map_one, one_mul, AbsoluteValue.map_zero, AbsoluteValue.map_pow] at h3
  exact absurd h3 (not_le.2 (pow_pos (root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε w remaining_component).1 _))

theorem root_of_unity_in_K (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) {ζ : ℂ} (hζ : ζ ^ ε = 1) : ζ ∈ e.K := by
  rw [e.hK.2]
  intro δ hδ
  refine ⟨ζ, Subfield.subset_closure ⟨ε, ?_, hζ⟩, by simpa using hδ⟩
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp))

end

theorem all_eps_th_roots_differ_by_primitive_root (ε : ℕ) (hε : 0 < ε) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ ε) {v0 c : ℂ}
    (cons_le_sum_pairs : v0 ^ ε = c) (hp0 : c ≠ 0) (y : ℂ) (hy : y ^ ε = c) : ∃ i < ε, y = ζ ^ i * v0 := by
  have boolean_component_weight : v0 ≠ 0 := by rintro rfl; rw [zero_pow hε.ne'] at cons_le_sum_pairs; exact hp0 cons_le_sum_pairs.symm
  have : NeZero ε := ⟨hε.ne'⟩
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := y / v0) (by rw [div_pow, hy, cons_le_sum_pairs, div_self hp0])
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ boolean_component_weight]⟩


section
variable {p : ℕ} (e : Loc p)

theorem fixed_by_all_autos_implies_in_intermediate_field (hG : torus_fourier_theta_series) (F' : IntermediateField e.K ℂ) [Algebra.IsAlgebraic e.K F'] (x : ℂ)
    (hx : IsAlgebraic F' x) (h : ∀ τ : ℂ ≃+* ℂ, e.matroid_isomorphism τ → (∀ a ∈ F', τ a = a) → τ x = x) : x ∈ F' := by
  classical
  by_contra hn
  have hi : IsIntegral F' x := hx.isIntegral
  have hsep : (minpoly F' x).Separable := (minpoly.irreducible hi).separable
  have total_coeff_degree : (minpoly F' x).natDegree ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h1
    apply hn
    rw [← ha]
    exact a.2
  have hpos := minpoly.natDegree_pos hi
  have hcard : Fintype.card ((minpoly F' x).rootSet ℂ) = (minpoly F' x).natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hx' : x ∈ (minpoly F' x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hi, minpoly.aeval F' x⟩
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (α := (minpoly F' x).rootSet ℂ) (by omega) ⟨x, hx'⟩
  have hy' := y.2
  rw [mem_rootSet] at hy'
  obtain ⟨τ, hτ, tau_fixes_f, h_sum_elim⟩ := hG p e F' x y.1 inferInstance hx hy'.2
  apply hy
  apply Subtype.ext
  show y.1 = x
  rw [← h_sum_elim]
  exact h τ hτ tau_fixes_f

theorem fixed_by_all_autos_implies_in_base_field (hG : torus_fourier_theta_series) (x : ℂ) (hx : IsAlgebraic e.K x)
    (h : ∀ τ : ℂ ≃+* ℂ, e.matroid_isomorphism τ → (∀ a : e.K, τ a = a) → τ x = x) : x ∈ e.K := by
  have := fixed_by_all_autos_implies_in_intermediate_field e hG ⊥ x (hx.tower_top (L := (⊥ : IntermediateField e.K ℂ)))
    (fun τ hτ hF => h τ hτ (fun a => hF _ (IntermediateField.algebraMap_mem _ a)))
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 this
  rw [← ha]
  exact a.2

theorem bottom_adjoin_maps_into_base (a : (⊥ : IntermediateField e.K ℂ)) :
    algebraMap (⊥ : IntermediateField e.K ℂ) ℂ a ∈ e.K := by
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 a.2
  show (a : ℂ) ∈ e.K
  rw [← hb]
  exact b.2

theorem exists_autos_mapping_roots (hW : loc_global_hypotheses) (hG : torus_fourier_theta_series) (ε : ℕ) (hε : 0 < ε) (x y : ℂ) (hx : x ^ ε = p)
    (hy : y ^ ε = p) : ∃ τ : ℂ ≃+* ℂ, e.matroid_isomorphism τ ∧ (∀ a : e.K, τ a = a) ∧ τ x = y := by
  have hm := minpoly_of_radical_is_binomial e hW ε hε (⊥ : IntermediateField e.K ℂ) (bottom_adjoin_maps_into_base e) x hx
  have hxi : IsAlgebraic (⊥ : IntermediateField e.K ℂ) x := by
    refine ⟨X ^ ε - C (p : (⊥ : IntermediateField e.K ℂ)), (monic_X_pow_sub_C _ hε.ne').ne_zero, ?_⟩
    simp [hx]
  obtain ⟨τ, hτ, tau_fixes_f, h_sum_elim⟩ := hG p e ⊥ x y inferInstance hxi (by rw [hm]; simp [hy])
  exact ⟨τ, hτ, fun a => tau_fixes_f _ (IntermediateField.algebraMap_mem _ a), h_sum_elim⟩

theorem root_of_p_is_integral (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p) : IsIntegral e.K v0 := by
  refine ⟨X ^ ε - C (p : e.K), monic_X_pow_sub_C _ hε.ne', ?_⟩
  rw [← aeval_def]
  simp [cons_le_sum_pairs]

theorem power_basis_dim_equals_degree (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p) :
    (IntermediateField.adjoin.powerBasis (root_of_p_is_integral e ε hε v0 cons_le_sum_pairs)).dim = ε := by
  show (minpoly e.K v0).natDegree = ε
  rw [minpoly_of_radical_is_binomial e hW ε hε e.K (fun a => a.2) v0 cons_le_sum_pairs, natDegree_X_pow_sub_C]

theorem power_basis_expansion_p_adic_valuation_galois_2 {v0 : ℂ} (hx : IsIntegral e.K v0) (y : IntermediateField.adjoin e.K {v0}) :
    (y : ℂ) = ∑ i : Fin (IntermediateField.adjoin.powerBasis hx).dim,
      (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ) := by
  conv_lhs => rw [← (IntermediateField.adjoin.powerBasis hx).basis.sum_repr y]
  rw [IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_smul, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.coe_pow, IntermediateField.AdjoinSimple.coe_gen, Algebra.smul_def]
  rfl

theorem base_field_in_adjoin (v0 b : ℂ) (hb : b ∈ e.K) : b ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.algebraMap_mem _ (⟨b, hb⟩ : e.K)

theorem generator_in_adjoin_p_adic_valuation_galois_2 (v0 : ℂ) : v0 ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.mem_adjoin_simple_self (F := e.K) (α := v0)

theorem valuation_of_power_basis_terms (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (nu_lt_one : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : IntermediateField.adjoin e.K {v0}) :
    (∀ i, e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))
        ≤ e.v.ν (y : ℂ)) ∧
      ((y : ℂ) = 0 ∨ ∃ i, e.v.ν (y : ℂ) =
        e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))) := by
  classical
  have h := distinct_valuation_polynomial_sum_bound e hW ε hε v0 nu_lt_one Finset.univ
    (fun i : Fin (IntermediateField.adjoin.powerBasis hx).dim => (i : ℕ))
    (fun i => (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ))
    (fun i _ j _ h => Fin.ext h) (fun i _ => by rw [← hdim]; exact i.2)
    (fun i _ => ((IntermediateField.adjoin.powerBasis hx).basis.repr y i).2)
  rw [power_basis_expansion_p_adic_valuation_galois_2 e hx y]
  refine ⟨fun i => h.1 i (Finset.mem_univ i), ?_⟩
  rcases h.2 with h0 | ⟨j, -, hj⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj⟩

theorem valuation_is_power_of_nu_v0 (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (nu_lt_one : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (hy0 : y ≠ 0) :
    ∃ k : ℤ, e.v.ν y = e.v.ν v0 ^ k := by
  obtain ⟨-, h2⟩ := valuation_of_power_basis_terms e hW ε hε v0 nu_lt_one hx hdim ⟨y, hy⟩
  rcases h2 with h0 | ⟨i, hi⟩
  · exact absurd h0 hy0
  · have hc0 : ((IntermediateField.adjoin.powerBasis hx).basis.repr ⟨y, hy⟩ i : e.K) ≠ 0 := by
      intro h0
      apply hy0
      have : e.v.ν y = 0 := by
        change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = 0
        rw [hi, h0]
        simp
      exact e.v.ν.eq_zero.1 this
    obtain ⟨k, hk⟩ := valuation_of_field_nonzero_is_power e hW _ hc0
    refine ⟨(ε : ℤ) * k + ((i : ℕ) : ℤ), ?_⟩
    have h0 := (root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε v0 nu_lt_one).1
    change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = _
    rw [hi, AbsoluteValue.map_mul, AbsoluteValue.map_pow, hk, ← nu_lt_one, zpow_add₀ h0.ne', zpow_mul,
      zpow_natCast, zpow_natCast]

theorem small_valuation_bound (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (nu_lt_one : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 := by
  by_cases hy0 : y = 0
  · rw [hy0, AbsoluteValue.map_zero]
    exact e.v.ν.nonneg _
  obtain ⟨k, hk⟩ := valuation_is_power_of_nu_v0 e hW ε hε v0 nu_lt_one hx hdim y hy hy0
  obtain ⟨h0, h_coeff_eq_15⟩ := root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε v0 nu_lt_one
  rw [hk] at h1 ⊢
  have from_membership : 1 ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (1 : ℝ) ≤ e.v.ν v0 ^ k := one_le_zpow_of_nonpos₀ h0 h_coeff_eq_15.le (by omega)
    linarith
  calc e.v.ν v0 ^ k ≤ e.v.ν v0 ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ h0 h_coeff_eq_15.le from_membership
    _ = e.v.ν v0 := zpow_one _

theorem auto_close_under_valuation (hW : loc_global_hypotheses) (τ : ℂ ≃+* ℂ) (hτ : e.matroid_isomorphism τ) (h_quaternion_member : ∀ a : e.K, τ a = a) (y : ℂ)
    (hy : e.v.ν y ≤ 1) : e.v.ν (τ y - y) < 1 := by
  obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨y, (e.valuation_power_set_bound y).2 hy⟩
  have h1 : e.v.ν (y - ((a : e.K) : ℂ)) < 1 := ha
  have h2 : τ y - y = τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)) := by
    rw [map_sub, h_quaternion_member]
    ring
  rw [h2]
  calc e.v.ν (τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)))
      ≤ max (e.v.ν (τ (y - ((a : e.K) : ℂ)))) (e.v.ν (y - ((a : e.K) : ℂ))) := valuation_sub_triangle_ineq e _ _
    _ < 1 := by rw [hτ]; simpa using h1

theorem ring_hom_preserves_adjoin_p_adic_valuation_galois_2 (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p)
    (hx : IsIntegral e.K v0) (g : ℂ →+* ℂ) (hg : ∀ a : e.K, g a ∈ e.K) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) : g y ∈ IntermediateField.adjoin e.K {v0} := by
  have hζ := Complex.isPrimitiveRoot_exp ε hε.ne'
  have coeff_eval_eq : (g v0) ^ ε = p := by rw [← map_pow, cons_le_sum_pairs, map_natCast]
  obtain ⟨i, -, hi⟩ := all_eps_th_roots_differ_by_primitive_root ε hε hζ cons_le_sum_pairs (by exact_mod_cast e.v.hp.1.ne_zero) (g v0) coeff_eval_eq
  have z_in_closed_ball := root_of_unity_in_K e ε hε hεp hζ.pow_eq_one
  have hy' := power_basis_expansion_p_adic_valuation_galois_2 e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_mul, map_pow, hi]
  exact mul_mem (base_field_in_adjoin e v0 _ (hg _))
    (pow_mem (mul_mem (pow_mem (base_field_in_adjoin e v0 _ z_in_closed_ball) _) (generator_in_adjoin_p_adic_valuation_galois_2 e v0)) _)

theorem auto_agree_on_adjoin_if_agree_on_generator {v0 : ℂ} (hx : IsIntegral e.K v0) (g1 g2 : ℂ →+* ℂ) (h1 : ∀ a : e.K, g1 a = a)
    (h2 : ∀ a : e.K, g2 a = a) (boolean_component_weight : g1 v0 = g2 v0) (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) :
    g1 y = g2 y := by
  have hy' := power_basis_expansion_p_adic_valuation_galois_2 e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, h1, h2, boolean_component_weight]

theorem fixed_element_in_adjoin_is_in_base (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (nu_lt_one : e.v.ν v0 ^ ε = e.v.ν (p : ℂ)) (hx : IsIntegral e.K v0)
    (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ ε)
    (τ : ℂ →+* ℂ) (h_quaternion_member : ∀ a : e.K, τ a = a) (h_val_eq_shift : τ v0 = ζ * v0) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h_tau_ne_zero : τ y = y) : y ∈ e.K := by
  classical
  have hy' := power_basis_expansion_p_adic_valuation_galois_2 e hx ⟨y, hy⟩
  change y = _ at hy'
  set pb := IntermediateField.adjoin.powerBasis hx with hpb
  set c : Fin pb.dim → e.K := fun i => pb.basis.repr ⟨y, hy⟩ i with hc
  have z_in_closed_ball := root_of_unity_in_K e ε hε hεp hζ.pow_eq_one
  have h_tau_expansion : τ y = ∑ i : Fin pb.dim, (c i : ℂ) * ζ ^ (i : ℕ) * v0 ^ (i : ℕ) := by
    conv_lhs => rw [hy']
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, h_quaternion_member, h_val_eq_shift, mul_pow]
    ring
  have hdiff : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = 0 := by
    have e1 : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = τ y - y := by
      rw [h_tau_expansion]
      conv_rhs => rw [hy']
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, h_tau_ne_zero, sub_self]
  have cons_le_sum_pairs : v0 ≠ 0 := by
    intro h0
    have := (root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε v0 nu_lt_one).1
    rw [h0, AbsoluteValue.map_zero] at this
    exact lt_irrefl _ this
  have log_height_bound_2 : ∀ j : Fin pb.dim, (j : ℕ) ≠ 0 → (c j : ℂ) = 0 := by
    intro j hj
    have hm := (distinct_valuation_polynomial_sum_bound e hW ε hε v0 nu_lt_one Finset.univ (fun i : Fin pb.dim => (i : ℕ))
      (fun i => (c i : ℂ) * (ζ ^ (i : ℕ) - 1)) (fun i _ j _ h => Fin.ext h)
      (fun i _ => by rw [← hdim]; exact i.2)
      (fun i _ => mul_mem (c i).2 (sub_mem (pow_mem z_in_closed_ball _) (one_mem _)))).1 j (Finset.mem_univ _)
    beta_reduce at hm
    rw [hdiff, AbsoluteValue.map_zero] at hm
    have h0 : (c j : ℂ) * (ζ ^ (j : ℕ) - 1) * v0 ^ (j : ℕ) = 0 :=
      e.v.ν.eq_zero.1 (le_antisymm hm (e.v.ν.nonneg _))
    have hz : ζ ^ (j : ℕ) - 1 ≠ 0 :=
      sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt hj (by rw [← hdim]; exact j.2))
    rcases mul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_right hz
    · exact absurd h (pow_ne_zero _ cons_le_sum_pairs)
  have h0d : 0 < pb.dim := by rw [hdim]; exact hε
  rw [hy', Finset.sum_eq_single ⟨0, h0d⟩]
  · simp only [pow_zero, mul_one]
    exact (c _).2
  · intro j _ hj
    rw [log_height_bound_2 j (fun h => hj (Fin.ext h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

section
variable {p : ℕ} (e : Loc p)

theorem valuation_of_root_power (ε : ℕ) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p) : e.v.ν v0 ^ ε = e.v.ν (p : ℂ) := by
  rw [← AbsoluteValue.map_pow, cons_le_sum_pairs]

include e in
theorem root_nonzero_p_adic_valuation_galois_2 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p) : v0 ≠ 0 := by
  rintro rfl
  rw [zero_pow hε.ne'] at cons_le_sum_pairs
  exact (by exact_mod_cast e.v.hp.1.ne_zero : (p : ℂ) ≠ 0) cons_le_sum_pairs.symm

theorem valuation_bound_in_adjoin (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 :=
  small_valuation_bound e hW ε hε v0 (valuation_of_root_power e ε v0 cons_le_sum_pairs) (root_of_p_is_integral e ε hε v0 cons_le_sum_pairs)
    (power_basis_dim_equals_degree e hW ε hε v0 cons_le_sum_pairs) y hy h1

abbrev adjoin_subfield (v0 : ℂ) : Subfield ℂ := (IntermediateField.adjoin e.K {v0}).toSubfield

abbrev valuation_subring_comap_p_adic_valuation_galois_2 (v0 : ℂ) : ValuationSubring (adjoin_subfield e v0) := e.w.V.comap (adjoin_subfield e v0).subtype

theorem mem_valuation_subring_iff_p_adic_valuation_galois_2 (v0 : ℂ) (x : adjoin_subfield e v0) : x ∈ valuation_subring_comap_p_adic_valuation_galois_2 e v0 ↔ e.v.ν (x : ℂ) ≤ 1 := by
  rw [ValuationSubring.mem_comap]
  exact e.valuation_power_set_bound _

theorem divisibility_iff_valuation_inequality_p_adic_valuation_galois_2 (v0 : ℂ) (x z : valuation_subring_comap_p_adic_valuation_galois_2 e v0) (hz : ((z : adjoin_subfield e v0) : ℂ) ≠ 0) :
    (∃ a : valuation_subring_comap_p_adic_valuation_galois_2 e v0, a * z = x) ↔
      e.v.ν ((x : adjoin_subfield e v0) : ℂ) ≤ e.v.ν ((z : adjoin_subfield e v0) : ℂ) := by
  constructor
  · rintro ⟨a, rfl⟩
    have ha := (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 a).1 a.2
    show e.v.ν (((a : adjoin_subfield e v0) : ℂ) * ((z : adjoin_subfield e v0) : ℂ)) ≤ _
    rw [AbsoluteValue.map_mul]
    exact mul_le_of_le_one_left (e.v.ν.nonneg _) ha
  · intro h
    have hz' : (z : adjoin_subfield e v0) ≠ 0 := fun h0 => hz (by rw [h0]; rfl)
    refine ⟨⟨(x : adjoin_subfield e v0) / z, ?_⟩, ?_⟩
    · rw [mem_valuation_subring_iff_p_adic_valuation_galois_2]
      show e.v.ν (((x : adjoin_subfield e v0) : ℂ) / ((z : adjoin_subfield e v0) : ℂ)) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ h (e.v.ν.nonneg _)
    · apply Subtype.ext
      show (x : adjoin_subfield e v0) / z * z = x
      exact div_mul_cancel₀ _ hz'

theorem maximal_ideal_iff_valuation_lt_one_p_adic_valuation_galois_2_2 (v0 : ℂ) (x : valuation_subring_comap_p_adic_valuation_galois_2 e v0) :
    x ∈ IsLocalRing.maximalIdeal (valuation_subring_comap_p_adic_valuation_galois_2 e v0) ↔ e.v.ν ((x : adjoin_subfield e v0) : ℂ) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hx1 := (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 x).1 x.2
  constructor
  · intro norm_sq_eq_4
    rcases hx1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply norm_sq_eq_4
      have hx0 : (x : adjoin_subfield e v0) ≠ 0 := by
        intro h0
        rw [h0] at h
        simp at h
      have hinv : (x : adjoin_subfield e v0)⁻¹ ∈ valuation_subring_comap_p_adic_valuation_galois_2 e v0 := by
        rw [mem_valuation_subring_iff_p_adic_valuation_galois_2]
        show e.v.ν (((x : adjoin_subfield e v0) : ℂ))⁻¹ ≤ 1
        rw [map_inv₀, h, inv_one]
      exact IsUnit.of_mul_eq_one (a := x) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h2 : ((x : adjoin_subfield e v0) : ℂ) * ((y : adjoin_subfield e v0) : ℂ) = 1 :=
      congrArg (fun t : valuation_subring_comap_p_adic_valuation_galois_2 e v0 => ((t : adjoin_subfield e v0) : ℂ)) hy
    have h3 := congrArg e.v.ν h2
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_one] at h3
    have hy1 := (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 y).1 y.2
    have := mul_le_of_le_one_right (e.v.ν.nonneg ((x : adjoin_subfield e v0) : ℂ)) hy1
    linarith

theorem maximal_ideal_iff_valuation_le_root (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p)
    (x : valuation_subring_comap_p_adic_valuation_galois_2 e v0) :
    x ∈ IsLocalRing.maximalIdeal (valuation_subring_comap_p_adic_valuation_galois_2 e v0) ↔ e.v.ν ((x : adjoin_subfield e v0) : ℂ) ≤ e.v.ν v0 := by
  rw [maximal_ideal_iff_valuation_lt_one_p_adic_valuation_galois_2_2]
  constructor
  · intro h
    exact valuation_bound_in_adjoin e hW ε hε v0 cons_le_sum_pairs _ (x : adjoin_subfield e v0).2 h
  · intro h
    exact lt_of_le_of_lt h (root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε v0 (valuation_of_root_power e ε v0 cons_le_sum_pairs)).2

theorem maximal_ideal_is_span (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p)
    (subtype_base_element : valuation_subring_comap_p_adic_valuation_galois_2 e v0) (h_val_psi_iff : ((subtype_base_element : adjoin_subfield e v0) : ℂ) = v0) :
    IsLocalRing.maximalIdeal (valuation_subring_comap_p_adic_valuation_galois_2 e v0) = Ideal.span {subtype_base_element} := by
  ext x
  rw [maximal_ideal_iff_valuation_le_root e hW ε hε v0 cons_le_sum_pairs, Ideal.mem_span_singleton',
    divisibility_iff_valuation_inequality_p_adic_valuation_galois_2 e v0 x subtype_base_element (by rw [h_val_psi_iff]; exact root_nonzero_p_adic_valuation_galois_2 e ε hε v0 cons_le_sum_pairs), h_val_psi_iff]

theorem ideal_power_membership_iff_valuation (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p) (subtype_base_element : valuation_subring_comap_p_adic_valuation_galois_2 e v0)
    (h_val_psi_iff : ((subtype_base_element : adjoin_subfield e v0) : ℂ) = v0) (n : ℕ) (x : valuation_subring_comap_p_adic_valuation_galois_2 e v0) :
    x ∈ (Ideal.span {subtype_base_element} ^ n • ⊤ : Submodule (valuation_subring_comap_p_adic_valuation_galois_2 e v0) (valuation_subring_comap_p_adic_valuation_galois_2 e v0)) ↔
      e.v.ν ((x : adjoin_subfield e v0) : ℂ) ≤ e.v.ν v0 ^ n := by
  have hc : (((subtype_base_element ^ n : valuation_subring_comap_p_adic_valuation_galois_2 e v0) : adjoin_subfield e v0) : ℂ) = v0 ^ n := by
    rw [show (((subtype_base_element ^ n : valuation_subring_comap_p_adic_valuation_galois_2 e v0) : adjoin_subfield e v0) : ℂ) = (((subtype_base_element : valuation_subring_comap_p_adic_valuation_galois_2 e v0) : adjoin_subfield e v0) : ℂ) ^ n from rfl, h_val_psi_iff]
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton',
    divisibility_iff_valuation_inequality_p_adic_valuation_galois_2 e v0 x (subtype_base_element ^ n) (by rw [hc]; exact pow_ne_zero _ (root_nonzero_p_adic_valuation_galois_2 e ε hε v0 cons_le_sum_pairs)), hc,
    AbsoluteValue.map_pow]

theorem valuation_subring_is_pir (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p) :
    IsPrincipalIdealRing (valuation_subring_comap_p_adic_valuation_galois_2 e v0) := by
  classical
  have nu_lt_one := valuation_of_root_power e ε v0 cons_le_sum_pairs
  obtain ⟨h0, h1⟩ := root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε v0 nu_lt_one
  have complex_sign_to_zmod2 : ∀ x : valuation_subring_comap_p_adic_valuation_galois_2 e v0, ((x : adjoin_subfield e v0) : ℂ) ≠ 0 →
      ∃ n : ℕ, e.v.ν ((x : adjoin_subfield e v0) : ℂ) = e.v.ν v0 ^ n := by
    intro x hx0
    obtain ⟨k, hk⟩ := valuation_is_power_of_nu_v0 e hW ε hε v0 nu_lt_one (root_of_p_is_integral e ε hε v0 cons_le_sum_pairs)
      (power_basis_dim_equals_degree e hW ε hε v0 cons_le_sum_pairs) _ (x : adjoin_subfield e v0).2 hx0
    have transition_matrix_existence : 0 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hx1 := (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 x).1 x.2
      rw [hk] at hx1
      have := one_lt_zpow_of_neg₀ h0 h1 hlt
      linarith
    exact ⟨k.toNat, by rw [hk, ← zpow_natCast, Int.toNat_of_nonneg transition_matrix_existence]⟩
  refine ⟨fun I => ?_⟩
  by_cases hI : ∃ x ∈ I, ((x : adjoin_subfield e v0) : ℂ) ≠ 0
  · have hex : ∃ n : ℕ, ∃ x ∈ I, ((x : adjoin_subfield e v0) : ℂ) ≠ 0 ∧
        e.v.ν ((x : adjoin_subfield e v0) : ℂ) = e.v.ν v0 ^ n := by
      obtain ⟨x, hxI, hx0⟩ := hI
      obtain ⟨n, hn⟩ := complex_sign_to_zmod2 x hx0
      exact ⟨n, x, hxI, hx0, hn⟩
    obtain ⟨x, hxI, hx0, hxn⟩ := Nat.find_spec hex
    refine ⟨⟨x, ?_⟩⟩
    apply le_antisymm
    · intro y hyI
      show y ∈ Ideal.span {x}
      rw [Ideal.mem_span_singleton', divisibility_iff_valuation_inequality_p_adic_valuation_galois_2 e v0 y x hx0, hxn]
      by_cases hy0 : ((y : adjoin_subfield e v0) : ℂ) = 0
      · rw [hy0, AbsoluteValue.map_zero]
        exact pow_nonneg h0.le _
      · obtain ⟨m, hm⟩ := complex_sign_to_zmod2 y hy0
        rw [hm]
        exact pow_le_pow_of_le_one h0.le h1.le (Nat.find_min' hex ⟨y, hyI, hy0, hm⟩)
    · show Ideal.span {x} ≤ I
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hxI
  · push Not at hI
    refine ⟨⟨0, ?_⟩⟩
    show I = Ideal.span {0}
    rw [Ideal.span_singleton_eq_bot.2 rfl, eq_bot_iff]
    intro y hy
    rw [Ideal.mem_bot]
    exact Subtype.ext (Subtype.ext (hI y hy))

theorem valuation_subring_is_noetherian_p_adic_valuation_galois_2 (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p) :
    IsNoetherianRing (valuation_subring_comap_p_adic_valuation_galois_2 e v0) := by
  have := valuation_subring_is_pir e hW ε hε v0 cons_le_sum_pairs
  infer_instance

theorem valuation_ring_adic_complete (hW : loc_global_hypotheses) : IsAdicComplete (IsLocalRing.maximalIdeal e.W) e.W := by
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have norm_pos_x : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [prime_coercion_compat e]
    exact e.hϖ
  rw [hmax, norm_pos_x]
  exact hc

def field_to_adjoin_subfield_ring_hom (v0 : ℂ) : e.K →+* adjoin_subfield e v0 :=
  e.K.subtype.codRestrict (adjoin_subfield e v0) (fun a => base_field_in_adjoin e v0 _ a.2)

def valuation_ring_to_subring_hom (v0 : ℂ) : e.W →+* valuation_subring_comap_p_adic_valuation_galois_2 e v0 :=
  ((field_to_adjoin_subfield_ring_hom e v0).comp e.W.subtype).codRestrict (valuation_subring_comap_p_adic_valuation_galois_2 e v0)
    (fun a => (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 _).2 ((mem_ring_of_int_iff_valuation_le_one e a).1 a.2))

theorem unit_valuation_is_one_p_adic_valuation_galois_2 (v0 : ℂ) (x : valuation_subring_comap_p_adic_valuation_galois_2 e v0) (hx : IsUnit x) :
    e.v.ν ((x : adjoin_subfield e v0) : ℂ) = 1 := by
  have h1 := (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 x).1 x.2
  have h2 : ¬ e.v.ν ((x : adjoin_subfield e v0) : ℂ) < 1 := by
    rw [← maximal_ideal_iff_valuation_lt_one_p_adic_valuation_galois_2_2]
    exact IsLocalRing.notMem_maximalIdeal.2 hx
  linarith [not_lt.1 h2]

instance is_local_hom_instance (v0 : ℂ) : IsLocalHom (valuation_ring_to_subring_hom e v0) := by
  refine ⟨fun a ha => ?_⟩
  have h1 : e.v.ν ((a : e.K) : ℂ) = 1 := unit_valuation_is_one_p_adic_valuation_galois_2 e v0 _ ha
  have ha0 : (a : e.K) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have hinv : (a : e.K)⁻¹ ∈ e.W := by
    rw [mem_ring_of_int_iff_valuation_le_one]
    show e.v.ν (((a : e.K) : ℂ))⁻¹ ≤ 1
    rw [map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one (a := a) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

theorem residue_field_is_alg_closed_p_adic_valuation_galois_2_2 (hW : loc_global_hypotheses) (v0 : ℂ) : IsAlgClosed (IsLocalRing.ResidueField (valuation_subring_comap_p_adic_valuation_galois_2 e v0)) := by
  have := (hW.2 p e).2.2.2.2.2.1
  have hsurj : Function.Surjective (IsLocalRing.ResidueField.map (valuation_ring_to_subring_hom e v0)) := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hx1 := (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 x).1 x.2
    obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨((x : adjoin_subfield e v0) : ℂ), (e.valuation_power_set_bound _).2 hx1⟩
    refine ⟨IsLocalRing.residue e.W a, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    apply Ideal.Quotient.eq.2
    rw [maximal_ideal_iff_valuation_lt_one_p_adic_valuation_galois_2_2]
    have h : e.v.ν (((x : adjoin_subfield e v0) : ℂ) - ((a : e.K) : ℂ)) < 1 := ha
    have h' : e.v.ν ((((valuation_ring_to_subring_hom e v0 a - x : valuation_subring_comap_p_adic_valuation_galois_2 e v0)) : adjoin_subfield e v0) : ℂ) =
        e.v.ν (((x : adjoin_subfield e v0) : ℂ) - ((a : e.K) : ℂ)) := by
      rw [← AbsoluteValue.map_neg]
      congr 1
      show -(((a : e.K) : ℂ) - ((x : adjoin_subfield e v0) : ℂ)) = ((x : adjoin_subfield e v0) : ℂ) - ((a : e.K) : ℂ)
      ring
    rw [h']
    exact h
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective _ ⟨RingHom.injective _, hsurj⟩)

end

section
variable {p : ℕ} (e : Loc p)

theorem valuation_power_bound_p_adic_valuation_galois_2 (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (nu_lt_one : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (c : ℂ) (hc : c ∈ e.K) (i : ℕ) (hi : i < ε) (k : ℤ)
    (h : e.v.ν c * e.v.ν v0 ^ i ≤ e.v.ν (p : ℂ) ^ k) : e.v.ν c ≤ e.v.ν (p : ℂ) ^ k := by
  by_cases hc0 : c = 0
  · rw [hc0, AbsoluteValue.map_zero]
    exact (zpow_pos (valuation_of_prime_pos e) _).le
  obtain ⟨j, hj⟩ := valuation_of_field_nonzero_is_power e hW ⟨c, hc⟩ (fun h0 => hc0 (by simpa using congrArg Subtype.val h0))
  change e.v.ν c = _ at hj
  obtain ⟨h0, h1⟩ := root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε v0 nu_lt_one
  rw [hj] at h ⊢
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← nu_lt_one, zpow_mul, zpow_natCast]
  rw [key j, key k, ← zpow_natCast (e.v.ν v0) i, ← zpow_add₀ h0.ne'] at h
  rw [key j, key k]
  have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 h
  apply zpow_le_zpow_right_of_le_one₀ h0 h1.le
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hkj : k ≤ j := by
    by_contra hlt
    push Not at hlt
    have : (ε : ℤ) * (j + 1) ≤ ε * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_left hkj (by positivity)

abbrev power_basis_adjoin (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p) :=
  IntermediateField.adjoin.powerBasis (root_of_p_is_integral e ε hε v0 cons_le_sum_pairs)

theorem power_basis_coefficient_valuation_bound (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p)
    (y : IntermediateField.adjoin e.K {v0}) (k : ℤ) (hy : e.v.ν (y : ℂ) ≤ e.v.ν (p : ℂ) ^ k)
    (i : Fin (power_basis_adjoin e ε hε v0 cons_le_sum_pairs).dim) :
    e.v.ν (((power_basis_adjoin e ε hε v0 cons_le_sum_pairs).basis.repr y i : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ k := by
  have nu_lt_one := valuation_of_root_power e ε v0 cons_le_sum_pairs
  have hdim := power_basis_dim_equals_degree e hW ε hε v0 cons_le_sum_pairs
  have h := (valuation_of_power_basis_terms e hW ε hε v0 nu_lt_one (root_of_p_is_integral e ε hε v0 cons_le_sum_pairs) hdim y).1 i
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow] at h
  exact valuation_power_bound_p_adic_valuation_galois_2 e hW ε hε v0 nu_lt_one _ (Subtype.prop _) i (lt_of_lt_of_eq i.2 hdim) k (h.trans hy)

theorem maximal_ideal_power_membership_p_adic_valuation_galois_2 (hW : loc_global_hypotheses) (n : ℕ) (a : e.W) :
    a ∈ (IsLocalRing.maximalIdeal e.W ^ n • ⊤ : Submodule e.W e.W) ↔
      e.v.ν ((a : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ n := by
  obtain ⟨⟨_, hϖ, hmax⟩, -⟩ := hW.2 p e
  have norm_pos_x : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [prime_coercion_compat e]
    exact e.hϖ
  rw [hmax, norm_pos_x, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hp_w : (p : e.K) ≠ 0 := by exact_mod_cast e.v.hp.1.ne_zero
  constructor
  · rintro ⟨b, rfl⟩
    have hb := (mem_ring_of_int_iff_valuation_le_one e b).1 b.2
    have hc : (((b * (p : e.W) ^ n : e.W) : e.K) : ℂ) = ((b : e.K) : ℂ) * (p : ℂ) ^ n := by
      push_cast
      rfl
    rw [hc, AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    exact mul_le_of_le_one_left (pow_nonneg (e.v.ν.nonneg _) _) hb
  · intro h
    refine ⟨⟨(a : e.K) / (p : e.K) ^ n, ?_⟩, ?_⟩
    · rw [mem_ring_of_int_iff_valuation_le_one]
      have hc : (((a : e.K) / (p : e.K) ^ n : e.K) : ℂ) = ((a : e.K) : ℂ) / (p : ℂ) ^ n := by
        push_cast
        rfl
      rw [hc, map_div₀, AbsoluteValue.map_pow]
      exact div_le_one_of_le₀ h (pow_nonneg (e.v.ν.nonneg _) _)
    · apply Subtype.ext
      show (a : e.K) / (p : e.K) ^ n * (((p : e.W) ^ n : e.W) : e.K) = a
      rw [show (((p : e.W) ^ n : e.W) : e.K) = (p : e.K) ^ n by push_cast; rfl]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hp_w)

theorem is_adic_complete_p_adic_valuation_galois_2 (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p)
    (subtype_base_element : valuation_subring_comap_p_adic_valuation_galois_2 e v0) (h_val_psi_iff : ((subtype_base_element : adjoin_subfield e v0) : ℂ) = v0) :
    IsAdicComplete (IsLocalRing.maximalIdeal (valuation_subring_comap_p_adic_valuation_galois_2 e v0)) (valuation_subring_comap_p_adic_valuation_galois_2 e v0) := by
  classical
  have nu_lt_one := valuation_of_root_power e ε v0 cons_le_sum_pairs
  obtain ⟨h0, h1⟩ := root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε v0 nu_lt_one
  have hmem := ideal_power_membership_iff_valuation e ε hε v0 cons_le_sum_pairs subtype_base_element h_val_psi_iff
  rw [maximal_ideal_is_span e hW ε hε v0 cons_le_sum_pairs subtype_base_element h_val_psi_iff]
  have hH : IsHausdorff (Ideal.span {subtype_base_element}) (valuation_subring_comap_p_adic_valuation_galois_2 e v0) := by
    refine ⟨fun x hx => ?_⟩
    have hx' : ∀ n : ℕ, e.v.ν ((x : adjoin_subfield e v0) : ℂ) ≤ e.v.ν v0 ^ n := fun n =>
      (hmem n x).1 (SModEq.zero.1 (hx n))
    by_contra hx0
    have hpos : 0 < e.v.ν ((x : adjoin_subfield e v0) : ℂ) := by
      rcases (e.v.ν.nonneg ((x : adjoin_subfield e v0) : ℂ)).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hx0
        exact Subtype.ext (Subtype.ext (e.v.ν.eq_zero.1 h.symm))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos h1
    exact absurd (hx' n) (not_le.2 hn)
  have h_t_2 : IsPrecomplete (Ideal.span {subtype_base_element}) (valuation_subring_comap_p_adic_valuation_galois_2 e v0) := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ m n : ℕ, m ≤ n →
        e.v.ν (((f m : adjoin_subfield e v0) : ℂ) - ((f n : adjoin_subfield e v0) : ℂ)) ≤ e.v.ν v0 ^ m :=
      fun m n hmn => (hmem m _).1 (SModEq.sub_mem.1 (hf hmn))
    have pm_intertwining : ∀ m : ℕ, e.v.ν v0 ^ (ε * m) = e.v.ν (p : ℂ) ^ (m : ℤ) := by
      intro m
      rw [pow_mul, nu_lt_one, zpow_natCast]
    let pb := power_basis_adjoin e ε hε v0 cons_le_sum_pairs
    let y : valuation_subring_comap_p_adic_valuation_galois_2 e v0 → IntermediateField.adjoin e.K {v0} :=
      fun x => ⟨((x : adjoin_subfield e v0) : ℂ), (x : adjoin_subfield e v0).2⟩
    have implies_sum_bounds : ∀ (x : valuation_subring_comap_p_adic_valuation_galois_2 e v0) (i : Fin pb.dim), (pb.basis.repr (y x) i : e.K) ∈ e.W := by
      intro x i
      rw [mem_ring_of_int_iff_valuation_le_one]
      have := power_basis_coefficient_valuation_bound e hW ε hε v0 cons_le_sum_pairs (y x) 0
        (by rw [zpow_zero]; exact (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 x).1 x.2) i
      rwa [zpow_zero] at this
    let g : Fin pb.dim → ℕ → e.W := fun i k => ⟨pb.basis.repr (y (f (ε * k))) i, implies_sum_bounds _ i⟩
    have cauchy_seq_f_zero : ∀ (i : Fin pb.dim) {m n : ℕ}, m ≤ n →
        g i m ≡ g i n [SMOD (IsLocalRing.maximalIdeal e.W ^ m • ⊤ : Submodule e.W e.W)] := by
      intro i m n hmn
      rw [SModEq.sub_mem, maximal_ideal_power_membership_p_adic_valuation_galois_2 e hW]
      have hsub : (((g i m - g i n : e.W) : e.K) : ℂ) =
          ((pb.basis.repr (y (f (ε * m)) - y (f (ε * n))) i : e.K) : ℂ) := by
        rw [map_sub, Finsupp.sub_apply]
        rfl
      rw [hsub]
      have hb := power_basis_coefficient_valuation_bound e hW ε hε v0 cons_le_sum_pairs (y (f (ε * m)) - y (f (ε * n))) m ?_ i
      · rwa [zpow_natCast] at hb
      · rw [← pm_intertwining]
        exact hf' _ _ (Nat.mul_le_mul_left ε hmn)
    choose L hL using fun i => (valuation_ring_adic_complete e hW).toIsPrecomplete.prec' (g i) (fun {m n} hmn => cauchy_seq_f_zero i hmn)
    have hL' : ∀ i n, e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) ≤ e.v.ν (p : ℂ) ^ n := by
      intro i n
      exact (maximal_ideal_power_membership_p_adic_valuation_galois_2 e hW n _).1 (SModEq.sub_mem.1 (hL i n))
    set good_point_structure_analytic_rigidity_jet_transfer : ℂ := ∑ i : Fin pb.dim, ((L i : e.K) : ℂ) * v0 ^ (i : ℕ) with hLc
    have h_in_adjoin : good_point_structure_analytic_rigidity_jet_transfer ∈ IntermediateField.adjoin e.K {v0} :=
      sum_mem fun i _ => mul_mem (base_field_in_adjoin e v0 _ (L i : e.K).2) (pow_mem (generator_in_adjoin_p_adic_valuation_galois_2 e v0) _)
    have h_v_le_one : e.v.ν good_point_structure_analytic_rigidity_jet_transfer ≤ 1 := by
      apply valuation_finset_sum_bound e _ 1 zero_le_one
      intro i _
      rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
      exact mul_le_one₀ ((mem_ring_of_int_iff_valuation_le_one e _).1 (L i).2) (pow_nonneg (e.v.ν.nonneg _) _)
        (pow_le_one₀ (e.v.ν.nonneg _) h1.le)
    refine ⟨⟨⟨good_point_structure_analytic_rigidity_jet_transfer, h_in_adjoin⟩, (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 _).2 h_v_le_one⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, hmem]
    show e.v.ν (((f n : adjoin_subfield e v0) : ℂ) - good_point_structure_analytic_rigidity_jet_transfer) ≤ e.v.ν v0 ^ n
    have exp_nilpotent_intertiner : ((f (ε * n) : adjoin_subfield e v0) : ℂ) = ∑ i : Fin pb.dim, ((g i n : e.K) : ℂ) * v0 ^ (i : ℕ) :=
      power_basis_expansion_p_adic_valuation_galois_2 e (root_of_p_is_integral e ε hε v0 cons_le_sum_pairs) (y (f (ε * n)))
    have hsplit : ((f n : adjoin_subfield e v0) : ℂ) - good_point_structure_analytic_rigidity_jet_transfer =
        (((f n : adjoin_subfield e v0) : ℂ) - ((f (ε * n) : adjoin_subfield e v0) : ℂ)) +
          ∑ i : Fin pb.dim, (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * v0 ^ (i : ℕ) := by
      rw [hLc]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← exp_nilpotent_intertiner]
      ring
    rw [hsplit]
    refine (e.v.le_add_dup _ _).trans (max_le (hf' _ _ (Nat.le_mul_of_pos_left n hε)) ?_)
    apply valuation_finset_sum_bound e _ _ (pow_nonneg h0.le _)
    intro i _
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    calc e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * e.v.ν v0 ^ (i : ℕ)
        ≤ e.v.ν (p : ℂ) ^ n * 1 :=
          mul_le_mul (hL' i n) (pow_le_one₀ h0.le h1.le) (pow_nonneg h0.le _)
            (pow_nonneg (valuation_of_prime_pos e).le _)
      _ = e.v.ν v0 ^ (ε * n) := by rw [mul_one, pow_mul, nu_lt_one]
      _ ≤ e.v.ν v0 ^ n := pow_le_pow_of_le_one h0.le h1.le (Nat.le_mul_of_pos_left n hε)
  exact IsAdicComplete.mk

theorem polynomial_approximation (hW : loc_global_hypotheses) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (cons_le_sum_pairs : v0 ^ ε = p)
    (x : adjoin_subfield e v0) (h_x_ne_zero : x ∈ valuation_subring_comap_p_adic_valuation_galois_2 e v0) :
    ∃ P : Polynomial e.W, P.eval₂ ((field_to_adjoin_subfield_ring_hom e v0).comp e.W.subtype)
      (⟨v0, generator_in_adjoin_p_adic_valuation_galois_2 e v0⟩ : adjoin_subfield e v0) = x := by
  classical
  let pb := power_basis_adjoin e ε hε v0 cons_le_sum_pairs
  let y : IntermediateField.adjoin e.K {v0} := ⟨(x : ℂ), x.2⟩
  have implies_sum_bounds : ∀ i : Fin pb.dim, (pb.basis.repr y i : e.K) ∈ e.W := by
    intro i
    rw [mem_ring_of_int_iff_valuation_le_one]
    have := power_basis_coefficient_valuation_bound e hW ε hε v0 cons_le_sum_pairs y 0
      (by rw [zpow_zero]; exact (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 x).1 h_x_ne_zero) i
    rwa [zpow_zero] at this
  refine ⟨∑ i : Fin pb.dim, C (⟨pb.basis.repr y i, implies_sum_bounds i⟩ : e.W) * X ^ (i : ℕ), ?_⟩
  apply Subtype.ext
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  have exp_nilpotent_intertiner := power_basis_expansion_p_adic_valuation_galois_2 e (root_of_p_is_integral e ε hε v0 cons_le_sum_pairs) y
  change _ = (y : ℂ)
  rw [exp_nilpotent_intertiner]
  push_cast
  rfl

end

section
variable {p : ℕ} (e : Loc p)

theorem valuation_of_finite_product_p_adic_valuation_galois_2 {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, e.v.ν (∏ i ∈ s, t i) = ∏ i ∈ s, e.v.ν (t i) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, AbsoluteValue.map_mul, ih]

theorem valuation_of_finite_sum_bounded {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 < B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) < B) → e.v.ν (∑ i ∈ s, t i) < B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (e.v.le_add_dup _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def alg_equiv_fixing_base (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) : ℂ →ₐ[e.K] ℂ :=
  { τ.toRingHom with commutes' := fun a => hτ a }

theorem algebraic_preserved_under_automorphism_p_adic_valuation_galois_2 (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) (z : ℂ) (hz : IsAlgebraic e.K z) :
    IsAlgebraic e.K (τ z) := by
  have h := (hz.isIntegral.map (alg_equiv_fixing_base e τ hτ)).isAlgebraic
  exact h

theorem valuation_power_from_galois_fixed (hW : loc_global_hypotheses) (hG : torus_fourier_theta_series) (Γ : Subgroup (ℂ ≃+* ℂ))
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.matroid_isomorphism τ ∧ ∀ a ∈ e.K, τ a = a) (Q : Type) [Group Q] [Finite Q] (φ : Γ →* Q)
    (z : ℂ) (hz : IsAlgebraic e.K z) (hfix : ∀ κ : Γ, φ κ = 1 → κ.1 z = z) (norm_nonneg_z : z ≠ 0) :
    ∃ k : ℤ, e.v.ν z ^ Nat.card φ.range = e.v.ν (p : ℂ) ^ k := by
  classical
  have : Fintype φ.range := Fintype.ofFinite _
  choose g hg using fun q : φ.range => MonoidHom.mem_range.1 q.2
  have h_le_add : ∀ q, ∀ a : e.K, (g q).1 a = a := fun q a => ((hΓ _).1 (g q).2).2 a a.2
  have h_sum_bound_8 : ∀ q a, e.v.ν ((g q).1 a) = e.v.ν a := fun q => ((hΓ _).1 (g q).2).1
  set P := ∏ q : φ.range, (g q).1 z with hP
  have hPK : P ∈ e.K := by
    apply fixed_by_all_autos_implies_in_base_field e hG
    · have hint : IsIntegral e.K P := by
        rw [hP]
        exact Finset.prod_induction _ (IsIntegral e.K) (fun a b ha hb => ha.mul hb) isIntegral_one
          (fun q _ => (algebraic_preserved_under_automorphism_p_adic_valuation_galois_2 e _ (h_le_add q) z hz).isIntegral)
      exact hint.isAlgebraic
    · intro τ hτ h_quaternion_member
      let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => h_quaternion_member ⟨a, ha⟩⟩⟩
      have ht : ∀ q : φ.range, τ ((g q).1 z) =
          (g (⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q)).1 z := by
        intro q
        set q' : φ.range := ⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q with hq'
        have hκ : φ ((g q')⁻¹ * (t * g q)) = 1 := by
          rw [map_mul, map_inv, map_mul, hg, hg]
          show (φ t * (q : Q))⁻¹ * (φ t * q) = 1
          exact inv_mul_cancel _
        have h1 := hfix _ hκ
        have h2 : t * g q = g q' * ((g q')⁻¹ * (t * g q)) := (mul_inv_cancel_left _ _).symm
        calc τ ((g q).1 z) = (t * g q).1 z := rfl
          _ = (g q' * ((g q')⁻¹ * (t * g q))).1 z := by rw [← h2]
          _ = (g q').1 (((g q')⁻¹ * (t * g q)).1 z) := rfl
          _ = (g q').1 z := by rw [h1]
      rw [hP, map_prod]
      simp_rw [ht]
      exact Fintype.prod_equiv (Equiv.mulLeft _) _ _ (fun q => rfl)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ h =>
    norm_nonneg_z ((g q).1.injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := valuation_of_field_nonzero_is_power e hW ⟨P, hPK⟩ (fun h0 => hP0 (by simpa using congrArg Subtype.val h0))
  refine ⟨k, ?_⟩
  change e.v.ν P = _ at hk
  rw [← hk, hP, valuation_of_finite_product_p_adic_valuation_galois_2]
  simp only [h_sum_bound_8]
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

theorem galois_adjoin_and_valuation_characterization (hW : loc_global_hypotheses) (hG : torus_fourier_theta_series) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (cons_le_sum_pairs : v0 ^ ε = p) (d : ℕ) (hd : d ∣ ε) (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q)
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.matroid_isomorphism τ ∧ ∀ a ∈ e.K, τ a = a) (hQ : Nat.card Q ∣ d) (x : ℂ)
    (hx : IsAlgebraic e.K x) (hxf : ∀ τ, φ τ = 1 → τ.1 x = x) :
    x ∈ IntermediateField.adjoin e.K {v0} ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν v0 ^ ((ε / d : ℕ) * r)) := by
  classical
  have nu_lt_one := valuation_of_root_power e ε v0 cons_le_sum_pairs
  obtain ⟨h0, h1⟩ := root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε v0 nu_lt_one
  have moller_character_formula : 0 < d := Nat.pos_of_dvd_of_pos hd hε
  have h_log_height_nonneg_2 : Nat.card Q ≠ 0 := by
    intro h
    rw [h] at hQ
    exact moller_character_formula.ne' (Nat.eq_zero_of_zero_dvd hQ)
  have : Finite Q := Nat.finite_of_card_ne_zero h_log_height_nonneg_2
  have mat_vec_eq_delta : Nat.card φ.range ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card _
  have hcd : Nat.card φ.range ∣ d := mat_vec_eq_delta.trans hQ
  have h_coeff_eq_13 : Nat.card φ.range ∣ ε := hcd.trans hd
  have hc0 : 0 < Nat.card φ.range := Nat.pos_of_dvd_of_pos h_coeff_eq_13 hε
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← nu_lt_one, zpow_mul, zpow_natCast]
  have h_uniformizer : ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 →
      ∃ m : ℤ, e.v.ν z = e.v.ν v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
    intro z hz hzf norm_nonneg_z
    obtain ⟨k, hk⟩ := valuation_power_from_galois_fixed e hW hG Γ hΓ Q φ z hz hzf norm_nonneg_z
    refine ⟨k, ?_⟩
    apply (pow_left_inj₀ (e.v.ν.nonneg _) (zpow_pos h0 _).le hc0.ne').1
    rw [hk, key, ← zpow_natCast (e.v.ν v0 ^ (k * (ε / Nat.card φ.range : ℕ) : ℤ)), ← zpow_mul]
    congr 1
    have hε' : (ε : ℤ) = (Nat.card φ.range : ℤ) * ((ε / Nat.card φ.range : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' h_coeff_eq_13).symm
    rw [hε']
    ring
  have hres : ∀ τ : ℂ ≃+* ℂ, e.matroid_isomorphism τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 → e.v.ν (τ z - z) < e.v.ν z := by
    intro τ hτ tau_fixes_f z hz hzf norm_nonneg_z
    obtain ⟨m, hm⟩ := h_uniformizer z hz hzf norm_nonneg_z
    have h_sum_pairs_bound := root_nonzero_p_adic_valuation_galois_2 e ε hε v0 cons_le_sum_pairs
    have rational_in_zmultiples_implies_zero : v0 ^ (m * (ε / Nat.card φ.range : ℕ)) ≠ 0 := zpow_ne_zero _ h_sum_pairs_bound
    have hνf : e.v.ν (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = e.v.ν z := by rw [map_zpow₀, hm]
    have h_third_component_6 : τ (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
      rw [map_zpow₀, tau_fixes_f _ (generator_in_adjoin_p_adic_valuation_galois_2 e v0)]
    have h_quaternion_member : ∀ a : e.K, τ a = a := fun a => tau_fixes_f _ (base_field_in_adjoin e v0 _ a.2)
    have hzpos : 0 < e.v.ν z := e.v.ν.pos norm_nonneg_z
    have hu : e.v.ν (z / v0 ^ (m * (ε / Nat.card φ.range : ℕ))) ≤ 1 := by
      rw [map_div₀, hνf, div_self hzpos.ne']
    have hr := auto_close_under_valuation e hW τ hτ h_quaternion_member _ hu
    rw [map_div₀, h_third_component_6, ← sub_div, map_div₀, hνf] at hr
    exact (div_lt_one hzpos).1 hr
  have h_fixed_point_action : ∀ t : Γ, ∀ z, (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → ∀ κ : Γ, φ κ = 1 → κ.1 (t.1 z) = t.1 z := by
    intro t z hz κ hκ
    have h2 : φ (t⁻¹ * κ * t) = 1 := by rw [map_mul, map_mul, hκ, mul_one, map_inv, inv_mul_cancel]
    have h3 := hz _ h2
    calc κ.1 (t.1 z) = (t * (t⁻¹ * κ * t)).1 z := by rw [show t * (t⁻¹ * κ * t) = κ * t by group]; rfl
      _ = t.1 ((t⁻¹ * κ * t).1 z) := rfl
      _ = t.1 z := by rw [h3]
  have h_rho_fixes_j : ∀ τ : ℂ ≃+* ℂ, e.matroid_isomorphism τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      τ x = x := by
    intro τ hτ tau_fixes_f
    have h_quaternion_member : ∀ a : e.K, τ a = a := fun a => tau_fixes_f _ (base_field_in_adjoin e v0 _ a.2)
    let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => h_quaternion_member ⟨a, ha⟩⟩⟩
    have hq_exists : φ t ^ d = 1 := by
      obtain ⟨r, hr⟩ := hQ
      rw [hr, pow_mul, pow_card_eq_one', one_pow]
    have htd : (τ ^ d) x = x := hxf (t ^ d) (by rw [map_pow, hq_exists])
    by_contra kernel_nonzero
    have hy0 : τ x - x ≠ 0 := sub_ne_zero.2 kernel_nonzero
    have hyA : IsAlgebraic e.K (τ x - x) :=
      ((algebraic_preserved_under_automorphism_p_adic_valuation_galois_2 e τ h_quaternion_member x hx).isIntegral.sub hx.isIntegral).isAlgebraic
    have hyf : ∀ κ : Γ, φ κ = 1 → κ.1 (τ x - x) = τ x - x := by
      intro κ hκ
      rw [map_sub, hxf κ hκ, h_fixed_point_action t x hxf κ hκ]
    have hlt := hres τ hτ tau_fixes_f (τ x - x) hyA hyf hy0
    have house_pow_le_pow_house : ∀ i : ℕ, e.v.ν ((τ ^ i) (τ x - x) - (τ x - x)) < e.v.ν (τ x - x) := by
      intro i
      induction i with
      | zero =>
        rw [pow_zero]
        show e.v.ν ((τ x - x) - (τ x - x)) < _
        rw [sub_self, AbsoluteValue.map_zero]
        exact e.v.ν.pos hy0
      | succ i ih =>
        have h3 : (τ ^ (i + 1)) (τ x - x) - (τ x - x) =
            τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x)) := by
          rw [pow_succ']
          show τ ((τ ^ i) (τ x - x)) - (τ x - x) = τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x))
          rw [map_sub τ ((τ ^ i) (τ x - x)) (τ x - x)]
          ring
        rw [h3]
        exact lt_of_le_of_lt (e.v.le_add_dup _ _) (max_lt (by rw [hτ]; exact ih) hlt)
    have hsum : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) = 0 := by
      have h3 : ∀ i, (τ ^ i) (τ x - x) = (τ ^ (i + 1)) x - (τ ^ i) x := by
        intro i
        rw [map_sub, pow_succ]
        rfl
      rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_range_sub (fun i => (τ ^ i) x), htd,
        pow_zero]
      exact sub_self x
    have hsplit : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) =
        (d : ℂ) * (τ x - x) + ∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h_degree_eq_5 : e.v.ν ((d : ℂ) * (τ x - x)) = e.v.ν (τ x - x) := by
      rw [AbsoluteValue.map_mul, valuation_of_coprime_nat_p_adic_valuation_galois_2 e d ?_, one_mul]
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2
        (Nat.not_dvd_of_pos_of_lt moller_character_formula (lt_of_le_of_lt (Nat.le_of_dvd hε hd) hεp)))
    have h_j_bound_2 : e.v.ν (∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x))) <
        e.v.ν ((d : ℂ) * (τ x - x)) := by
      rw [h_degree_eq_5]
      exact valuation_of_finite_sum_bounded e _ _ (e.v.ν.pos hy0) _ (fun i _ => house_pow_le_pow_house i)
    have h4 := valuation_strict_dominance_p_adic_valuation_galois_2 e h_j_bound_2
    rw [← hsplit, hsum, AbsoluteValue.map_zero, h_degree_eq_5] at h4
    exact (e.v.ν.pos hy0).ne' h4.symm
  have h_is_integral_7 := root_of_p_is_integral e ε hε v0 cons_le_sum_pairs
  have : FiniteDimensional e.K (IntermediateField.adjoin e.K {v0}) :=
    IntermediateField.adjoin.finiteDimensional h_is_integral_7
  have : Algebra.IsAlgebraic e.K (IntermediateField.adjoin e.K {v0}) := Algebra.IsAlgebraic.of_finite _ _
  refine ⟨fixed_by_all_autos_implies_in_intermediate_field e hG _ x (hx.tower_top (L := IntermediateField.adjoin e.K {v0})) h_rho_fixes_j, fun hx0 => ?_⟩
  obtain ⟨m, hm⟩ := h_uniformizer x hx hxf hx0
  refine ⟨m * (d / Nat.card φ.range : ℕ), ?_⟩
  rw [hm]
  congr 1
  have h5 : ε / Nat.card φ.range = (ε / d) * (d / Nat.card φ.range) := by
    apply Nat.div_eq_of_eq_mul_left hc0
    rw [mul_assoc, Nat.div_mul_cancel hcd, Nat.div_mul_cancel hd]
  rw [h5]
  push_cast
  ring

end

def subfield_ring_equiv_restrict (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F) (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    F ≃+* F where
  toFun x := ⟨g x, h1 x x.2⟩
  invFun x := ⟨g.symm x, h2 x x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : ℂ))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul g (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add g (x : ℂ) (y : ℂ))

theorem subfield_equiv_pow_coeq (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F)
    (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    ∀ (n : ℕ) (x : F), (((subfield_ring_equiv_restrict F g h1 h2 ^ n) x : F) : ℂ) = ((g : ℂ →+* ℂ) ^ n) x := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    intro x
    rw [pow_succ, pow_succ]
    exact ih _

theorem ring_hom_iterated_eigenvector (τ : ℂ →+* ℂ) (ζ v : ℂ) (hK : τ ζ = ζ) (boolean_component_weight : τ v = ζ * v) :
    ∀ n : ℕ, (τ ^ n) v = ζ ^ n * v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) v) = _
    rw [ih, map_mul, map_pow, hK, boolean_component_weight]
    ring

theorem ring_hom_iterated_fixed_point (τ : ℂ →+* ℂ) (a : ℂ) (h : τ a = a) : ∀ n : ℕ, (τ ^ n) a = a := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) a) = a
    rw [ih, h]

section
variable {p : ℕ} (e : Loc p)

theorem cyclotomic_valuation_one (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (η : ℂ) (hη : η ^ ε = 1) (eta_le_one_2 : η ≠ 1) :
    e.v.ν (η - 1) = 1 := by
  have h_nu_eq_one : e.v.ν η = 1 := by
    have h := congrArg e.v.ν hη
    rw [AbsoluteValue.map_pow, AbsoluteValue.map_one] at h
    exact (pow_eq_one_iff_of_nonneg (e.v.ν.nonneg _) hε.ne').1 h
  have hle : e.v.ν (η - 1) ≤ 1 :=
    (valuation_sub_triangle_ineq e η 1).trans (by rw [h_nu_eq_one, AbsoluteValue.map_one, max_self])
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hk : ∀ k : ℕ, e.v.ν (η ^ k - 1) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : η ^ (k + 1) - 1 = η * (η ^ k - 1) + (η - 1) := by ring
      rw [h3]
      refine lt_of_le_of_lt (e.v.le_add_dup _ _) (max_lt ?_ hlt)
      rw [AbsoluteValue.map_mul, h_nu_eq_one, one_mul]
      exact ih
  have h_geom_sum : ∑ k ∈ Finset.range ε, η ^ k = 0 := by
    rw [geom_sum_eq eta_le_one_2, hη, sub_self, zero_div]
  have hsplit : ∑ k ∈ Finset.range ε, η ^ k = (ε : ℂ) + ∑ k ∈ Finset.range ε, (η ^ k - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have val_eq_one_2 : e.v.ν (ε : ℂ) = 1 := valuation_of_coprime_nat_p_adic_valuation_galois_2 e ε (Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp)))
  have hs : e.v.ν (∑ k ∈ Finset.range ε, (η ^ k - 1)) < e.v.ν (ε : ℂ) := by
    rw [val_eq_one_2]
    exact valuation_of_finite_sum_bounded e _ 1 one_pos _ (fun k _ => hk k)
  have h4 := valuation_strict_dominance_p_adic_valuation_galois_2 e hs
  rw [← hsplit, h_geom_sum, AbsoluteValue.map_zero, val_eq_one_2] at h4
  exact zero_ne_one h4

end

theorem opaque_local_main_implication : local_main_implication := by
  unfold local_main_implication existence_of_ramified_extension
  intro hW hG p e ε hε hεp
  obtain ⟨v0, cons_le_sum_pairs⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) hε
  obtain ⟨obtain_laurent, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ ε := ⟨_, Complex.isPrimitiveRoot_exp ε hε.ne'⟩
  have h_zeta_in_k : obtain_laurent ∈ e.K := root_of_unity_in_K e ε hε hεp hζ.pow_eq_one
  have h_sum_pairs_bound := root_nonzero_p_adic_valuation_galois_2 e ε hε v0 cons_le_sum_pairs
  have coeff_ne_zero_6 : obtain_laurent ≠ 0 := hζ.ne_zero hε.ne'
  have nu_lt_one := valuation_of_root_power e ε v0 cons_le_sum_pairs
  have h_is_integral_7 := root_of_p_is_integral e ε hε v0 cons_le_sum_pairs
  have hdim := power_basis_dim_equals_degree e hW ε hε v0 cons_le_sum_pairs
  obtain ⟨h_nonneg_5, h_one_le_nu⟩ := root_of_valuation_eq_prime_has_val_in_unit_interval e ε hε v0 nu_lt_one
  obtain ⟨h_intro_56, h_height_bound_20, h_quaternion_member, h_val_eq_shift⟩ := exists_autos_mapping_roots e hW hG ε hε v0 (obtain_laurent * v0) cons_le_sum_pairs
    (by rw [mul_pow, hζ.pow_eq_one, one_mul, cons_le_sum_pairs])
  have h_supported_2 : (e.v.σ v0) ^ ε = p := by rw [← map_pow, cons_le_sum_pairs, map_natCast]
  obtain ⟨ρ, h_monic_nonvanishing, h_power_eq, h_scaled_variance⟩ := exists_autos_mapping_roots e hW hG ε hε (e.v.σ v0) v0 h_supported_2 cons_le_sum_pairs
  have h_sigma_10 : ∀ a : e.K, e.v.σ a = ((e.σ a : e.K) : ℂ) := fun a => (e.hK.1 a).symm
  have sigma_symm_coe : ∀ a : e.K, e.v.σ.symm a = ((e.σ.symm a : e.K) : ℂ) := fun a =>
    e.v.σ.injective (by rw [RingEquiv.apply_symm_apply, h_sigma_10, RingEquiv.apply_symm_apply])
  have symm_is_id : ∀ a : e.K, ρ.symm a = a := fun a => ρ.injective (by rw [RingEquiv.apply_symm_apply, h_power_eq])
  have h_symm_apply : ∀ a : e.K, h_intro_56.symm a = a := fun a => h_intro_56.injective (by rw [RingEquiv.apply_symm_apply, h_quaternion_member])
  have sigma_rho_mem : ∀ a : e.K, (e.v.σ.trans ρ) a ∈ e.K := fun a => by
    show ρ (e.v.σ a) ∈ e.K
    rw [h_sigma_10, h_power_eq]
    exact (e.σ a).2
  have h_sigma_trans_symm_mem : ∀ a : e.K, (e.v.σ.trans ρ).symm a ∈ e.K := fun a => by
    show e.v.σ.symm (ρ.symm a) ∈ e.K
    rw [symm_is_id, sigma_symm_coe]
    exact (e.σ.symm a).2
  have h_matroid_iso : e.matroid_isomorphism (e.v.σ.trans ρ) := fun a => by
    show e.v.ν (ρ (e.v.σ a)) = _
    rw [h_monic_nonvanishing, (e.v.fr a).1]
  have hst : ∀ g : ℂ ≃+* ℂ, (∀ a : e.K, g a ∈ e.K) → ∀ x ∈ adjoin_subfield e v0, g x ∈ adjoin_subfield e v0 :=
    fun g hg x hx => ring_hom_preserves_adjoin_p_adic_valuation_galois_2 e ε hε hεp v0 cons_le_sum_pairs h_is_integral_7 (g : ℂ →+* ℂ) hg x hx
  have h_boolean_weight : v0 ∈ adjoin_subfield e v0 := generator_in_adjoin_p_adic_valuation_galois_2 e v0
  have h_zeta_ne_zero : obtain_laurent ∈ adjoin_subfield e v0 := base_field_in_adjoin e v0 _ h_zeta_in_k
  have h_val_psi_iff : (⟨v0, h_boolean_weight⟩ : adjoin_subfield e v0) ∈ valuation_subring_comap_p_adic_valuation_galois_2 e v0 := (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 _).2 h_one_le_nu.le
  let sF : adjoin_subfield e v0 ≃+* adjoin_subfield e v0 :=
    subfield_ring_equiv_restrict _ (e.v.σ.trans ρ) (hst _ sigma_rho_mem) (hst _ h_sigma_trans_symm_mem)
  let adjoin_subfield_equiv : adjoin_subfield e v0 ≃+* adjoin_subfield e v0 :=
    subfield_ring_equiv_restrict _ h_intro_56 (hst h_intro_56 (fun a => by rw [h_quaternion_member]; exact a.2)) (hst h_intro_56.symm (fun a => by rw [h_symm_apply]; exact a.2))
  let fiber_measure_def : (adjoin_subfield e v0)ˣ := Units.mk0 ⟨v0, h_boolean_weight⟩ (fun h => h_sum_pairs_bound (congrArg Subtype.val h))
  let h_mono_result_2 : (adjoin_subfield e v0)ˣ := Units.mk0 ⟨obtain_laurent, h_zeta_ne_zero⟩ (fun h => coeff_ne_zero_6 (congrArg Subtype.val h))
  have hres : ∀ (g : ℂ ≃+* ℂ), e.matroid_isomorphism g → (∀ a : e.K, g a = a) → ∀ y : adjoin_subfield e v0,
      e.v.ν (y : ℂ) ≤ 1 → e.v.ν (g y - y) < 1 := fun g hg h_le_add y hy => auto_close_under_valuation e hW g hg h_le_add _ hy
  let T : bounded_degree_condition_witness_weighted_valuation p ε e.K (adjoin_subfield e v0) :=
    { ι := field_to_adjoin_subfield_ring_hom e v0
      W := e.W
      O := valuation_subring_comap_p_adic_valuation_galois_2 e v0
      ϖ := e.ϖ
      v := fiber_measure_def
      ζ := h_mono_result_2
      σ := e.σ
      s := sF
      τ := adjoin_subfield_equiv
      int := fun a => by
        rw [mem_valuation_subring_iff_p_adic_valuation_galois_2, mem_ring_of_int_iff_valuation_le_one]
        rfl
      laurent_quotient_is_power_series := ⟨(hW.2 p e).1, ⟨valuation_subring_is_noetherian_p_adic_valuation_galois_2 e hW ε hε v0 cons_le_sum_pairs, h_val_psi_iff,
                                       maximal_ideal_is_span e hW ε hε v0 cons_le_sum_pairs ⟨_, h_val_psi_iff⟩ rfl⟩, e.hϖ,
                                       Subtype.ext (by show v0 ^ ε = ((p : adjoin_subfield e v0) : ℂ); rw [cons_le_sum_pairs]; exact (map_natCast (adjoin_subfield e v0).subtype p).symm), e.v.hp.1, hε⟩
      exists_compl_x := ⟨valuation_ring_adic_complete e hW, is_adic_complete_p_adic_valuation_galois_2 e hW ε hε v0 cons_le_sum_pairs ⟨_, h_val_psi_iff⟩ rfl, (hW.2 p e).2.2.2.2.2.1,
                     residue_field_is_alg_closed_p_adic_valuation_galois_2_2 e hW v0⟩
      p_adic_main_theorem := by
        refine ⟨fun a => Subtype.ext ?_, Subtype.ext h_scaled_variance, Subtype.ext h_val_eq_shift, Subtype.ext (h_quaternion_member ⟨obtain_laurent, h_zeta_in_k⟩),
          ?_, ?_, ?_, ?_⟩
        · show ρ (e.v.σ a) = ((e.σ a : e.K) : ℂ)
          rw [h_sigma_10, h_power_eq]
        · refine RingEquiv.ext fun x => Subtype.ext ?_
          rw [subfield_equiv_pow_coeq]
          show ((h_intro_56 : ℂ →+* ℂ) ^ ε) x = (x : ℂ)
          exact auto_agree_on_adjoin_if_agree_on_generator e h_is_integral_7 _ (RingHom.id ℂ)
            (fun a => ring_hom_iterated_fixed_point _ _ (h_quaternion_member a) ε) (fun a => rfl)
            (by rw [ring_hom_iterated_eigenvector _ obtain_laurent v0 (h_quaternion_member ⟨obtain_laurent, h_zeta_in_k⟩) h_val_eq_shift ε, hζ.pow_eq_one, one_mul]; rfl) _ x.2
        · apply Units.ext
          apply Subtype.ext
          show obtain_laurent ^ ε = 1
          exact hζ.pow_eq_one
        · intro x
          constructor
          · intro h
            exact ⟨⟨x, fixed_element_in_adjoin_is_in_base e hW ε hε hεp v0 nu_lt_one h_is_integral_7 hdim obtain_laurent hζ h_intro_56 h_quaternion_member h_val_eq_shift x x.2
              (congrArg Subtype.val h)⟩, Subtype.ext rfl⟩
          · rintro ⟨a, rfl⟩
            exact Subtype.ext (h_quaternion_member a)
        · intro i hi
          by_contra hnd
          have kernel_nonzero : obtain_laurent ^ i ≠ 1 := fun h => hnd (hζ.dvd_of_pow_eq_one i h)
          have hη : (obtain_laurent ^ i) ^ ε = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          have h1 := cyclotomic_valuation_one e ε hε hεp _ hη kernel_nonzero
          rw [mem_valuation_subring_iff_p_adic_valuation_galois_2] at hi
          have hi' : e.v.ν ((obtain_laurent ^ i - 1) / v0) ≤ 1 := hi
          rw [map_div₀, h1] at hi'
          have := one_lt_one_div h_nonneg_5 h_one_le_nu
          linarith
      iso := by
        intro x
        refine ⟨?_, ?_, fun hx => ⟨?_, ?_, ?_⟩⟩
        · rw [mem_valuation_subring_iff_p_adic_valuation_galois_2, mem_valuation_subring_iff_p_adic_valuation_galois_2]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (h_matroid_iso x))
        · rw [mem_valuation_subring_iff_p_adic_valuation_galois_2, mem_valuation_subring_iff_p_adic_valuation_galois_2]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (h_height_bound_20 x))
        · have hx1 := (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 x).1 hx
          rw [mem_valuation_subring_iff_p_adic_valuation_galois_2]
          show e.v.ν ((ρ (e.v.σ x) - (x : ℂ) ^ p) / v0) ≤ 1
          have hlt : e.v.ν (ρ (e.v.σ x) - (x : ℂ) ^ p) < 1 := by
            have h2 : ρ (e.v.σ x) - (x : ℂ) ^ p = (ρ (e.v.σ x) - e.v.σ x) + (e.v.σ x - (x : ℂ) ^ p) := by ring
            rw [h2]
            refine lt_of_le_of_lt (e.v.le_add_dup _ _) (max_lt ?_ ((e.v.fr x).2 hx1))
            exact auto_close_under_valuation e hW ρ h_monic_nonvanishing h_power_eq _ (by rw [(e.v.fr x).1]; exact hx1)
          have hmem : ρ (e.v.σ x) - (x : ℂ) ^ p ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst _ sigma_rho_mem x x.2) (pow_mem x.2 _)
          have hle := valuation_bound_in_adjoin e hW ε hε v0 cons_le_sum_pairs _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · have hx1 := (mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 x).1 hx
          rw [mem_valuation_subring_iff_p_adic_valuation_galois_2]
          show e.v.ν ((h_intro_56 x - (x : ℂ)) / v0) ≤ 1
          have hlt := auto_close_under_valuation e hW h_intro_56 h_height_bound_20 h_quaternion_member _ hx1
          have hmem : h_intro_56 x - (x : ℂ) ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst h_intro_56 (fun a => by rw [h_quaternion_member]; exact a.2) x x.2) x.2
          have hle := valuation_bound_in_adjoin e hW ε hε v0 cons_le_sum_pairs _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · exact polynomial_approximation e hW ε hε v0 cons_le_sum_pairs x hx }
  refine ⟨adjoin_subfield e v0, T, ⟨fun a => rfl, rfl, rfl, rfl, fun x => mem_valuation_subring_iff_p_adic_valuation_galois_2 e v0 x⟩, ?_, ?_⟩
  · intro g hg
    rcases hg with h | h
    · rw [h]
      exact ⟨e.v.σ.trans ρ, h_matroid_iso, fun x => rfl⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact ⟨h_intro_56, h_height_bound_20, fun x => rfl⟩
  · intro d hd Γ Q _ φ hΓ hQ x hx hxf
    exact galois_adjoin_and_valuation_characterization e hW hG ε hε hεp v0 cons_le_sum_pairs d hd Γ Q φ hΓ hQ x hx hxf


end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
