import Proofs.witt_vector_coefficient_bounds_2

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

section section_name_38
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private lemma witt_vector_decomposition_witt_vector_valuation_filtration_3 (x : WittVector p R) :
    x = WittVector.teichmuller p (x.coeff 0) + WittVector.verschiebung (x.shift 1) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · cases n with
    | zero => simp [WittVector.teichmuller_coeff_zero, WittVector.verschiebung_coeff_zero]
    | succ n =>
      rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, WittVector.verschiebung_coeff_succ,
        WittVector.shift_coeff, zero_add, Nat.add_comm]
  · intro k
    cases k with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ k => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ k.succ_pos)

private lemma witt_vector_mul_truncation {x y : WittVector p R} {n : ℕ}
    (hy : ∀ i < n, y.coeff i = 0) : ∀ i < n, (x * y).coeff i = 0 := by
  intro i hi
  rw [WittVector.eq_iterate_verschiebung hy, mul_comm, WittVector.iterate_verschiebung_mul_left]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi

private lemma witt_vector_add_truncation {x y : WittVector p R} {n : ℕ} (hy : ∀ i < n, y.coeff i = 0) :
    ∀ i < n, (x + y).coeff i = x.coeff i := by
  intro i hi
  have h0 : WittVector.truncate n y = 0 := by
    ext k
    rw [WittVector.coeff_truncate, hy k k.isLt, TruncatedWittVector.coeff_zero]
  have h : WittVector.truncate n (x + y) = WittVector.truncate n x := by
    rw [map_add, h0, add_zero]
  have := congrArg (fun z => TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n) z) h
  simpa only [WittVector.coeff_truncate] using this

variable [CharP R p]

private lemma frobenius_teichmuller (r : R) :
    WittVector.frobenius (WittVector.teichmuller p r) = WittVector.teichmuller p (r ^ p) := by
  ext n
  rw [WittVector.coeff_frobenius_charP]
  cases n with
  | zero => simp only [WittVector.teichmuller_coeff_zero]
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos,
      WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, zero_pow (Fact.out : p.Prime).ne_zero]

private lemma teichmuller_mul_coeff_frobenius_ghost_teichmuller (n : ℕ) : ∀ (r : R) (x : WittVector p R),
    (WittVector.teichmuller p r * x).coeff n = r ^ p ^ n * x.coeff n := by
  induction n with
  | zero =>
    intro r x
    simp only [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, pow_zero, pow_one]
  | succ n ih =>
    intro r x
    have h1 : WittVector.teichmuller p r * WittVector.teichmuller p (x.coeff 0) =
        WittVector.teichmuller p (r * x.coeff 0) := (map_mul (WittVector.teichmuller p) _ _).symm
    have h2 : WittVector.teichmuller p r * WittVector.verschiebung (x.shift 1) =
        WittVector.verschiebung (WittVector.teichmuller p (r ^ p) * x.shift 1) := by
      rw [mul_comm, ← WittVector.verschiebung_mul_frobenius, frobenius_teichmuller, mul_comm]
    have h3 : WittVector.teichmuller p r * x = WittVector.teichmuller p (r * x.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (r ^ p) * x.shift 1) := by
      conv_lhs => rw [witt_vector_decomposition_witt_vector_valuation_filtration_3 x]
      rw [mul_add, h1, h2]
    rw [h3, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ _ n.succ_pos,
      zero_add, WittVector.verschiebung_coeff_succ, ih, WittVector.shift_coeff, ← pow_mul,
      ← pow_succ', Nat.add_comm 1 n]
    intro k
    cases k with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ k => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ k.succ_pos)

private lemma witt_vector_pow_truncation {c : WittVector p R} (hc : c.coeff 0 = 0) :
    ∀ k i, i < k → (c ^ k).coeff i = 0 := by
  have hV : c = WittVector.verschiebung^[1] (c.shift 1) :=
    WittVector.eq_iterate_verschiebung (fun i hi => by
      have : i = 0 := by omega
      subst this; exact hc)
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have hk : c ^ k = WittVector.verschiebung^[k] ((c ^ k).shift k) :=
      WittVector.eq_iterate_verschiebung ih
    have h : c ^ (k + 1) = WittVector.verschiebung^[k] ((c ^ k).shift k) *
        WittVector.verschiebung^[1] (c.shift 1) := by
      rw [← hk, ← hV, pow_succ]
    rw [h, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi

end section_name_38

private lemma neumann_series_identity {R : Type} [CommRing R] (u u₁ t : R) (h : u * u₁ = 1) (n : ℕ) :
    u₁ = t * ∑ i ∈ Finset.range n, (1 - u * t) ^ i + u₁ * (1 - u * t) ^ n := by
  have h1 := mul_neg_geom_sum (1 - u * t) n
  rw [sub_sub_cancel] at h1
  linear_combination (-u₁) * h1 + (t * ∑ i ∈ Finset.range n, (1 - u * t) ^ i) * h

theorem base_to_coefficient_bound_implication : implies_base_to_coefficient_bound := by
  intro sl_condition hSub p _ m K S _ _ _ _ u u₁ h_u_le_pow13 j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · have h0 : u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j = 0 := Subsingleton.elim _ _
    rw [h0]
    exact zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨hmono, house_one_le_one_house_function_and_theta_polynomials, hmul, hgen, -, -, -, -⟩ := sl_condition p K (m + 1) Unit S (fun _ => u)
  set J := witt_filter_submodule p K (m + 1) (fun _ : Unit => u) with left_kernel_of_one_minus_eps
  set ub := u.coeff 0 with select_local_pick_structure
  set b := u₁.coeff 0 with b_def_3
  have h_has_fderiv_5 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : ub * b = 1 := by
    have := congrArg (fun z => WittVector.coeff z 0) h_u_le_pow13
    simpa only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] using this
  have hcomp : ∀ i ≤ m, u.coeff i ∈ J (((p ^ i : ℕ) : ℝ) / (p : ℝ) ^ m) := by
    intro i hi
    have h := hgen () i (by omega)
    have e : (1 : ℝ) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ (m + 1) = ((p ^ i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      rw [one_mul, pow_succ, pow_succ, mul_div_mul_right _ _ h_has_fderiv_5.ne', Nat.cast_pow]
    rw [e] at h
    exact h
  have hu0 : ub ∈ J ((1 : ℕ) / (p : ℝ) ^ m) := by simpa using hcomp 0 (Nat.zero_le _)
  have house_pow_le_pow_house : ∀ k : ℕ, ub ^ k ∈ J ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    induction k with
    | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) / (p : ℝ) ^ m = (k : ℝ) / (p : ℝ) ^ m + (1 : ℕ) / (p : ℝ) ^ m := by
        push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih hu0
  let Φ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else (J ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap (LinearMap.mulLeft K (ub ^ a.toNat))
  have h_iff_membership : ∀ (a : ℕ) (s : S), s ∈ Φ (a : ℤ) ↔ ub ^ a * s ∈ J ((a : ℝ) / (p : ℝ) ^ m) := by
    intro a s
    simp only [Φ, if_neg (by omega : ¬ ((a : ℤ) < 0)), Int.toNat_natCast, Submodule.mem_comap,
      LinearMap.mulLeft_apply]
  have h_neg_eq_bot : ∀ a : ℤ, a < 0 → Φ a = ⊥ := by
    intro a ha
    simp only [Φ, if_pos ha]
  have phi_monotone_2 : Monotone Φ := by
    intro a c hac
    by_cases ha : a < 0
    · rw [h_neg_eq_bot a ha]; exact bot_le
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
    obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (not_lt.mp ha) hac)
    have a_le_c : a' ≤ c' := by exact_mod_cast hac
    intro s hs
    rw [h_iff_membership] at hs ⊢
    have e1 : ub ^ c' * s = ub ^ (c' - a') * (ub ^ a' * s) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel a_le_c]
    have e2 : (c' : ℝ) / (p : ℝ) ^ m = ((c' - a' : ℕ) : ℝ) / (p : ℝ) ^ m + (a' : ℝ) / (p : ℝ) ^ m := by
      rw [Nat.cast_sub a_le_c]; ring
    rw [e1, e2]
    exact hmul _ _ _ _ (house_pow_le_pow_house _) hs
  have one_mem_phi_zero : (1 : S) ∈ Φ 0 := by
    have h := (h_iff_membership 0 1).2 (by simpa using house_one_le_one_house_function_and_theta_polynomials)
    exact h
  have phi_submultiplicative : ∀ a c, Φ a * Φ c ≤ Φ (a + c) := by
    intro a c
    by_cases ha : a < 0
    · rw [h_neg_eq_bot a ha, Submodule.bot_mul]; exact bot_le
    by_cases hc : c < 0
    · rw [h_neg_eq_bot c hc, Submodule.mul_bot]; exact bot_le
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
    obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hc)
    rw [Submodule.mul_le]
    intro s hs t ht
    rw [h_iff_membership] at hs ht
    rw [← Nat.cast_add, h_iff_membership]
    have e1 : ub ^ (a' + c') * (s * t) = (ub ^ a' * s) * (ub ^ c' * t) := by ring
    have e2 : ((a' + c' : ℕ) : ℝ) / (p : ℝ) ^ m = (a' : ℝ) / (p : ℝ) ^ m + (c' : ℝ) / (p : ℝ) ^ m := by
      push_cast; ring
    rw [e1, e2]
    exact hmul _ _ _ _ hs ht
  have chosen_prop : ∀ (k : ℕ) (s : S), s ∈ J ((k : ℝ) / (p : ℝ) ^ m) → b ^ k * s ∈ Φ (k : ℤ) := by
    intro k s hs
    rw [h_iff_membership, ← mul_assoc, ← mul_pow, hb, one_pow, one_mul]
    exact hs
  obtain ⟨h_sum_mul_sub_mul, h_nonneg_invariance, -⟩ := hSub p m K S Empty Φ (fun _ => 0) phi_monotone_2 one_mem_phi_zero phi_submultiplicative
  let G : ℤ → WittVector p S → Prop := fun γ a =>
    ∀ j ≤ m, a.coeff j ∈ Φ (-((p : ℤ) ^ j * (γ - 2 * (j : ℤ))))
  have hw : ∀ I : spanning_communicator_condition (fun _ : Empty => m + 1), Finsupp.weight (fun _ => (0 : ℤ)) I = 0 := by
    intro I; simp [Finsupp.weight_apply]
  have hto : ∀ γ a, G γ a → ∀ j ≤ m, ∀ I : spanning_communicator_condition (fun _ : Empty => m + 1),
      ((WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Empty => m + 1) a).coeff j).coeff I ∈
        Φ (Finsupp.weight (fun _ => (0 : ℤ)) I - (p : ℤ) ^ j * (γ - 2 * (j : ℤ))) := by
    intro γ a ha j hj I
    rw [hw, zero_sub, WittVector.map_coeff, MvPolynomial.coeff_C]
    split_ifs
    · exact ha j hj
    · exact zero_mem _
  have h_rk_apply : ∀ γ (a : WittVector p S), (∀ j ≤ m, ∀ I : spanning_communicator_condition (fun _ : Empty => m + 1),
      ((WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Empty => m + 1) a).coeff j).coeff I ∈
        Φ (Finsupp.weight (fun _ => (0 : ℤ)) I - (p : ℤ) ^ j * (γ - 2 * (j : ℤ)))) → G γ a := by
    intro γ a ha j hj
    have h := ha j hj 0
    rw [hw, zero_sub, WittVector.map_coeff, MvPolynomial.coeff_zero_C] at h
    exact h
  have closure_under_add : ∀ γ a c, G γ a → G γ c → G γ (a + c) := by
    intro γ a c ha hc
    have h := (h_sum_mul_sub_mul γ _ _ (hto γ a ha) (hto γ c hc)).1
    rw [← map_add] at h
    exact h_rk_apply γ _ h
  have h_neg_closure : ∀ γ a, G γ a → G γ (-a) := by
    intro γ a ha
    have h := (h_sum_mul_sub_mul γ _ _ (hto γ a ha) (hto γ a ha)).2
    rw [← map_neg] at h
    exact h_rk_apply γ _ h
  have mul_closed : ∀ γ γ' a c, G γ a → G γ' c → G (γ + γ') (a * c) := by
    intro γ γ' a c ha hc
    have h := h_nonneg_invariance γ γ' _ _ (hto γ a ha) (hto γ' c hc)
    rw [← map_mul] at h
    exact h_rk_apply (γ + γ') _ h
  have g_zero_all : ∀ γ, G γ 0 := by
    intro γ j _
    rw [WittVector.zero_coeff]
    exact zero_mem _
  have g_zero_one : G 0 1 := by
    intro j _
    cases j with
    | zero =>
      rw [WittVector.one_coeff_zero]
      simpa using one_mem_phi_zero
    | succ j =>
      rw [WittVector.one_coeff_eq_of_pos p S (j + 1) j.succ_pos]
      exact zero_mem _
  have hT : G (-1) (WittVector.teichmuller p b) := by
    intro j _
    cases j with
    | zero =>
      rw [WittVector.teichmuller_coeff_zero]
      have h := chosen_prop 1 1 (by simpa using hmono (by positivity : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / (p : ℝ) ^ m) house_one_le_one_house_function_and_theta_polynomials)
      rw [pow_one, mul_one] at h
      have e : -((p : ℤ) ^ (0 : ℕ) * (-1 - 2 * ((0 : ℕ) : ℤ))) = ((1 : ℕ) : ℤ) := by simp
      rw [e]
      exact h
    | succ j =>
      rw [WittVector.teichmuller_coeff_pos p _ _ j.succ_pos]
      exact zero_mem _
  have hA : G 0 (WittVector.teichmuller p b * u) := by
    intro j hj
    rw [teichmuller_mul_coeff_frobenius_ghost_teichmuller]
    have h := chosen_prop (p ^ j) (u.coeff j) (hcomp j hj)
    cases j with
    | zero =>
      have e : b ^ p ^ 0 * u.coeff 0 = 1 := by
        simp only [pow_zero, pow_one]
        rw [← select_local_pick_structure, mul_comm, hb]
      rw [e]
      simpa using one_mem_phi_zero
    | succ j =>
      refine phi_monotone_2 ?_ h
      have h1 : (0 : ℤ) < (p : ℤ) ^ (j + 1) :=
        pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      push_cast
      nlinarith
  have hc0 : (1 - WittVector.teichmuller p b * u).coeff 0 = 0 := by
    have h := congrArg (fun z => WittVector.coeff z 0)
      (sub_add_cancel (1 : WittVector p S) (WittVector.teichmuller p b * u))
    simp only [WittVector.add_coeff_zero, WittVector.one_coeff_zero, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero] at h
    rw [← select_local_pick_structure, mul_comm b ub, hb] at h
    linear_combination h
  set c := 1 - WittVector.teichmuller p b * u with h_c_def_4
  have h_continuous_on_5 : G 0 c := by
    rw [h_c_def_4, sub_eq_add_neg]
    exact closure_under_add 0 _ _ g_zero_one (h_neg_closure 0 _ hA)
  have g_powers : ∀ i : ℕ, G 0 (c ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero]; exact g_zero_one
    | succ i ih =>
      rw [pow_succ]
      have h := mul_closed 0 0 _ _ ih h_continuous_on_5
      rw [add_zero] at h
      exact h
  have h_step_witness : ∀ n : ℕ, G 0 (∑ i ∈ Finset.range n, c ^ i) := by
    intro n
    induction n with
    | zero => rw [Finset.sum_range_zero]; exact g_zero_all 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact closure_under_add 0 _ _ ih (g_powers n)
  have scaled_denominator_result : G (-1) (WittVector.teichmuller p b * ∑ i ∈ Finset.range (m + 1), c ^ i) := by
    have h := mul_closed (-1) 0 _ _ hT (h_step_witness (m + 1))
    rw [add_zero] at h
    exact h
  have hsplit := neumann_series_identity u u₁ (WittVector.teichmuller p b) h_u_le_pow13 (m + 1)
  rw [mul_comm u (WittVector.teichmuller p b), ← h_c_def_4] at hsplit
  have ideal_restriction_norm_bound : ∀ i < m + 1, (u₁ * c ^ (m + 1)).coeff i = 0 :=
    witt_vector_mul_truncation (witt_vector_pow_truncation hc0 (m + 1))
  have hj' : u₁.coeff j = (WittVector.teichmuller p b * ∑ i ∈ Finset.range (m + 1), c ^ i).coeff j := by
    conv_lhs => rw [hsplit]
    exact witt_vector_add_truncation ideal_restriction_norm_bound j (by omega)
  have hfin := scaled_denominator_result j hj
  rw [← hj'] at hfin
  have e : -((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
    push_cast; ring
  rw [e, h_iff_membership] at hfin
  exact hfin

end bounded_height_framework_2.witt_vector_valuation_filtration
