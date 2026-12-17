import Proofs.mv_polynomial_weight_filtration

noncomputable section

namespace multivariate_polynomial_homogeneous.hensel_lifting_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section negative_support_valuation
variable (S : Type) [CommRing S]

private def negative_support_valuation : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _

variable {S}

private theorem sign_threshold_membership {x : ℤ} {a : S} : a ∈ (negative_support_valuation S).F x ↔ 0 ≤ x ∨ a = 0 := by
  change a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

private theorem sign_threshold_monotone : Monotone (negative_support_valuation S).F := fun _ _ h _ ha =>
  sign_threshold_membership.2 ((sign_threshold_membership.1 ha).imp_left h.trans')

private theorem witt_vector_trunc_zero_coefficient_bound {p m : ℕ} (a : WittVector p S) : valuation_weight_filtration.coeff_in_filter_scaled (negative_support_valuation S) 0 m a :=
  fun _ _ => sign_threshold_membership.2 (Or.inl (by simp))

end negative_support_valuation

section frame_span_set
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant R} {m : ℕ}

private theorem frobenius_product (z : σ → WittVector p R) (γ : σ → ℤ)
    (hz : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled F (γ v) m (z v)) (d : σ →₀ ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (valuation_weight_filtration.coeff_in_filter_scaled.one_2 : valuation_weight_filtration.coeff_in_filter_scaled F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

private theorem difference_of_powers_truncation {z z' : WittVector p R} {γ δ : ℤ} (hz : valuation_weight_filtration.coeff_in_filter_scaled F γ m z)
    (hz' : valuation_weight_filtration.coeff_in_filter_scaled F γ m z') (hd : valuation_weight_filtration.coeff_in_filter_scaled F (δ + γ) m (z - z')) (k : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simpa using (valuation_weight_filtration.coeff_in_filter_scaled.zero_2 : valuation_weight_filtration.coeff_in_filter_scaled F δ m (0 : WittVector p R))
  rw [← geom_sum₂_mul]
  refine ((valuation_weight_filtration.coeff_in_filter_scaled.finsum_x (γ := k * γ) fun i hi => ?_).mul hd).approx_eq_gamma (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).approx_eq_gamma ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]
  ring

private theorem product_difference_truncation (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled F (γ v) m (z v)) (hz' : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled F (γ v) m (z' v))
    (hd : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled F (δ + Finsupp.weight γ d) m
      ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (valuation_weight_filtration.coeff_in_filter_scaled.zero_2 : valuation_weight_filtration.coeff_in_filter_scaled F δ m (0 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).approx_eq_gamma (by ring)).add
      (((difference_of_powers_truncation (hz v) (hz' v) (hd v) k).mul (frobenius_product z' γ hz' b)).approx_eq_gamma (by ring))

end frame_span_set

section weights

private theorem weight_of_ideal_power_times_p_pow {p : ℕ} [Fact p.Prime] {κ : Type} {m : ℕ}
    (J : grid_index_type fun _ : κ => m + 1) :
    field_extension_degree p 1 J * (p : ℝ) ^ m = Finsupp.weight (weight_of_element p) J := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine mul_left_cancel₀ hp ?_
  rw [← p_pow_relation (m + 1) J]
  ring

private theorem weight_sum_elim_decomposition {ν κ : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

private theorem sum_of_naturals_at_least_one {ι : Type} [Fintype ι] {f : ι → ℕ} {i : ι} (h : f i ≠ 0) :
    1 ≤ ∑ i, (f i : ℤ) := by
  have := Finset.single_le_sum (fun j _ => Int.natCast_nonneg (f j)) (Finset.mem_univ i)
  omega

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

variable (p) in
private abbrev valuation_ideal_filter {ι : Type} {dep : ι → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (k : ℤ) :
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound S dep) :=
  filtration_from_ball Φ (k • Finsupp.weight (weight_of_element p))

private theorem teichmuller_map_preserves_filtration_single {σ : Type} {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S} (ha : valuation_weight_filtration.coeff_in_filter_scaled Φ γ m a) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_ball Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := fun j hj => by
  rw [WittVector.map_coeff]
  exact transformed_filter_membership w (ha j hj)

private theorem single_indicator {ι : Type} {dep : ι → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (k : ℤ) (m : ℕ) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p Φ k) (-k) m (teichm_ller_lift p dep S l) :=
  indicator_divisibility _ l m fun v _ => transformed_filter_contains_scaled_element v (by simp [Finsupp.weight_single, weight_of_element])

end points

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S] [Fintype ν] [Finite κ] {m : ℕ}
  {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}

private theorem eval2_truncation_bound {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hΦ : Monotone Φ.F) {c : ℕ}
    (hN : ∀ i a, valuation_weight_filtration.coeff_in_filter_scaled Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : witt_vector_family p ν (computable_with_exp_bound S fun _ : κ => m + 1)}
    (hc : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p Φ (2 * c)) (-c) m (η i))
    (h1 : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1) (-1) m (η i)) (i : ν) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p Φ (2 * c)) (-c) m
        (eval₂ (WittVector.map C) (Sum.elim η (teichm_ller_lift p _ S)) (N i)) ∧
      valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1) (-1) m
        (eval₂ (WittVector.map C) (Sum.elim η (teichm_ller_lift p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  have key (d : ν ⊕ κ →₀ ℕ) (hd : d ∈ (N i).support) :
      2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
        1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
    have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := by positivity
    have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
    rcases hsupp i d hd with ⟨k, hk⟩ | h
    · constructor <;> linarith [sum_of_naturals_at_least_one (f := fun k => d (.inr k)) hk]
    · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
      constructor <;> linarith
  rw [eval₂_eq]
  constructor <;> refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun d hd => ?_
  · have hz (v : ν ⊕ κ) : valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p Φ (2 * c))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
        (Sum.elim η (teichm_ller_lift p _ S) v) := by
      rcases v with l | l
      · exact hc l
      · exact single_indicator Φ _ m l
    refine ((teichmuller_map_preserves_filtration_single _ (hN i d)).mul (frobenius_product _ _ hz d)).mono (transformed_filter_monotone hΦ _) ?_
    rw [weight_sum_elim_decomposition]
    nlinarith [mul_le_mul_of_nonneg_left (key d hd).1 (Int.natCast_nonneg c)]
  · have hz (v : ν ⊕ κ) : valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1)
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (teichm_ller_lift p _ S) v) := by
      rcases v with l | l
      · exact h1 l
      · exact single_indicator (negative_support_valuation S) 1 m l
    refine ((teichmuller_map_preserves_filtration_single _ (witt_vector_trunc_zero_coefficient_bound ((N i).coeff d))).mul (frobenius_product _ _ hz d)).mono
      (transformed_filter_monotone sign_threshold_monotone _) ?_
    rw [weight_sum_elim_decomposition]
    linarith [(key d hd).2]

private theorem eval2_difference_truncation
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : witt_vector_family p ν (computable_with_exp_bound S fun _ : κ => m + 1)} {r : ℤ}
    (hη : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1) (-1) m (η i))
    (eta_bound : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1) (-1) m (η' i))
    (hd : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1) (-r - 1) m (η i - η' i)) (i : ν) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1) (-r - 2) m
      (eval₂ (WittVector.map C) (Sum.elim η (teichm_ller_lift p _ S)) (N i) -
        eval₂ (WittVector.map C) (Sum.elim η' (teichm_ller_lift p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  rw [eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (teichm_ller_lift p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (teichm_ller_lift p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v boolean_component_weight => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp boolean_component_weight)
      · rfl
    rw [he, sub_self, mul_zero]
    exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
  push Not at hA
  obtain ⟨l, hl⟩ := hA
  have hz (ζ : witt_vector_family p ν (computable_with_exp_bound S fun _ : κ => m + 1))
      (hζ : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1) (-1) m (ζ i)) (v : ν ⊕ κ) :
      valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1) (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim ζ (teichm_ller_lift p _ S) v) := by
    rcases v with l | l
    · exact hζ l
    · exact single_indicator (negative_support_valuation S) 1 m l
  have h_forall_k_j (v : ν ⊕ κ) : valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1)
      (-r + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
      (Sum.elim η (teichm_ller_lift p _ S) v - Sum.elim η' (teichm_ller_lift p _ S) v) := by
    rcases v with l | l
    · exact (hd l).approx_eq_gamma (by simp only [Sum.elim_inl]; ring)
    · simp only [Sum.elim_inr, sub_self]
      exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
  refine ((teichmuller_map_preserves_filtration_single _ (witt_vector_trunc_zero_coefficient_bound ((N i).coeff d))).mul (product_difference_truncation _ _
      _ _ (hz η hη) (hz η' eta_bound) h_forall_k_j d)).mono (transformed_filter_monotone sign_threshold_monotone _) ?_
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
  have h1 := sum_of_naturals_at_least_one (f := fun l => d (.inl l)) hl
  rw [weight_sum_elim_decomposition]
  rcases hsupp i d hd' with ⟨k, hk⟩ | h
  · linarith [sum_of_naturals_at_least_one (f := fun k => d (.inr k)) hk]
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end iteration

theorem lifting_coefficient_bound_holds : lifting_coefficient_bound := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  obtain ⟨η, h_cc_nonzero, hη⟩ : ∃ η : ℕ → witt_vector_family p ν (computable_with_exp_bound S fun _ : κ => m + 1), η 0 = 0 ∧
      ∀ r i, η (r + 1) i = eval₂ (WittVector.map C) (Sum.elim (η r) (teichm_ller_lift p _ S)) (N i) :=
    ⟨fun r => (fun η i => eval₂ (WittVector.map C) (Sum.elim η (teichm_ller_lift p _ S)) (N i))^[r] 0, rfl,
      fun r i => congrFun (Function.iterate_succ_apply' _ _ _) i⟩
  have good (r : ℕ) (i : ν) :
      valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p Φ (2 * c)) (-c) m (η r i) ∧
        valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1) (-1) m (η r i) := by
    induction r generalizing i with
    | zero => simpa [h_cc_nonzero] using ⟨valuation_weight_filtration.coeff_in_filter_scaled.zero_2, valuation_weight_filtration.coeff_in_filter_scaled.zero_2⟩
    | succ r ih =>
      rw [hη]
      exact eval2_truncation_bound hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff (r : ℕ) (i : ν) :
      valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p (negative_support_valuation S) 1) (-r - 1) m (η (r + 1) i - η r i) := by
    induction r generalizing i with
    | zero => simpa [h_cc_nonzero] using (good 1 i).2
    | succ r ih =>
      rw [hη (r + 1) i, hη r i]
      exact (eval2_difference_truncation hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i).approx_eq_gamma
        (by push_cast; ring)
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨η (t * p ^ m), fun i j hj => ⟨?_, fun J => ?_, ?_⟩⟩
  · rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
    intro J left_kernel_of_one_minus_eps
    rcases sign_threshold_membership.1 (graded_valuation_membership_iff.1 ((good _ i).2 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, div_le_iff₀ pm_intertwining, weight_of_ideal_power_times_p_pow]
      have h1 : (p : ℤ) ^ j ≤ Finsupp.weight (weight_of_element p) J := by simpa using h0
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp left_kernel_of_one_minus_eps)
  · refine hΦ ?_ (graded_valuation_membership_iff.1 ((good _ i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, weight_eq_sum_coeff]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e : eval₂ (WittVector.map C) (Sum.elim (η (t * p ^ m)) (teichm_ller_lift p _ S)) (N i) =
        η (t * p ^ m + 1) i := by
      rw [hη]
    rw [e, ← neg_sub, weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
    intro J left_kernel_of_one_minus_eps
    rcases sign_threshold_membership.1 (graded_valuation_membership_iff.1 ((diff (t * p ^ m) i).tag_negate j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, ← mul_le_mul_iff_of_pos_right pm_intertwining, weight_of_ideal_power_times_p_pow]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ Finsupp.weight (weight_of_element p) J := by
        simp only [one_smul] at h0
        linarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp left_kernel_of_one_minus_eps)

end multivariate_polynomial_homogeneous.hensel_lifting_filtration
