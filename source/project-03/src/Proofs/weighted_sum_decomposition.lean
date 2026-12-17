module
public import Proofs.simplex_volume_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial MeasureTheory

private def fold_index_below_n (n : ℕ) (k : Fin (2 * n - 1)) : ℕ := if (k : ℕ) < n then k else k - n + 1

private theorem fold_index_lt_n (n : ℕ) (k : Fin (2 * n - 1)) : fold_index_below_n n k < n := by
  have := k.2
  unfold fold_index_below_n
  split_ifs <;> omega

private def equiv_option_to_sigma_type (n : ℕ) (hn : 1 ≤ n) : Option (Fin (2 * n - 1)) ≃ tree_node_tree_pullback_submodule (const_dep_two n) where
  toFun
    | none => ⟨(1, 0), by simp only [const_dep_two]; omega⟩
    | some k => ⟨(if (k : ℕ) < n then 0 else 1, fold_index_below_n n k), fold_index_lt_n n k⟩
  invFun v :=
    if v.1.1 = 0 then some ⟨v.1.2, by have := v.2; simp only [const_dep_two] at this; omega⟩
    else if v.1.2 = 0 then none
    else some ⟨v.1.2 + n - 1, by have := v.2; simp only [const_dep_two] at this; omega⟩
  left_inv o := by
    rcases o with _ | k
    · simp
    · have := k.2
      by_cases h : (k : ℕ) < n
      · simp [h, fold_index_below_n]
      · have h2 : ¬ (k : ℕ) - n + 1 = 0 := by omega
        simp only [h, ite_false, fold_index_below_n, one_ne_zero, h2]
        congr 1
        ext
        simp only
        omega
  right_inv v := by
    obtain ⟨⟨l, j⟩, hj⟩ := v
    simp only [const_dep_two] at hj
    fin_cases l
    · simp [fold_index_below_n, hj]
      rfl
    · rcases j with _ | j
      · simp
        rfl
      · simp only [Fin.mk_one, one_ne_zero, ite_false, Nat.add_one_ne_zero]
        have h1 : ¬ j + 1 + n - 1 < n := by omega
        simp only [h1, ite_false, fold_index_below_n]
        congr 2
        omega

private theorem sum_decompose_via_equiv (n : ℕ) (hn : 1 ≤ n) (f : tree_node_tree_pullback_submodule (const_dep_two n) → ℝ) :
    ∑ v, f v = f (equiv_option_to_sigma_type n hn none) + ∑ k, f (equiv_option_to_sigma_type n hn (some k)) := by
  rw [← (equiv_option_to_sigma_type n hn).sum_comp, Fintype.sum_option]

private theorem weight_function_formula (p n : ℕ) (ω : Fin 2 → ℝ) (a : grid_index_type (const_dep_two n)) :
    field_extension_degree p ω a = ∑ v, ω v.1.1 * monomial_weight p v * a v := by
  rw [field_extension_degree, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul, mul_comm]

private def low_index_finset (n : ℕ) : Finset (Fin (2 * n - 1)) := {k | (k : ℕ) < n}

private theorem low_index_finset_card (n : ℕ) (hn : 1 ≤ n) : (low_index_finset n).card = n := by
  rw [low_index_finset, Fin.card_filter_val_lt]
  omega

private theorem weight_ratio_formula (p n : ℕ) (hn : 1 ≤ n) (k : Fin (2 * n - 1)) :
    monomial_weight p (equiv_option_to_sigma_type n hn (some k)) = (p : ℝ) ^ fold_index_below_n n k * monomial_weight p (equiv_option_to_sigma_type n hn none) := by
  simp only [monomial_weight, equiv_option_to_sigma_type, Equiv.coe_fn_mk, const_dep_two]
  ring

private theorem none_weight_times_power (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p) :
    monomial_weight p (equiv_option_to_sigma_type n hn none) * (p : ℝ) ^ (n - 1) = 1 := by
  have h : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  simp only [monomial_weight, equiv_option_to_sigma_type, Equiv.coe_fn_mk, const_dep_two, zero_add, pow_one, h]
  field_simp

private theorem weight_as_inverse_power (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p)
    (k : Fin (2 * n - 1)) :
    monomial_weight p (equiv_option_to_sigma_type n hn (some k)) = (p : ℝ)⁻¹ ^ (n - 1 - fold_index_below_n n k) := by
  have hl := fold_index_lt_n n k
  have h : (p : ℝ) ^ n = p ^ (fold_index_below_n n k + 1) * p ^ (n - 1 - fold_index_below_n n k) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [monomial_weight, equiv_option_to_sigma_type, Equiv.coe_fn_mk, const_dep_two]
  rw [h, inv_pow]
  field_simp

private theorem constant_weight_sum_expansion (p n : ℕ) (hn : 1 ≤ n) (a : grid_index_type (const_dep_two n)) :
    field_extension_degree p 1 a = monomial_weight p (equiv_option_to_sigma_type n hn none) * a (equiv_option_to_sigma_type n hn none) +
      ∑ k, monomial_weight p (equiv_option_to_sigma_type n hn (some k)) * a (equiv_option_to_sigma_type n hn (some k)) := by
  rw [weight_function_formula, sum_decompose_via_equiv n hn]
  simp

private theorem restricted_weight_sum_diophantine_approximation_bounds_3 (p n : ℕ) (hn : 1 ≤ n) (a : grid_index_type (const_dep_two n)) :
    field_extension_degree p fin_two_indicator a = ∑ k ∈ low_index_finset n,
      monomial_weight p (equiv_option_to_sigma_type n hn (some k)) * a (equiv_option_to_sigma_type n hn (some k)) := by
  rw [weight_function_formula, sum_decompose_via_equiv n hn, low_index_finset, Finset.sum_filter]
  simp [fin_two_indicator, equiv_option_to_sigma_type]

private theorem geometric_series_bound_diophantine_approximation_bounds_3 (p : ℝ) (hp : 2 ≤ p) (T : Finset ℕ) : ∑ i ∈ T, p⁻¹ ^ i ≤ 2 := by
  have hq : p⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos hp
  calc ∑ i ∈ T, p⁻¹ ^ i ≤ ∑ i ∈ T, (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) hq i
    _ ≤ ∑ i ∈ Finset.range (T.sup id + 1), (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
          (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_geometric_two_le _

private theorem low_index_weight_sum_bound (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ low_index_finset n, monomial_weight p (equiv_option_to_sigma_type n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => weight_as_inverse_power p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - fold_index_below_n n k)]
  · exact geometric_series_bound_diophantine_approximation_bounds_3 _ hp _
  · intro k hk k' hk' h
    simp only [low_index_finset, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hk hk'
    simp only [fold_index_below_n, hk, hk', ite_true] at h
    ext
    omega

private theorem sum_over_complement_weighted_bound (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ (low_index_finset n)ᶜ, monomial_weight p (equiv_option_to_sigma_type n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => weight_as_inverse_power p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - fold_index_below_n n k)]
  · exact geometric_series_bound_diophantine_approximation_bounds_3 _ hp _
  · intro k hk k' hk' h
    simp only [low_index_finset, Finset.coe_compl, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at hk hk'
    have := k.2
    have := k'.2
    simp only [fold_index_below_n, hk, hk', ite_false] at h
    ext
    omega

private theorem full_weighted_sum_bound (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k, monomial_weight p (equiv_option_to_sigma_type n hn (some k)) ≤ 4 := by
  rw [← Finset.sum_add_sum_compl (low_index_finset n)]
  linarith [low_index_weight_sum_bound p n hn hp, sum_over_complement_weighted_bound p n hn hp]

private def equiv_construction (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    grid_index_type (const_dep_two n) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    ((equiv_option_to_sigma_type n hn).symm v).elim (e * p ^ (n - 1) - ∑ k, p ^ fold_index_below_n n k * m k) m

private theorem equiv_some_component (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ)
    (k : Fin (2 * n - 1)) : equiv_construction p n hn e m (equiv_option_to_sigma_type n hn (some k)) = m k := by
  simp [equiv_construction]

private theorem equiv_none_component (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    equiv_construction p n hn e m (equiv_option_to_sigma_type n hn none) =
      e * p ^ (n - 1) - ∑ k, p ^ fold_index_below_n n k * m k := by
  simp [equiv_construction]

private theorem weighted_sum_identity_diophantine_approximation_bounds_3 (p n : ℕ) (hn : 1 ≤ n) (m : Fin (2 * n - 1) → ℕ) :
    ∑ k, monomial_weight p (equiv_option_to_sigma_type n hn (some k)) * (m k : ℝ) =
      monomial_weight p (equiv_option_to_sigma_type n hn none) * ((∑ k, p ^ fold_index_below_n n k * m k : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weight_ratio_formula]
  ring

private theorem cardinality_bounds_diophantine_approximation_bounds_3 (p : ℕ) [Fact p.Prime] (n e ν : ℕ) (hn : 1 ≤ n)
    (hfin : {m : Fin (2 * n - 1) → ℕ |
      ∑ j, monomial_weight p (equiv_option_to_sigma_type n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.Finite) :
    {m : Fin (2 * n - 1) → ℕ |
        ∑ j, monomial_weight p (equiv_option_to_sigma_type n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard ≤
      (valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard ∧
    (valuation_bounded_set_diophantine_approximation_bounds_3 p n e ν).ncard ≤ {m : Fin (2 * n - 1) → ℕ |
        ∑ j, monomial_weight p (equiv_option_to_sigma_type n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
        ∑ j ∈ low_index_finset n, monomial_weight p (equiv_option_to_sigma_type n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw0 : 0 < monomial_weight p (equiv_option_to_sigma_type n hn none) := by
    have := none_weight_times_power p n hn hp
    have : 0 < (p : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hw : ∀ k, 0 ≤ monomial_weight p (equiv_option_to_sigma_type n hn (some k)) := fun k => by
    rw [weight_ratio_formula]
    positivity
  have formally_smooth_3 : ∀ a ∈ valuation_level_set_diophantine_approximation_bounds_3 p n e,
      ∑ j, monomial_weight p (equiv_option_to_sigma_type n hn (some j)) * (a (equiv_option_to_sigma_type n hn (some j)) : ℝ) ≤ (e : ℝ) := by
    intro a ha
    have ha' : field_extension_degree p 1 a = e := ha
    rw [constant_weight_sum_expansion p n hn a] at ha'
    have : 0 ≤ monomial_weight p (equiv_option_to_sigma_type n hn none) * (a (equiv_option_to_sigma_type n hn none) : ℝ) := by positivity
    linarith
  have h_inj_on : Set.InjOn (fun a : grid_index_type (const_dep_two n) => fun k => a (equiv_option_to_sigma_type n hn (some k)))
      (valuation_level_set_diophantine_approximation_bounds_3 p n e) := by
    intro a ha b hb hab
    have hk : ∀ k, a (equiv_option_to_sigma_type n hn (some k)) = b (equiv_option_to_sigma_type n hn (some k)) :=
      fun k => congrFun hab k
    have hsum : ∑ k, monomial_weight p (equiv_option_to_sigma_type n hn (some k)) * (a (equiv_option_to_sigma_type n hn (some k)) : ℝ) =
        ∑ k, monomial_weight p (equiv_option_to_sigma_type n hn (some k)) * (b (equiv_option_to_sigma_type n hn (some k)) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [hk k]
    have ha' : field_extension_degree p 1 a = e := ha
    have hb' : field_extension_degree p 1 b = e := hb
    rw [constant_weight_sum_expansion p n hn] at ha' hb'
    have h0 : (a (equiv_option_to_sigma_type n hn none) : ℝ) = b (equiv_option_to_sigma_type n hn none) := by
      rw [hsum] at ha'
      exact mul_left_cancel₀ hw0.ne' (add_right_cancel (ha'.trans hb'.symm))
    ext v
    obtain ⟨o, rfl⟩ := (equiv_option_to_sigma_type n hn).surjective v
    rcases o with _ | k
    · exact_mod_cast h0
    · exact hk k
  have hG : ∀ m ∈ {m : Fin (2 * n - 1) → ℕ |
      ∑ j, monomial_weight p (equiv_option_to_sigma_type n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)},
      equiv_construction p n hn e m ∈ valuation_level_set_diophantine_approximation_bounds_3 p n e := by
    intro m hm
    have hm' : ∑ j, monomial_weight p (equiv_option_to_sigma_type n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) := hm
    show field_extension_degree p 1 _ = e
    have hT : (e : ℝ) = monomial_weight p (equiv_option_to_sigma_type n hn none) * ((e * p ^ (n - 1) : ℕ) : ℝ) := by
      push_cast
      linear_combination (e : ℝ) * (none_weight_times_power p n hn hp).symm
    rw [weighted_sum_identity_diophantine_approximation_bounds_3] at hm'
    have hle : ∑ k, p ^ fold_index_below_n n k * m k ≤ e * p ^ (n - 1) := by
      rw [hT] at hm'
      exact_mod_cast le_of_mul_le_mul_left hm' hw0
    rw [constant_weight_sum_expansion p n hn, equiv_none_component]
    simp only [equiv_some_component]
    rw [weighted_sum_identity_diophantine_approximation_bounds_3, Nat.cast_sub hle, hT]
    ring
  have hmono : (valuation_level_set_diophantine_approximation_bounds_3 p n e).Finite := by
    refine Set.Finite.of_finite_image (hfin.subset ?_) h_inj_on
    rintro _ ⟨a, ha, rfl⟩
    exact formally_smooth_3 a ha
  refine ⟨Set.ncard_le_ncard_of_injOn (equiv_construction p n hn e) hG ?_ hmono,
    Set.ncard_le_ncard_of_injOn (fun a : grid_index_type (const_dep_two n) => fun k => a (equiv_option_to_sigma_type n hn (some k)))
      ?_ (h_inj_on.mono fun a ha => ha.1) (hfin.subset fun m hm => hm.1)⟩
  · intro m _ m' _ h
    funext k
    have := congrArg (fun a : grid_index_type (const_dep_two n) => a (equiv_option_to_sigma_type n hn (some k))) h
    simpa [equiv_some_component] using this
  · intro a ha
    refine ⟨formally_smooth_3 a ha.1, ?_⟩
    have := ha.2
    rw [restricted_weight_sum_diophantine_approximation_bounds_3 p n hn] at this
    exact this

private theorem density_bound_main (h1 : lattice_point_volume_comparison) (h2 : exact_simplex_volume_formula) (n d e ν : ℕ)
    (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (hn : 1 ≤ n) (hw : ∀ j, 0 < w j)
    (hX : X.card = n) (hsum : ∑ j, w j ≤ 4) (h_sum_mult_eq : ∑ j ∈ X, w j ≤ 2) (he : 0 < e)
    (hν : 2 * (ν + 2) ≤ e + 4)
    (log_bound : (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) *
      binomial_tail_sum_diophantine_approximation_bounds_3 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1) :
    {m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.Finite ∧
    (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) <
      ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
  obtain ⟨hS, hL⟩ := h1 (2 * n - 1) w X e ν hw
  have coroot_commutes_with_other_e : (0 : ℝ) < e := by exact_mod_cast he
  have h_nu_add_le : (ν : ℝ) + 2 ≤ (e : ℝ) + 4 := by
    have : (2 * (ν + 2) : ℝ) ≤ e + 4 := by exact_mod_cast hν
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    linarith
  obtain ⟨hB, hC⟩ := h2 n w X ((e : ℝ) + 4) ((ν : ℝ) + 2) hn hw hX (by positivity)
    (by positivity) h_nu_add_le
  obtain ⟨-, hA⟩ := h2 n w X (e : ℝ) 0 hn hw hX coroot_commutes_with_other_e le_rfl coroot_commutes_with_other_e.le
  have hc : 0 < ((2 * n - 1).factorial : ℝ) * ∏ j, w j := by
    have := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hw j
    positivity
  have hfin : volume {u : Fin (2 * n - 1) → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4} ≠ ⊤ := by
    have : (volume {u : Fin (2 * n - 1) → ℝ |
        (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4}).toReal ≠ 0 := by
      rw [hC]
      positivity
    exact (ENNReal.toReal_ne_zero.mp this).2
  have hmono : (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + ∑ j, w j ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + ∑ j ∈ X, w j}).toReal
      ≤ (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + 4 ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + 2}).toReal := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono fun u hu => ⟨hu.1, hu.2.1⟩))
      (measure_mono fun u hu => ⟨hu.1, ?_, ?_⟩)
    · linarith [hu.2.1]
    · linarith [hu.2.2]
  have hpos : 0 < (e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) := by
    positivity
  have key : ((e : ℝ) + 4) ^ (2 * n - 1) =
      (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * (e : ℝ) ^ (2 * n - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine ⟨Set.finite_of_ncard_pos ?_, ?_⟩
  · have : (0 : ℝ) < ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
      linarith
    exact_mod_cast this
  calc (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ)
      ≤ (d : ℝ) * (((e : ℝ) + 4) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) *
          binomial_tail_sum_diophantine_approximation_bounds_3 n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) :=
        mul_le_mul_of_nonneg_left (hL.trans (hmono.trans hB.le)) (Nat.cast_nonneg d)
    _ = ((d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomial_tail_sum_diophantine_approximation_bounds_3 n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) *
          ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) := by
        rw [key]
        ring
    _ < 1 * ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) :=
        mul_lt_mul_of_pos_right log_bound hpos
    _ ≤ _ := by
        rw [one_mul, ← hA]
        exact hS

theorem main_theorem_diophantine_approximation_bounds_3_3 (h1 : lattice_point_volume_comparison) (h2 : exact_simplex_volume_formula) : cardinality_bound_inequality := by
  intro p _ n d e ν hn he hν log_bound
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h_ne_zero_7 : ∀ k, 0 < monomial_weight p (equiv_option_to_sigma_type n hn (some k)) := fun k => by
    rw [weight_as_inverse_power p n hn (by linarith)]
    have : (0 : ℝ) < p := by linarith
    positivity
  obtain ⟨hfin, hlt⟩ := density_bound_main h1 h2 n d e ν (fun k => monomial_weight p (equiv_option_to_sigma_type n hn (some k)))
    (low_index_finset n) hn h_ne_zero_7 (low_index_finset_card n hn) (full_weighted_sum_bound p n hn hp)
    (low_index_weight_sum_bound p n hn hp) he hν log_bound
  obtain ⟨hA, hB⟩ := cardinality_bounds_diophantine_approximation_bounds_3 p n e ν hn hfin
  have : (d : ℝ) * ((valuation_bounded_set_diophantine_approximation_bounds_3 p n e ν).ncard : ℝ) < ((valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard : ℝ) := by
    calc (d : ℝ) * ((valuation_bounded_set_diophantine_approximation_bounds_3 p n e ν).ncard : ℝ)
        ≤ (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, monomial_weight p (equiv_option_to_sigma_type n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
            ∑ j ∈ low_index_finset n, monomial_weight p (equiv_option_to_sigma_type n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg d)
      _ < ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, monomial_weight p (equiv_option_to_sigma_type n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := hlt
      _ ≤ ((valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard : ℝ) := by exact_mod_cast hA
  exact_mod_cast this

end bounded_height_framework.diophantine_approximation_bounds_2
