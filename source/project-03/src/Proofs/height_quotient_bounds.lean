module
public import Proofs.height_bound_inequalities
public import Proofs.height_basic_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem height_of_unity_vector_is_zero (hH : height_function_properties_height_and_lattice_definitions) : height_with_unity_prepended ![(1 : K)] = 0 := by
  have h := (hH K).2.1 (1 : K) 2 one_ne_zero
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [one_zpow, h2] at h
  linarith

private theorem height_of_neg_unity_vector_is_zero (hH : height_function_properties_height_and_lattice_definitions) : height_with_unity_prepended ![(-1 : K)] = 0 := by
  have h := (hH K).2.1 (-1 : K) 2 (neg_ne_zero.mpr one_ne_zero)
  have e : (-1 : K) ^ (2 : ℤ) = 1 := by norm_num
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [e, h2, height_of_unity_vector_is_zero hH] at h
  linarith

private theorem height_inverse_eq_height (hH : height_function_properties_height_and_lattice_definitions) {a : K} (ha : a ≠ 0) : height_with_unity_prepended ![a⁻¹] = height_with_unity_prepended ![a] := by
  have h := (hH K).2.1 a (-1) ha
  have h1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
  rw [zpow_neg_one, h1, one_mul] at h
  exact h

private theorem height_quotient_subadditive_height_and_lattice_definitions (hH : height_function_properties_height_and_lattice_definitions) (a : K) {b : K} (hb : b ≠ 0) :
    height_with_unity_prepended ![a / b] ≤ height_with_unity_prepended ![a] + height_with_unity_prepended ![b] := by
  rw [div_eq_mul_inv, ← height_inverse_eq_height hH hb]
  exact (hH K).1 a b⁻¹

private theorem height_power_ratio_bound (hH : height_function_properties_height_and_lattice_definitions) {ci tau_power_action bi commutator_maps_B_to_L : K} (k : ℤ) (hci : ci ≠ 0)
    (hcj : tau_power_action ≠ 0) (main_hypothesis_chain_two_unconditional : bi ≠ 0) (hbj : commutator_maps_B_to_L ≠ 0) :
    |(k : ℝ)| * height_with_unity_prepended ![bi / commutator_maps_B_to_L] ≤ height_with_unity_prepended ![ci * bi ^ k / (tau_power_action * commutator_maps_B_to_L ^ k)] + height_with_unity_prepended ![ci] + height_with_unity_prepended ![tau_power_action] := by
  have h1 : commutator_maps_B_to_L ^ k ≠ 0 := zpow_ne_zero k hbj
  have h2 : tau_power_action * commutator_maps_B_to_L ^ k * ci ≠ 0 := mul_ne_zero (mul_ne_zero hcj h1) hci
  have hq : (bi / commutator_maps_B_to_L) ^ k = ci * bi ^ k / (tau_power_action * commutator_maps_B_to_L ^ k) * (tau_power_action / ci) := by
    rw [div_zpow, div_mul_div_comm, div_eq_div_iff h1 h2]
    ring
  rw [← (hH K).2.1 (bi / commutator_maps_B_to_L) k (div_ne_zero main_hypothesis_chain_two_unconditional hbj), hq]
  have h3 := (hH K).1 (ci * bi ^ k / (tau_power_action * commutator_maps_B_to_L ^ k)) (tau_power_action / ci)
  have h4 := height_quotient_subadditive_height_and_lattice_definitions hH tau_power_action hci
  linarith

private theorem fubini_finite_support_sum {α ι : Type} [Fintype ι] (U : α → ℝ) (f : ι → α → ℝ)
    (hf : ∀ q, (Function.support (f q)).Finite)
    (hU : Function.support U ⊆ ⋃ q, Function.support (f q))
    (existence_special_eigenvector : ∀ v, U v ≤ ∑ q, f q v) : ∑ᶠ v, U v ≤ ∑ q, ∑ᶠ v, f q v := by
  classical
  let S : Finset α := Finset.univ.biUnion fun q => (hf q).toFinset
  have bilinear_form_action_on_f_i : ∀ q, Function.support (f q) ⊆ (S : Set α) := fun q v boolean_component_weight =>
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, (hf q).mem_toFinset.mpr boolean_component_weight⟩)
  have hUS : Function.support U ⊆ (S : Set α) := by
    intro v boolean_component_weight
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hU boolean_component_weight)
    exact bilinear_form_action_on_f_i q hq
  rw [finsum_eq_sum_of_support_subset U hUS]
  calc ∑ v ∈ S, U v ≤ ∑ v ∈ S, ∑ q, f q v := Finset.sum_le_sum fun v _ => existence_special_eigenvector v
    _ = ∑ q, ∑ v ∈ S, f q v := Finset.sum_comm
    _ = ∑ q, ∑ᶠ v, f q v :=
        Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (bilinear_form_action_on_f_i q)).symm

private theorem discriminant_bound_via_covering_elements (hH : height_function_properties_height_and_lattice_definitions) {n : ℕ} (x : Fin (n + 1) → K) {ι : Type} [Fintype ι]
    (g : ι → K) (hg : ∀ q, g q ≠ 0)
    (hcov : ∀ v : FinitePlace K, (∃ i j, v (x i) ≠ v (x j)) → ∃ q, v (g q) ≠ 1) :
    normalized_place_height x ≤ ∑ q, 2 * height_with_unity_prepended ![g q] := by
  have l_pos : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hq : ∀ q, (∑ᶠ v : FinitePlace K, if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * height_with_unity_prepended ![g q] := fun q => (hH K).2.2.2.2 (g q) (hg q)
  have hP0 : ∀ (q : ι) (v : FinitePlace K), 0 ≤ (if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) := by
    intro q v
    by_cases h : v (g q) ≠ 1
    · rw [ite_eq_left h]; exact l_pos v
    · rw [ite_eq_right h]
  unfold normalized_place_height
  refine le_trans (div_le_div_of_nonneg_right (fubini_finite_support_sum _
    (fun q (v : FinitePlace K) => if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ?_ ?_ ?_) moller_character_formula) ?_
  · intro q
    have hfin : (Function.mulSupport fun v : FinitePlace K => v (g q)).Finite :=
      FinitePlace.hasFiniteMulSupport (hg q)
    refine hfin.subset ?_
    intro v boolean_component_weight
    rw [Function.mem_support] at boolean_component_weight
    rw [Function.mem_mulSupport]
    intro h1
    exact boolean_component_weight (by simp [h1])
  · intro v boolean_component_weight
    rw [Function.mem_support] at boolean_component_weight
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex] at boolean_component_weight
      obtain ⟨q, integral_valued_implies_bounded_denominator⟩ := hcov v hex
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      rw [Function.mem_support]
      rw [ite_eq_left integral_valued_implies_bounded_denominator]
      exact boolean_component_weight
    · rw [ite_eq_right hex] at boolean_component_weight
      exact absurd rfl boolean_component_weight
  · intro v
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex]
      obtain ⟨q, integral_valued_implies_bounded_denominator⟩ := hcov v hex
      calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
          = (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            (ite_eq_left integral_valued_implies_bounded_denominator).symm
        _ ≤ ∑ q, (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q => if v (g q) ≠ 1 then
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0)
              (fun q _ => hP0 q v) (Finset.mem_univ q)
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun q _ => hP0 q v
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun q _ => hq q

theorem triple_array_linear_forms_log_bound {A : ℕ → ℕ → ℕ → ℕ} (hN : computable_bound_family A) (hM : minimal_zero_sum_subset)
    (hH : height_function_properties_height_and_lattice_definitions) : linear_forms_log_bound A := by
  intro K _ _ d hd m c β k hβ hc hsum
  set y : Fin m → K := fun l => c l * β l ^ k with hy
  have hy0 : y ≠ 0 := by
    intro h
    apply hc
    funext l
    have h1 : c l * β l ^ k = 0 := congrFun h l
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (zpow_ne_zero k (hβ l))
  obtain ⟨I, hI2, h_card_bound_12, h_sum_degree_bound, h_min_image⟩ := hM K m y hsum hy0
  have h_is_integral_27 : ∀ l ∈ I, c l ≠ 0 := fun l hl h0 =>
    h_card_bound_12 l hl (show c l * β l ^ k = 0 by rw [h0, zero_mul])
  have hF0 : ∀ a : K, 0 ≤ height_with_unity_prepended ![a] := fun a => nonneg_quantity _
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := log_discriminant_nonneg_height_bound_system
  have valuation_subring_integral_2 : 0 ≤ ∑ l, (height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l]) :=
    Finset.sum_nonneg fun l _ => add_nonneg (hF0 _) (hF0 _)
  have h_sup_nonneg : 0 ≤ (sup_A_k_d A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hm1 : (1 : ℝ) ≤ 2 * ((m : ℝ) ^ 2 + 2) := by nlinarith [sq_nonneg (m : ℝ)]
  have h_lift_preserves_pair : ∀ i j, i ≠ j → height_with_unity_prepended ![c i] + height_with_unity_prepended ![c j] ≤ ∑ l, (height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l]) := by
    intro i j hij
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l])
      (Finset.subset_univ {i, j}) (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    rw [Finset.sum_pair hij] at h
    have := hF0 (β i)
    have := hF0 (β j)
    linarith
  rcases Nat.lt_or_ge I.card 3 with h3 | h3
  ·
    obtain ⟨i, j, hij, eq_maximal_ideal⟩ := Finset.card_eq_two.mp (by omega : I.card = 2)
    have hi : i ∈ I := by rw [eq_maximal_ideal]; exact Finset.mem_insert_self i {j}
    have hj : j ∈ I := by rw [eq_maximal_ideal]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    refine ⟨i, j, hij, h_is_integral_27 i hi, h_is_integral_27 j hj, ?_⟩
    have hk : |(k : ℝ)| * height_with_unity_prepended ![β i / β j] ≤ height_with_unity_prepended ![y i / y j] + height_with_unity_prepended ![c i] + height_with_unity_prepended ![c j] :=
      height_power_ratio_bound hH k (h_is_integral_27 i hi) (h_is_integral_27 j hj) (hβ i) (hβ j)
    have hs : y i + y j = 0 := by
      have h := h_sum_degree_bound
      rw [eq_maximal_ideal, Finset.sum_pair hij] at h
      exact h
    have fr_implies_property : y i / y j = -1 := by
      rw [eq_neg_of_add_eq_zero_left hs, neg_div, div_self (h_card_bound_12 j hj)]
    rw [fr_implies_property, height_of_neg_unity_vector_is_zero hH] at hk
    have hT : ∑ l, (height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l]) ≤
        2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l]) :=
      le_mul_of_one_le_left valuation_subring_integral_2 hm1
    have := h_lift_preserves_pair i j hij
    linarith
  ·
    obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 := ⟨I.card - 1, by omega⟩
    have hn2 : 2 ≤ n := by omega
    have hIm : I.card ≤ m := by
      have h := Finset.card_le_univ I
      rwa [Fintype.card_fin] at h
    have hnm : n < m := by omega
    let e : Fin (n + 1) ≃ I := (I.equivFinOfCardEq hn).symm
    let ι : Fin (n + 1) → Fin m := fun a => (e a : Fin m)
    have h_injective_8 : Function.Injective ι := fun a b h => e.injective (Subtype.ext h)
    have all_in_i : ∀ a, ι a ∈ I := fun a => (e a).2
    have h_vanishing_implies : ∀ f : Fin m → K, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    have h_sum_eq_10 : ∀ f : Fin m → ℝ, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    let x : Fin (n + 1) → K := fun a => y (ι a)
    have h_scaled_card_sum : ∑ a, x a = 0 := (h_vanishing_implies y).trans h_sum_degree_bound
    have partial_sum_ne_zero : no_proper_subsum_zero x := by
      intro J left_kernel_of_one_minus_eps h_support_ne_univ
      have witness_not_subset : ∑ a ∈ J, x a = ∑ l ∈ J.image ι, y l :=
        (Finset.sum_image (f := y) (s := J) (g := ι) h_injective_8.injOn).symm
      rw [witness_not_subset]
      apply h_min_image
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro l hl
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
          exact all_in_i a
        · intro q_exists
          apply h_support_ne_univ
          ext a
          simp only [Finset.mem_univ, iff_true]
          have ha : ι a ∈ J.image ι := by rw [q_exists]; exact all_in_i a
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
          exact h_injective_8 hba ▸ hb
      · exact left_kernel_of_one_minus_eps.image ι
    have hBN := hN n d 0 hn2 K hd x h_scaled_card_sum partial_sum_ne_zero
    have height_zero_one_bound : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [height_zero_one_bound] at hBN
    have hg : ∀ q, (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q : K) ≠ 0 := by
      rintro (a | a)
      · exact h_is_integral_27 _ (all_in_i a)
      · exact hβ _
    have hcov : ∀ v : FinitePlace K, (∃ a b, v (x a) ≠ v (x b)) →
        ∃ q, v (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q) ≠ 1 := by
      rintro v ⟨a, b, hab⟩
      by_contra hno
      push Not at hno
      have h1 : ∀ a, v (x a) = 1 := by
        intro a
        have hc1 : v (c (ι a)) = 1 := hno (Sum.inl a)
        have hb1 : v (β (ι a)) = 1 := hno (Sum.inr a)
        show v (c (ι a) * β (ι a) ^ k) = 1
        rw [map_mul, map_zpow₀, hc1, hb1, one_zpow, one_mul]
      exact hab (by rw [h1 a, h1 b])
    have hN1 : normalized_place_height x ≤ 2 * ∑ l ∈ I, (height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l]) := by
      refine (discriminant_bound_via_covering_elements hH x _ hg hcov).trans (le_of_eq ?_)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg (2 * ·) (h_sum_eq_10 fun l => height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l])
    have h_mem_t_4 : ∑ l ∈ I, (height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l]) ≤ ∑ l, (height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l]) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let a1 : Fin (n + 1) := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := fun h => absurd (congrArg Fin.val h) (by simp [a0, a1])
    have hij : ι a0 ≠ ι a1 := fun h => ha01 (h_injective_8 h)
    refine ⟨ι a0, ι a1, hij, h_is_integral_27 _ (all_in_i a0), h_is_integral_27 _ (all_in_i a1), ?_⟩
    have hk : |(k : ℝ)| * height_with_unity_prepended ![β (ι a0) / β (ι a1)] ≤
        height_with_unity_prepended ![x a0 / x a1] + height_with_unity_prepended ![c (ι a0)] + height_with_unity_prepended ![c (ι a1)] :=
      height_power_ratio_bound hH k (h_is_integral_27 _ (all_in_i a0)) (h_is_integral_27 _ (all_in_i a1)) (hβ _) (hβ _)
    have hyx : height_with_unity_prepended ![x a0 / x a1] ≤ degree_weight_finsupp x := (hH K).2.2.2.1 (n + 1) x a0 a1 (h_card_bound_12 _ (all_in_i a1))
    have hA : (A n d 0 : ℝ) ≤ sup_A_k_d A m d := by
      have h : A n d 0 ≤ sup_A_k_d A m d :=
        Finset.le_sup (f := fun n => A n d 0) (Finset.mem_range.mpr hnm)
      exact_mod_cast h
    have hC : (n.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h : n.choose 2 ≤ m ^ 2 := by
        rw [Nat.choose_two_right, sq]
        calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
          _ ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast h
    have hD1 : 0 ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
    have reduction_coordinate_height_dichotomy : (A n d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (sup_A_k_d A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := mul_le_mul_of_nonneg_right hA hD1
    have spectrum_map_comp : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 := by positivity
    have h7 : ((n.choose 2 : ℝ) + 1) * normalized_place_height x ≤
        ((n.choose 2 : ℝ) + 1) * (2 * ∑ l, (height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l])) :=
      mul_le_mul_of_nonneg_left (hN1.trans (by linarith)) spectrum_map_comp
    have z_sub_x_ne_zero : 0 ≤ (2 * ((m : ℝ) ^ 2 + 2) - 2 * ((n.choose 2 : ℝ) + 1) - 1) *
        ∑ l, (height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l]) := mul_nonneg (by linarith) valuation_subring_integral_2
    have := h_lift_preserves_pair _ _ hij
    nlinarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
