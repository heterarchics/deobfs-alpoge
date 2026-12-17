import Proofs.witt_vector_log_bounds
import Proofs.finite_place_discriminant
import Proofs.poslog_height_finite_places

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module _root_.diophantine_approximation_height_bounds Height

theorem height_inverse_log_bound (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := multivariate_polynomial_homogeneous.valuation_transfer_main.logHeight_rational_bound_finite_place_characteristic F m hm
  refine ⟨?_, ?_⟩ <;> simp only [diophantine_approximation_height_bounds.ht, Height.logHeight₁_inv] <;>
    rw [div_le_iff₀ hd] <;> linarith

variable {Φ F : Type} [Field F]

private theorem unit_absolute_value_lower_bound (w : AbsoluteValue F ℝ) (inv : Φ → Φ) (v : Φ → F)
    (boolean_component_weight : ∀ g, v g * v (inv g) = 1) {f : Φ} (hf : ∀ g, w (v g) ≤ w (v f)) : 1 ≤ w (v f) := by
  have h1 : w (v f) * w (v (inv f)) = 1 := by rw [← map_mul, boolean_component_weight, map_one]
  have h2 := hf (inv f)
  by_contra h
  push Not at h
  nlinarith [w.nonneg (v f), w.nonneg (v (inv f))]

private theorem unit_absolute_value_equals_one (w : AbsoluteValue F ℝ) (inv : Φ → Φ) (v : Φ → F)
    (boolean_component_weight : ∀ g, v g * v (inv g) = 1) {f : Φ} (hf : ∀ g, w (v g) ≤ w (v f)) (h1 : w (v f) ≤ 1)
    (g : Φ) : w (v g) = 1 := by
  have h2 : w (v g) * w (v (inv g)) = 1 := by rw [← map_mul, boolean_component_weight, map_one]
  have h3 := (hf (inv g)).trans h1
  apply le_antisymm ((hf g).trans h1)
  nlinarith [mul_le_mul_of_nonneg_left h3 (w.nonneg (v g))]

private theorem finite_place_nat_le_one_height_bound_existence [NumberField F] (w : FinitePlace F) (m : ℕ) :
    w (m : F) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w) fun x y => w.add_le x y

private theorem finite_place_log_dichotomy [NumberField F] (w : FinitePlace F) {x : F}
    (hx : x ≠ 0) :
    Real.posLog (w x) = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.posLog (w x) := by
  obtain ⟨h2, complex_sign_to_zmod2⟩ := multivariate_polynomial_homogeneous.valuation_transfer_main.place_value_power_formula F w
  obtain ⟨e, he⟩ := complex_sign_to_zmod2 x hx
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by exact_mod_cast h2
  have log_bound_2 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Real.log_nonneg (by linarith)
  rcases le_or_gt (-e) 0 with h | h
  · left
    have hle : w x ≤ 1 := by rw [he]; exact zpow_le_one_of_nonpos₀ (by linarith) h
    exact max_eq_left (Real.log_nonpos (apply_nonneg w x) hle)
  · right
    have h_coeff_eq_3 : (1 : ℝ) ≤ ((-e : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -e)
    have nonvanishing_log_representation : Real.log (w x) =
        ((-e : ℤ) : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      rw [he, Real.log_zpow]
    have hnn : 0 ≤ Real.log (w x) := by rw [nonvanishing_log_representation]; exact mul_nonneg (by linarith) log_bound_2
    rw [show Real.posLog (w x) = Real.log (w x) from max_eq_right hnn, nonvanishing_log_representation]
    nlinarith

theorem height_bound_existence_result : height_bound_existence := by
  intro γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b boolean_component_weight
  classical
  have : Nonempty Φ := ⟨𝓜.lattice_elem_from_scalars 𝓜.root⟩
  have cons_le_sum_pairs : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using boolean_component_weight g
  choose fa bilinear_form_add_left_pointwise_product_bilinear_shift using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have one_le_valuation : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    unit_absolute_value_lower_bound w.1 𝓜.inv v boolean_component_weight (bilinear_form_add_left_pointwise_product_bilinear_shift w)
  have witt_coeff_cond : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    unit_absolute_value_lower_bound w.1 𝓜.inv v boolean_component_weight (hfb w)
  obtain ⟨hsupp, hsum⟩ := multivariate_polynomial_homogeneous.valuation_transfer_main.product_formula_height_bound F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have support_subset_insert : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have log_height_bound_6 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact Real.posLog_eq_log ((witt_coeff_cond w).trans (le_abs_self _))
  have quadratic_form_real_part_nonnegativity : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  have h_sup_nonneg : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h_span_finite : 0 ≤ ∑ᶠ w, n w := finsum_nonneg quadratic_form_real_part_nonnegativity
  set H := ∑ f, logHeight₁ (v f) with hH
  have nat_le_mul_height_2 : ∑ᶠ w, n w ≤ H := by linarith
  have h_alg_indep_apply : 0 ≤ H := by linarith
  have val_zero_implies_unit : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← log_height_bound_6 w, h0] at this
      exact lt_irrefl _ this
    exact unit_absolute_value_equals_one w.1 𝓜.inv v boolean_component_weight (hfb w) h1 g
  have h_norm_bound_13 : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact finite_place_log_dichotomy w (cons_le_sum_pairs _)
  obtain ⟨m, S, hm0, h_log_decomposition, hS, hnS, h_finite_support⟩ := multivariate_polynomial_homogeneous.valuation_transfer_main.auxiliary_element_construction_finite_place_characteristic F n A hA support_subset_insert h_norm_bound_13
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA1 : (1 : ℝ) ≤ A := Nat.one_le_cast.mpr hA
  have h_poly_coeff_nonneg : (0 : ℝ) < A := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊H / (A * Real.log 2)⌋₊ + 1 := ⟨_, rfl⟩
  have transition_matrix_existence : k ≠ 0 := by rw [hk]; exact Nat.succ_ne_zero _
  have orthogonality_condition : (k : ℝ) = (⌊H / (A * Real.log 2)⌋₊ : ℝ) + 1 := by rw [hk]; push_cast; ring
  have hkle : k * Real.log 2 ≤ H / A + 1 := by
    have h1 := Nat.floor_le (div_nonneg h_alg_indep_apply (by positivity : (0 : ℝ) ≤ A * Real.log 2))
    have h3 : H / (A * Real.log 2) * Real.log 2 = H / A := by field_simp
    have log_two_le_one : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
    have h4 := mul_le_mul_of_nonneg_right
      (show (k : ℝ) ≤ H / (A * Real.log 2) + 1 by linarith) h_log_two_nonneg.le
    linarith
  have h_q_ne_zero_2 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  let u : Bool → Fˣ := fun j =>
    cond j ((Units.mk0 (2 : F) two_ne_zero)⁻¹ ^ k) (Units.mk0 (m : F) h_q_ne_zero_2)
  have hu_basis : ((u true : Fˣ) : F) = ((2 ^ k : ℕ) : F)⁻¹ := by simp [u]
  have h_approx_bound_7 : ∀ j, ht (u j : F) ≤ 2 * H + 1 := by
    intro j
    cases j
    · have := (height_inverse_log_bound F m hm0).1
      change ht (m : F) ≤ 2 * H + 1
      linarith
    · rw [hu_basis]
      have h1 := (height_inverse_log_bound F (2 ^ k) (pow_ne_zero _ two_ne_zero)).2
      have h2 : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
        push_cast; exact Real.log_pow 2 k
      have h3 : H / A ≤ H := div_le_self h_alg_indep_apply hA1
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : frame_data_structure_height_bound_existence Φ B s, κ.valid_params_structure l c W A ∧
      (∀ i, w (κ.sub_fin_succ 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.power_param 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.lattice_elem_from_scalars (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (k * Real.log 2) := by
    intro w
    have hw : w ((u true : Fˣ) : F) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [hu_basis, map_inv₀, w.map_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have two_pow_k_bound : (1 : ℝ) < 2 ^ k := one_lt_pow₀ one_lt_two transition_matrix_existence
    have hlt : w ((u true : Fˣ) : F) < 1 := by rw [hw]; exact inv_lt_one_of_one_lt₀ two_pow_k_bound
    have log_u_bound_2 : -Real.log (w ((u true : Fˣ) : F)) = k * Real.log 2 := by
      rw [hw, Real.log_inv, neg_neg, Real.log_pow]
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) :=
      Real.posLog_eq_log ((one_le_valuation w).trans (le_abs_self _))
    have hle : Real.posLog (w (v (fa w))) ≤ H := by
      have h1 : (w.mult : ℝ) * Real.posLog (w (v (fa w))) ≤
          ∑ w' : InfinitePlace F, (w'.mult : ℝ) * Real.posLog (w' (v (fa w'))) :=
        Finset.single_le_sum
          (f := fun w' : InfinitePlace F => (w'.mult : ℝ) * Real.posLog (w' (v (fa w'))))
          (fun w' _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
      have h2 : Real.posLog (w (v (fa w))) ≤ (w.mult : ℝ) * Real.posLog (w (v (fa w))) :=
        le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
      linarith
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w ((u true : Fˣ) : F))
      rw [log_u_bound_2, ← hp]
      have scaled_k_pow8_eq : H < A * (k * Real.log 2) := by
        have h1 := Nat.lt_floor_add_one (H / (A * Real.log 2))
        rw [← orthogonality_condition, div_lt_iff₀ (by positivity)] at h1
        linarith
      linarith
    obtain ⟨κ, hadm, h_fiber_product, hg⟩ := (frame_data_structure_height_bound_existence.main_witt_vector_existence γ Φ B s 𝓜 l D c W A F w.1
      v u (a w) (fa w) true boolean_component_weight (bilinear_form_add_left_pointwise_product_bilinear_shift w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, h_fiber_product, ?_⟩
    have hg' : Real.log (w (κ.power_param 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.lattice_elem_from_scalars (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w ((u true : Fˣ) : F)) := hg
    rw [log_u_bound_2, ← hp] at hg'
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    linarith
  obtain ⟨tsum_power_series, htS⟩ : ∃ tsum_power_series : FinitePlace F → ℝ,
      ∀ w, tsum_power_series w = if w ∈ S then -Real.log (w (m : F)) else 0 := ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : frame_data_structure_height_bound_existence Φ B s, κ.valid_params_structure l c W A ∧
      (∀ i, w (κ.sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.lattice_elem_from_scalars (b w)))⁻¹)) - r) - (D + c + s) * n w - W * tsum_power_series w ≤
          -Real.log (w (κ.power_param 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.power_param 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, complex_sign_to_zmod2⟩ := multivariate_polynomial_homogeneous.valuation_transfer_main.place_value_power_formula F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := finite_place_nat_le_one_height_bound_existence w m
    have h_log_inv_eq_neg_log : Real.log (w ((v (𝓜.lattice_elem_from_scalars (b w)))⁻¹)) = -Real.log (w (v (𝓜.lattice_elem_from_scalars (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (quadratic_form_real_part_nonnegativity w)
    have hloc := frame_data_structure_height_bound_existence.main_witt_vector_existence γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w)
      false boolean_component_weight (hfb w) hm1
    by_cases w_in_s : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w w_in_s
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← log_height_bound_6 w]; exact hnA
      obtain ⟨κ, hadm, h_fiber_product, hg⟩ := hloc.1 hlt hA'
      refine ⟨κ, hadm, h_fiber_product, fun r hr0 _ => ?_, fun h _ => absurd w_in_s h⟩
      have hg' : Real.log (w (κ.power_param 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.lattice_elem_from_scalars (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← log_height_bound_6 w] at hg'
      rw [htS w, ite_eq_left w_in_s, h_log_inv_eq_neg_log]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, h_fiber_product, hg⟩ := hloc.2.1 hunit
        have hg' : Real.log (w (κ.power_param 𝓜 l D v u)) = l * Real.log (w (v (𝓜.lattice_elem_from_scalars (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, h_fiber_product, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← log_height_bound_6 w] at hg'
          rw [htS w, ite_eq_right w_in_s, h_log_inv_eq_neg_log]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := val_zero_implies_unit w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (val_zero_implies_unit w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w w_in_s).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have log_u_bound_2 : -Real.log (w (m : F)) =
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← log_height_bound_6 w, log_u_bound_2]; exact hnA
        have house_pow_le_pow_house : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e :=
          fun i => by
            obtain ⟨e, he⟩ := complex_sign_to_zmod2 _ (cons_le_sum_pairs (𝓜.fr (b w) i))
            exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, h_fiber_product, hg⟩ := hloc.2.2 hlt hA' house_pow_le_pow_house
        refine ⟨κ, hadm, h_fiber_product, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.power_param 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.lattice_elem_from_scalars (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← log_height_bound_6 w, log_u_bound_2] at hg'
        rw [htS w, ite_eq_right w_in_s, h_log_inv_eq_neg_log, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', h_approx_bound_7, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = support_subset_insert.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or,
      not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold bounded_height_framework.V.weighted_log_height logarithmic_height_sum_multivariate_polynomial_homogeneous
  beta_reduce
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; first
    | exact (hb' w).2.2.2 h1 h0
    | have hu := val_zero_implies_unit w h0
      rw [ite_eq_right (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one,
        sub_zero])
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hI : ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).power_param 𝓜 l D v u)) ≤
      -(l * ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((v (𝓜.lattice_elem_from_scalars (a x)))⁻¹))) +
        (D + c + s) * ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.posLog (x (v (fa x))) +
        W * (finrank ℚ F * (k * Real.log 2)) := by
    rw [hd, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv]
    linarith
  have hF : ∑ w ∈ T, Real.log (w ((b' w).power_param 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.lattice_elem_from_scalars (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, tsum_power_series w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => ite_eq_left h
    linarith
  have norm_eq_self : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, tsum_power_series w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, ite_eq_right hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, ite_eq_left hw]
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_w_nonneg : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have sum_nonneg_2 : (0 : ℝ) ≤ D + c + s := by positivity
  have h2n : 2 * (∑ᶠ w, n w) / A ≤ 2 * H / A := div_le_div_of_nonneg_right (by linarith) h_poly_coeff_nonneg.le
  have h_indep_family : ∑ w ∈ T, tsum_power_series w ≤ finrank ℚ F * (2 * H / A + Real.log |(discr F : ℝ)|) := by
    rw [htT]
    exact h_finite_support.trans (mul_le_mul_of_nonneg_left (by linarith) moller_character_formula)
  have implies_sum_bounds := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkle moller_character_formula) h_w_nonneg
  have inv_decomp_hypotheses := mul_le_mul_of_nonneg_left h_indep_family h_w_nonneg
  have h_divisor : (D + c + s) * (∑ x : InfinitePlace F, (x.mult : ℝ) * Real.posLog (x (v (fa x))) +
      ∑ w ∈ T, n w) ≤ (D + c + s) * H := mul_le_mul_of_nonneg_left (by linarith) sum_nonneg_2
  have eval_rename_sum_inr_eq_aeval_map : 3 * H / A = H / A + 2 * H / A := by ring
  rw [eval_rename_sum_inr_eq_aeval_map]
  linarith

end multivariate_polynomial_homogeneous.approximation_teichmuller

end
