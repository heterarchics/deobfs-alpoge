module
public import Proofs.diophantine_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open NumberField Height Real Module MvPolynomial IsDedekindDomain bounded_height_framework.height_bound_conjectures bounded_height_framework.height_valuation_decomposition bounded_height_framework.V.algebraic_independence_bounding
  valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.elliptic_curve_height_bounds

namespace cell_counting_bound

abbrev variable_index_type_variable_indexing_and_evaluation (k n : ℕ) : Type := (Fin (k + 2) × Fin (k + 2)) ⊕ Fin (k + 2) ⊕ Fin n

def tensor_balance_indicator_extended (k n : ℕ) (a : Fin (k + 2)) : MvPolynomial (variable_index_type_variable_indexing_and_evaluation k n ⊕ Unit ⊕ Fin (k + 2)) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) - X (.inl (.inr (.inl a)))

variable {L : Type} [Field L] {k n : ℕ}

def evaluation_map_main (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ : L) : variable_index_type_variable_indexing_and_evaluation k n → L :=
  Sum.elim (fun p => cons_zero_extend ρ p.1 - cons_zero_extend ρ p.2) (Sum.elim (fun a => x₀ - cons_zero_extend ρ a) z)

def lift_to_away_den (ρ : Fin (k + 1) → L) (x₀ x : L) : Unit ⊕ Fin (k + 2) → L :=
  Sum.elim (fun _ => x - x₀) (fun a => x - cons_zero_extend ρ a)

def constant_one_map (L : Type) [Field L] (k : ℕ) : Unit → Unit ⊕ Fin (k + 2) → L := fun _ _ => 1

theorem product_inverse_simplication (y : Unit ⊕ Fin (k + 2) → L) (I : Unit → Unit ⊕ Fin (k + 2)) :
    cauchy_determinant y (constant_one_map L k) I = (y (I ()))⁻¹ := by
  rw [cauchy_determinant, Matrix.det_unique]
  simp [constant_one_map]

theorem poly_degree_bound_variable_indexing_and_evaluation {g : ℕ} (hg : 4 ≤ g) (a : Fin (k + 2)) : main_estimates_and_descent g (tensor_balance_indicator_extended k n a) := by
  constructor
  · have h1 := totalDegree_sub (X (.inr (.inr a)) - X (.inr (.inl ())) : MvPolynomial (variable_index_type_variable_indexing_and_evaluation k n ⊕ Unit ⊕ Fin (k + 2)) ℤ)
      (X (.inl (.inr (.inl a))))
    have h2 := totalDegree_sub (X (.inr (.inr a)) : MvPolynomial (variable_index_type_variable_indexing_and_evaluation k n ⊕ Unit ⊕ Fin (k + 2)) ℤ) (X (.inr (.inl ())))
    simp only [totalDegree_X] at h1 h2
    unfold tensor_balance_indicator_extended
    omega
  · have hs : (tensor_balance_indicator_extended k n a).support ⊆ {Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
        Finsupp.single (.inl (.inr (.inl a))) 1} := by
      intro m hm
      have h := support_sub _ _ _ hm
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp (support_sub _ _ _ h) with h | h <;> simp_all [support_X]
      · simp_all [support_X]
    have hc : ∀ m, ((tensor_balance_indicator_extended k n a).coeff m).natAbs ≤ 3 := by
      intro m
      simp only [tensor_balance_indicator_extended, coeff_sub, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (tensor_balance_indicator_extended k n a).support, ((tensor_balance_indicator_extended k n a).coeff m).natAbs
        ≤ ∑ m ∈ ({Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
          Finsupp.single (.inl (.inr (.inl a))) 1} : Finset _), ((tensor_balance_indicator_extended k n a).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ ≤ 3 * 3 := by
          refine (Finset.sum_le_card_nsmul _ _ 3 fun m _ => hc m).trans ?_
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right 3 Finset.card_le_three
      _ ≤ 2 ^ g := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hg)

theorem main_property_holds_variable_indexing_and_evaluation (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ x : L) :
    implicit_point_condition (tensor_balance_indicator_extended k n) (evaluation_map_main ρ z x₀) (lift_to_away_den ρ x₀ x) (constant_one_map L k) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · simp [tensor_balance_indicator_extended, evaluation_map_main, lift_to_away_den]
  · have : (Matrix.of fun i j => aeval (Sum.elim (evaluation_map_main ρ z x₀) (lift_to_away_den ρ x₀ x))
        (pderiv (.inr (.inr j)) (tensor_balance_indicator_extended k n i))) = 1 := by
      ext i j
      simp [tensor_balance_indicator_extended, pderiv_X, Pi.single_apply, Matrix.one_apply]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · simp [constant_one_map]
  · simp [constant_one_map, tensor_balance_indicator_extended, pderiv_X, Pi.single_apply]


theorem univariate_degree_bound_variable_indexing_and_evaluation (H : MvPolynomial Unit L) : (uniqueAlgEquiv L Unit H).natDegree ≤ H.totalDegree := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [uniqueAlgEquiv_monomial]
  exact (Polynomial.natDegree_monomial_le _).trans
    ((monomial_le_degreeOf () hd).trans (degreeOf_le_totalDegree H ()))

theorem distinct_pairs_property (ρ : Fin (k + 1) → L) (x₀ : L) (X : Finset L) (N : ℕ) (hN : N < X.card) :
    hom_dense_approximation N ((fun x => (lift_to_away_den ρ x₀ x, constant_one_map L k)) '' (X : Set L)) := by
  classical
  intro H hH total_coeff_degree
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  set P := uniqueAlgEquiv L Unit H with h_p_def_2
  have hP : P ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv L Unit).injective).mpr hH
  have bounded_integral_power_and_root : ∀ x ∈ X, P.IsRoot (x - x₀) := by
    intro x hx
    have h0 := cubic_diophantine_bound_for_helper_fn _ ⟨x, hx, rfl⟩
    have e := eval₂_const_uniqueAlgEquiv (f := H) (φ := RingHom.id L) (a := x - x₀)
    simp only [Polynomial.IsRoot, Polynomial.eval]
    rw [e]
    simpa [lift_to_away_den] using h0
  have hsub : X.image (· - x₀) ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (bounded_integral_power_and_root x hx))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (sub_left_injective)] at h1
  have h2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  have h3 : P.natDegree ≤ H.totalDegree := univariate_degree_bound_variable_indexing_and_evaluation H
  omega

theorem log_height_bound_transfer {ρ : Fin (k + 1) → L} {J : ℝ} [NumberField L] (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hρ : ∀ j, logHeight₁ (ρ j) ≤ J) (a : Fin (k + 2)) : logHeight₁ (cons_zero_extend ρ a) ≤ J := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simpa [cons_zero_extend] using left_kernel_of_one_minus_eps
  · simpa [cons_zero_extend] using hρ j

theorem difference_log_height_bound [NumberField L] {J : ℝ} (total_coeff_degree : finrank ℚ L ≤ n) (left_kernel_of_one_minus_eps : 1 ≤ J) {u v : L}
    (hu : logHeight₁ u ≤ J) (boolean_component_weight : logHeight₁ v ≤ J) : logHeight₁ (u - v) ≤ (n + 2) * J := by
  have h := logHeight₁_sub_le u v
  rw [totalWeight_eq_finrank] at h
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h2 : (finrank ℚ L : ℝ) * Real.log 2 ≤ n * J :=
    mul_le_mul (by exact_mod_cast total_coeff_degree) (nonvanishing_log_representation.trans left_kernel_of_one_minus_eps) (Real.log_nonneg (by norm_num)) (by positivity)
  nlinarith

theorem finite_place_unit_iff_valuation_zero [NumberField L] (w : FinitePlace L) {y : L} (hy : y ≠ 0) :
    w y = 1 ↔ valuation_log_at (FinitePlace.maximalIdeal w) y = 0 := by
  have complex_sign_to_zmod2 : (FinitePlace.maximalIdeal w).valuation L y ≠ 0 := by simpa using hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ _ (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _))]
  constructor
  · intro h
    simp only [valuation_log_at, h, WithZero.log_one, neg_zero]
  · intro h
    have h' : WithZero.log ((FinitePlace.maximalIdeal w).valuation L y) = 0 := by simpa [valuation_log_at] using h
    rw [← WithZero.exp_log complex_sign_to_zmod2, h', WithZero.exp_zero]

theorem finite_sum_bound_with_height_spectrum [NumberField L] {A E : ℝ} {F : FinitePlace L → ℝ} {c : FinitePlace L → Prop}
    {dec : DecidablePred c} (h : A + ∑ᶠ w, (F w - if c w then bounded_height_framework.V.height_bound_specialization.local_height_weight w else 0) ≤ E)
    (S : Set (HeightOneSpectrum (𝓞 L))) {U : Set (FinitePlace L)} (hU : U.Finite) (hF : ∀ w, F w ≠ 0 → w ∈ U)
    (hc : ∀ w, c w → w ∈ U ∧ FinitePlace.maximalIdeal w ∈ S)
    (hS : ∀ w, FinitePlace.maximalIdeal w ∈ S → w ∈ U) : A + ∑ᶠ w, F w ≤ sum_of_weights_over_set S + E := by
  have hG : ∀ w, (if c w then bounded_height_framework.V.height_bound_specialization.local_height_weight w else 0) ≠ 0 → w ∈ U := by
    intro w hw
    by_cases h_aeval_eq_submodule : c w
    · exact (hc w h_aeval_eq_submodule).1
    · simp [h_aeval_eq_submodule] at hw
  rw [finsum_sub_distrib (hU.subset hF) (hU.subset hG)] at h
  have hI : ∀ w : FinitePlace L, (if c w then bounded_height_framework.V.height_bound_specialization.local_height_weight w else 0) ≤
      S.indicator local_height_weight (FinitePlace.equivHeightOneSpectrum w) := by
    intro w
    by_cases h_aeval_eq_submodule : c w
    · simp only [h_aeval_eq_submodule, ↓reduceIte, FinitePlace.equivHeightOneSpectrum_apply, Set.indicator_of_mem (hc w h_aeval_eq_submodule).2]
      rfl
    · simp only [h_aeval_eq_submodule, ↓reduceIte]
      exact Set.indicator_nonneg (fun v _ => Real.log_natCast_nonneg _) _
  have hle : ∑ᶠ w, (if c w then bounded_height_framework.V.height_bound_specialization.local_height_weight w else 0) ≤ sum_of_weights_over_set S := by
    calc _ ≤ ∑ᶠ w, S.indicator local_height_weight (FinitePlace.equivHeightOneSpectrum w) :=
          finsum_le_finsum (hU.subset hG) (hU.subset fun w hw => hS w (Set.mem_of_indicator_ne_zero hw)) hI
      _ = ∑ᶠ v, S.indicator local_height_weight v := finsum_comp_equiv _
      _ = sum_of_weights_over_set S := (finsum_mem_def _ _).symm
  linarith

end cell_counting_bound

open cell_counting_bound in
theorem cell_counting_bound_under_fibre_condition (argmax_index : log_height_product_formula) (G : ℕ → ℕ) (fibre : degree_constrained_height_bound G) : cell_counting_bound G := by
  intro k n g J θ L _ _ ρ z w₀ x₀ X main_result_q_submodule_and_formal_series hL hg left_kernel_of_one_minus_eps hθ h_theta_le_bound hρ h_main_hyp h_house_bound_2 h_third_4 hx₀ hX hcard
  classical
  have card_eq_formula : Fintype.card (variable_index_type_variable_indexing_and_evaluation k n ⊕ Unit ⊕ Fin (k + 2)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨p, hpT, hp⟩ := fibre g (variable_index_type_variable_indexing_and_evaluation k n) Unit (Fin (k + 2)) (tensor_balance_indicator_extended k n) card_eq_formula
    (fun a => poly_degree_bound_variable_indexing_and_evaluation (by nlinarith) a) L (hL.1.trans (by nlinarith)) (evaluation_map_main ρ z x₀)
    ((fun x => (lift_to_away_den ρ x₀ x, constant_one_map L k)) '' (X : Set L)) (by rintro _ ⟨x, -, rfl⟩; exact main_property_holds_variable_indexing_and_evaluation ρ z x₀ x)
    (distinct_pairs_property ρ x₀ X _ hcard)
  obtain ⟨x, x_eq_phi_zero, rfl⟩ := hpT
  refine ⟨x, x_eq_phi_zero, ?_⟩
  obtain ⟨hxr, hxx₀, hxh, hcell⟩ := hX x x_eq_phi_zero
  have kernel_nonzero : ∀ a, x - cons_zero_extend ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hxr a (Finset.mem_univ a)
  have h_t0_bound : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
  obtain ⟨false_paired_element_from_galois, bL, hH⟩ := argmax_index L (k + 1) (fun a => (x - cons_zero_extend ρ a)⁻¹) (fun a => inv_ne_zero (kernel_nonzero a))
  let a' : InfinitePlace L → Unit → Unit ⊕ Fin (k + 2) :=
    fun w => if w = w₀ then fun _ => .inl () else fun _ => .inr (false_paired_element_from_galois w)
  let b' : FinitePlace L → Unit → Unit ⊕ Fin (k + 2) := fun w _ => .inr (bL w)
  have ha' : ∀ w, cauchy_determinant (lift_to_away_den ρ x₀ x) (constant_one_map L k) (a' w) ≠ 0 := by
    intro w
    rw [product_inverse_simplication]
    simp only [a']
    split_ifs <;> simp [lift_to_away_den, h_t0_bound, kernel_nonzero]
  have hb' : ∀ w, cauchy_determinant (lift_to_away_den ρ x₀ x) (constant_one_map L k) (b' w) ≠ 0 := by
    intro w
    rw [product_inverse_simplication]
    simp [b', lift_to_away_den, kernel_nonzero]
  have key := hp a' b' ha' hb'
  simp only [product_inverse_simplication, b', lift_to_away_den, Sum.elim_inr] at key
  have hinf : ∑ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - cons_zero_extend ρ (false_paired_element_from_galois w))⁻¹) - log θ ≤
      ∑ w : InfinitePlace L, (w.mult : ℝ) *
        log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - cons_zero_extend ρ a) (a' w ()))⁻¹) := by
    have log_height_bound_2 : ∀ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - cons_zero_extend ρ (false_paired_element_from_galois w))⁻¹) +
        (if w = w₀ then -log θ else 0) ≤
        (w.mult : ℝ) * log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - cons_zero_extend ρ a) (a' w ()))⁻¹) := by
      intro w
      by_cases hw : w = w₀
      · have hA : 0 < w (x - x₀) := w.pos_iff.mpr h_t0_bound
        have hB : 0 < w (x - cons_zero_extend ρ (false_paired_element_from_galois w)) := w.pos_iff.mpr (kernel_nonzero _)
        have hl : log (w (x - x₀)) ≤ log θ + log (w (x - cons_zero_extend ρ (false_paired_element_from_galois w))) := by
          rw [← Real.log_mul hθ.ne' hB.ne']
          exact Real.log_le_log hA (hw ▸ hcell _)
        have hm : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
        have hlt : log θ ≤ 0 := Real.log_nonpos hθ.le h_theta_le_bound
        simp only [a', hw, ite_true, Sum.elim_inl, map_inv₀, Real.log_inv]
        rw [← hw]
        nlinarith
      · simp [a', hw]
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => log_height_bound_2 w
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ w₀] at hsum
    simpa [sub_eq_add_neg] using hsum
  set U : Set (FinitePlace L) := ⋃ a, Function.mulSupport fun w : FinitePlace L => w (x - cons_zero_extend ρ a) with submatrix_def
  have hU : U.Finite := Set.finite_iUnion fun a => FinitePlace.hasFiniteMulSupport (kernel_nonzero a)
  have param_in_u : ∀ w (a : Fin (k + 2)), w (x - cons_zero_extend ρ a) ≠ 1 → w ∈ U := fun w a h =>
    Set.mem_iUnion.mpr ⟨a, Function.mem_mulSupport.mpr h⟩
  have hfin := finite_sum_bound_with_height_spectrum key (nonvanishing_set_of_rho ρ x \ (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀ ∪ nonvanishing_spectrum_set z)) hU ?_ ?_ ?_
  rotate_left
  · intro w hw
    refine param_in_u w (bL w) fun h1 => hw ?_
    rw [map_inv₀, h1, inv_one, Real.log_one]
  · rintro w ⟨h_deg, -, hs⟩
    refine ⟨param_in_u w _ hs, ⟨bL w, fun h0 => hs ((finite_place_unit_iff_valuation_zero w (kernel_nonzero _)).mpr h0)⟩, ?_⟩
    simp only [Set.mem_union, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a, b, hab, add_order_eq_n⟩
      have hnz : cons_zero_extend ρ a - cons_zero_extend ρ b ≠ 0 := sub_ne_zero.mpr (hρ.2.ne hab)
      exact add_order_eq_n ((finite_place_unit_iff_valuation_zero w hnz).mp (h_deg (.inl (a, b)) hnz))
    · rintro ⟨a, add_order_eq_n⟩
      have hnz : x₀ - cons_zero_extend ρ a ≠ 0 := Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
      exact add_order_eq_n ((finite_place_unit_iff_valuation_zero w hnz).mp (h_deg (.inr (.inl a)) hnz))
    · rintro ⟨j, add_order_eq_n⟩
      by_cases hz : z j = 0
      · exact add_order_eq_n (by simp [hz, valuation_log_at])
      · exact add_order_eq_n ((finite_place_unit_iff_valuation_zero w hz).mp (h_deg (.inr (.inr j)) hz))
  · rintro w ⟨⟨a, add_order_eq_n⟩, -⟩
    exact param_in_u w a fun h1 => add_order_eq_n ((finite_place_unit_iff_valuation_zero w (kernel_nonzero a)).mp h1)
  have hr := log_height_bound_transfer (by linarith) h_main_hyp
  have hcf : ∀ j, logHeight₁ (evaluation_map_main ρ z x₀ j) ≤ (n + 2) * J := by
    rintro (⟨a, b⟩ | a | j)
    · exact difference_log_height_bound hL.1 left_kernel_of_one_minus_eps (hr a) (hr b)
    · exact difference_log_height_bound hL.1 left_kernel_of_one_minus_eps h_third_4 (hr a)
    · have := h_house_bound_2 j
      simp only [evaluation_map_main, Sum.elim_inr]
      nlinarith
  have hq : ∀ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - cons_zero_extend ρ a) l) ≤ (n + 2) * J := by
    rintro (_ | a)
    · exact difference_log_height_bound hL.1 left_kernel_of_one_minus_eps hxh h_third_4
    · exact difference_log_height_bound hL.1 left_kernel_of_one_minus_eps hxh (hr a)
  have hs1 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j (_ : j ∈ Finset.univ) => hcf j
  have pfaffian_as_determinant_of_submatrix := Finset.sum_le_card_nsmul Finset.univ _ _ fun l (_ : l ∈ Finset.univ) => hq l
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    nsmul_eq_mul] at hs1 pfaffian_as_determinant_of_submatrix
  push_cast at hs1 pfaffian_as_determinant_of_submatrix
  have h_weighted_sum_bound_2 : (k : ℝ) ≤ n := by exact_mod_cast main_result_q_submodule_and_formal_series
  have fiber_count_indexed : ((k + 2) * (k + 2) + (k + 2 + n) + (1 + (k + 2)) : ℝ) ≤ (n + 4) ^ 2 := by nlinarith
  have disjoint_not_mem : (0 : ℝ) ≤ (n + 2) * J := by positivity
  set S1 := ∑ j, logHeight₁ (evaluation_map_main ρ z x₀ j) with hS1
  set kth_power_subalgebra_galois_action := ∑ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - cons_zero_extend ρ a) l) with hS2
  have hsum : S1 + kth_power_subalgebra_galois_action ≤ (n + 4) ^ 2 * ((n + 2) * J) := by
    have := mul_le_mul_of_nonneg_right fiber_count_indexed disjoint_not_mem
    nlinarith
  have hA : S1 + kth_power_subalgebra_galois_action + log |(discr L : ℝ)| ≤ (n + 4) ^ 3 * J := by
    have h2 : (1 : ℝ) ≤ 2 * (n + 4) ^ 2 := by nlinarith
    nlinarith [hL.2]
  have hg0 : (0 : ℝ) < g := by
    have : 0 < g := lt_of_lt_of_le (by positivity) hg
    exact_mod_cast this
  have hE : 1 / ((g : ℝ) + 1) * (S1 + kth_power_subalgebra_galois_action) + log |(discr L : ℝ)| / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / g := by
    have e1 : 1 / ((g : ℝ) + 1) * (S1 + kth_power_subalgebra_galois_action) + log |(discr L : ℝ)| / ((g : ℝ) + 1) =
        (S1 + kth_power_subalgebra_galois_action + log |(discr L : ℝ)|) / ((g : ℝ) + 1) := by ring
    have hN : (0 : ℝ) ≤ (n + 4) ^ 3 * J := mul_nonneg (by positivity) (by linarith)
    rw [e1]
    calc (S1 + kth_power_subalgebra_galois_action + log |(discr L : ℝ)|) / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / ((g : ℝ) + 1) := by gcongr
      _ ≤ (n + 4) ^ 3 * J / g := div_le_div_of_nonneg_left hN hg0 (by linarith)
  have hc : log_height_of_inverses ρ x = logHeight fun a => (x - cons_zero_extend ρ a)⁻¹ := rfl
  rw [hc, hH]
  linarith
end valuation_height_bounds_4.diophantine_counting_height_bounds
