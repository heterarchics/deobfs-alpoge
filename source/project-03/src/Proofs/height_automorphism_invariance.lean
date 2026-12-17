module
public import Proofs.root_of_unity_height_approx
import Proofs.height_normalization
import Proofs.height_subadditivity
import Proofs.height_power_multiplicativity
import Proofs.number_field_embedding_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

private theorem ring_hom_bijective {K : Type} [Field K] [NumberField K] (τ : K →+* K) :
    Function.Bijective τ :=
  Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom

private theorem infinite_place_product_invariant_under_aut {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (x : K) :
    ∏ w : InfinitePlace K, max (w (e x)) 1 ^ w.mult =
      ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult := by
  let E : InfinitePlace K ≃ InfinitePlace K :=
    { toFun := fun w => w.comap (e : K →+* K)
      invFun := fun w => w.comap (e.symm : K →+* K)
      left_inv := fun w => InfinitePlace.ext _ _ fun y => by simp
      right_inv := fun w => InfinitePlace.ext _ _ fun y => by simp }
  refine Fintype.prod_equiv E _ _ fun w => ?_
  have hm : (w.comap (e : K →+* K)).mult = w.mult := by
    unfold InfinitePlace.mult
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mp h1) h2
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mpr h2) h1
    · rfl
  change _ = max ((w.comap (e : K →+* K)) x) 1 ^ (w.comap (e : K →+* K)).mult
  rw [hm, InfinitePlace.comap_apply]
  rfl

private theorem sup_fin_two_eq_max (f : Fin 2 → ℝ) : ⨆ i, f i = max (f 0) (f 1) := by
  have hb : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup hb 0) (le_ciSup hb 1)

private theorem finite_place_product_formula_height_and_lattice_definitions_3 {K : Type} [Field K] [NumberField K] {x : K} (hx : x ≠ 0)
    {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K} (ha : (n : K) * x = a) :
    ∏ᶠ v : FinitePlace K, max (v x) 1 =
      ((Ideal.span (Set.range ![(n : 𝓞 K), a])).absNorm : ℝ)⁻¹ /
        ∏ᶠ v : FinitePlace K, v (n : K) := by
  have n_cast_ne_zero : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have haK : (a : K) ≠ 0 := by rw [← ha]; exact mul_ne_zero n_cast_ne_zero hx
  have boolean_component_weight : ∀ i, ((![(n : 𝓞 K), a] i : 𝓞 K) : K) ≠ 0 := fun i => by
    fin_cases i
    · simpa using n_cast_ne_zero
    · simpa using haK
  have kernel_nonzero : ![(n : 𝓞 K), a] ≠ 0 := fun h => boolean_component_weight 0 (by rw [h]; simp)
  have H_product_rule := absNorm_mul_finprod_finitePlace_eq_one kernel_nonzero
  have existence_special_eigenvector : ∀ v : FinitePlace K, max (v x) 1 =
      (⨆ i, v ((![(n : 𝓞 K), a] i : 𝓞 K) : K)) / v (n : K) := fun v => by
    have hpos : 0 < v (n : K) := FinitePlace.pos_iff.mpr n_cast_ne_zero
    rw [sup_fin_two_eq_max, eq_div_iff hpos.ne']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ha, map_mul]
    push_cast
    rw [mul_comm, mul_max_of_nonneg _ _ hpos.le, mul_one, max_comm]
  simp_rw [existence_special_eigenvector]
  rw [finprod_div_distrib (.iSup fun i => FinitePlace.hasFiniteMulSupport (boolean_component_weight i))
    (FinitePlace.hasFiniteMulSupport n_cast_ne_zero), eq_inv_of_mul_eq_one_right H_product_rule]

private theorem absNorm_invariant_under_aut {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (s : Set (𝓞 K)) :
    (Ideal.span (RingOfIntegers.mapRingEquiv e '' s)).absNorm = (Ideal.span s).absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e)
    (by rw [Ideal.map_span]; rfl)).toEquiv.symm

private theorem mul_height_one_equiv_invariant {K : Type} [Field K] [NumberField K] (e : K ≃+* K) (x : K) :
    Height.mulHeight₁ (e x) = Height.mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨n, hn, a, hna, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set a' : 𝓞 K := RingOfIntegers.mapRingEquiv e a
  have h_le_add_eq : (n : K) * e x = a' := by
    rw [← map_natCast e n, ← map_mul, hna]
    rfl
  have hex : e x ≠ 0 := (map_ne_zero e).mpr hx
  have hrange : Set.range ![(n : 𝓞 K), a'] =
      RingOfIntegers.mapRingEquiv e '' Set.range ![(n : 𝓞 K), a] := by
    rw [← Set.range_comp]
    congr 1
    funext i
    fin_cases i
    · simp
    · rfl
  rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, infinite_place_product_invariant_under_aut,
    finite_place_product_formula_height_and_lattice_definitions_3 hex hn h_le_add_eq, finite_place_product_formula_height_and_lattice_definitions_3 hx hn hna, hrange, absNorm_invariant_under_aut]

private theorem log_height_invariant_under_ring_endomorphism (hB : height_normalization_conjecture) {K : Type} [Field K] [NumberField K]
    (τ : K →+* K) (y : K) : log_height_single_element (τ y) = log_height_single_element y := by
  rw [hB.1, hB.1, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁]
  have := mul_height_one_equiv_invariant (RingEquiv.ofBijective τ (ring_hom_bijective τ)) y
  rw [← this]
  rfl

private theorem log_three_gt_one_height_and_lattice_definitions : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem height_ratio_bound_conclusion : height_ratio_bound_height_and_lattice_definitions_2 := by
  intro K _ _ σ τ hστ a b h ha hb homogeneous_degree b_is_homogeneous hlt
  have hB := height_normalization_conjecture_theorem
  have h_in_z_a := height_subadditivity_from_normalization hB K
  have morphism_evaluation_at_points := height_power_multiplicativity_from_normalization hB K
  have hτ : ∀ y : K, log_height_single_element (τ y) = log_height_single_element y := log_height_invariant_under_ring_endomorphism hB τ
  have hinv : ∀ y : K, log_height_single_element y⁻¹ = log_height_single_element y := fun y => by
    have := morphism_evaluation_at_points y (-1)
    simpa using this
  have house_one_le_one_house_function_and_theta_polynomials : log_height_single_element (1 : K) = 0 := by
    have := morphism_evaluation_at_points (1 : K) 0
    simpa using this
  have log_height_neg_one : log_height_single_element (-1 : K) = 0 := by
    have := morphism_evaluation_at_points (-1 : K) 2
    norm_num [house_one_le_one_house_function_and_theta_polynomials] at this
    linarith
  set d : ℕ := Module.finrank ℚ K
  set x : K := a * τ a * (b * τ b)⁻¹ with h_x_def
  set β : K := x + -1 with h_degree_bound_31
  have quot_bound : log_height_single_element β ≤ 4 * h + Real.log 2 := by
    have h1 := (h_in_z_a x (-1)).2
    have h2 := (h_in_z_a (a * τ a) (b * τ b)⁻¹).1
    have h3 := (h_in_z_a a (τ a)).1
    have h4 := (h_in_z_a b (τ b)).1
    rw [hinv] at h2
    rw [hτ] at h3 h4
    rw [log_height_neg_one] at h1
    linarith
  set A : ℝ := ‖σ a‖
  set B : ℝ := ‖σ b‖
  have hA : 0 ≤ A := norm_nonneg _
  have b_pos_x : 0 < B := lt_of_le_of_lt hA hlt
  have hsq : ∀ y : K, σ (y * τ y) = ((‖σ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [map_mul, hστ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have sigma_fixes_beta : σ β = ((A ^ 2 / B ^ 2 - 1 : ℝ) : ℂ) := by
    rw [h_degree_bound_31, h_x_def, map_add, map_mul, map_inv₀, hsq, hsq, map_neg, map_one]
    push_cast
    ring
  have hr : A ^ 2 / B ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hlt hA two_ne_zero
  have h_norm_sigma_beta : ‖σ β‖ = 1 - A ^ 2 / B ^ 2 := by
    rw [sigma_fixes_beta, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have beta_ne_zero : β ≠ 0 := by
    intro h0
    have : ‖σ β‖ = 0 := by rw [h0, map_zero, norm_zero]
    linarith
  have hL := number_field_embedding_lower_bound_instance K σ β beta_ne_zero
  change Real.exp (-((d : ℝ) * log_height_single_element β)) ≤ ‖σ β‖ at hL
  set N : ℕ := d * (4 * h + 1) with card_def_2
  have h_approx_const_eq : (3 : ℝ) ^ N = Real.exp (N * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have d_eq_g : (d : ℝ) * log_height_single_element β ≤ N * Real.log 3 := by
    have linear_le_tower := Real.log_two_lt_d9
    have h_witness_45 := log_three_gt_one_height_and_lattice_definitions
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hN : (N : ℝ) = d * (4 * h + 1) := by rw [card_def_2]; push_cast; ring
    rw [hN]
    have : log_height_single_element β ≤ (4 * h + 1) * Real.log 3 := by nlinarith
    calc (d : ℝ) * log_height_single_element β ≤ d * ((4 * h + 1) * Real.log 3) :=
          mul_le_mul_of_nonneg_left this hd
      _ = d * (4 * h + 1) * Real.log 3 := by ring
  have hε : 1 / (3 : ℝ) ^ N ≤ 1 - A ^ 2 / B ^ 2 := by
    rw [← h_norm_sigma_beta, h_approx_const_eq, one_div, ← Real.exp_neg]
    exact le_trans (Real.exp_le_exp.mpr (neg_le_neg d_eq_g)) hL
  set t : ℝ := 1 / (3 : ℝ) ^ N with t_def
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have height_eq_one_when_in_ring : t ≤ 1 := by
    rw [t_def, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hA2 : A ^ 2 ≤ (1 - t) * B ^ 2 := by
    have h' : t * B ^ 2 ≤ (1 - A ^ 2 / B ^ 2) * B ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg B)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at h'
    rw [sub_mul, one_mul]
    linarith
  have hgoal : (1 - 1 / (bound_d_h d h : ℝ)) = 1 - t / 2 := by
    rw [t_def, bound_d_h]
    push_cast
    ring
  change A ≤ (1 - 1 / (bound_d_h d h : ℝ)) * B
  rw [hgoal]
  by_contra hcon
  push Not at hcon
  have hc : 0 ≤ (1 - t / 2) * B := by nlinarith
  nlinarith [mul_self_lt_mul_self hc hcon]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
