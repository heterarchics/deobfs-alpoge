import Mathlib
import Proofs.taylor_approximation_shift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K.growth_tower_construction

open Metric Set Module smoothness_algebra cont_diff_preservation bounded_function_algebra approximation_transfer_2

theorem scaled_product_sum (r x L : ℝ) (A : ℕ) (hr : 0 < r) (hx : 0 ≤ x) (hL : x ≤ L) (hA : L / r < A) :
    ∃ i : Fin A, (i : ℝ) * r ≤ x ∧ x < i * r + r := by
  have h0 : 0 ≤ x / r := by positivity
  have h1 : ⌊x / r⌋₊ < A := (Nat.floor_lt h0).2 (lt_of_le_of_lt (by gcongr) hA)
  refine ⟨⟨_, h1⟩, (le_div_iff₀ hr).1 (Nat.floor_le h0), ?_⟩
  have := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one (x / r))
  show x < (⌊x / r⌋₊ : ℝ) * r + r
  linarith

theorem finsupp_from_box (h2 : s_unit_equation_bound) (h3 : strip_domain_existence) : ∃ (n : ℕ) (D : Fin n → matrix_inverse_data ℂ), n ≤ 65536 ^ 100 ∧ (∀ i, domain_conditions (D i)) ∧
    ∀ z : ℂ, |z.re| < 1 → 3 / 4 < z.im → ∃ i, z ∈ (D i).U := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 10 ^ 226 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 10 ^ 224 / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have h_twenty_over_r_lt_a : 20 / r < A := by rw [hA, hr]; norm_num
  have hd : ∀ p : Fin A × Fin A, ∃ D, domain_conditions D ∧ (3 / 4 + (p.2 : ℝ) * r ≤ 20 →
      ball (⟨-1 + (p.1 : ℝ) * r, 3 / 4 + (p.2 : ℝ) * r⟩ : ℂ) (2 * r) ⊆ D.U) := by
    intro p
    by_cases h : 3 / 4 + (p.2 : ℝ) * r ≤ 20
    · obtain ⟨D, hD, hb⟩ := h2 ⟨-1 + (p.1 : ℝ) * r, 3 / 4 + (p.2 : ℝ) * r⟩
        (le_add_of_nonneg_right (by positivity)) h
      exact ⟨D, hD, fun _ => by rw [show 2 * r = 1 / 10 ^ 224 by rw [hr]; ring]; exact hb⟩
    · obtain ⟨D, hD, -⟩ := h3 0
      exact ⟨D, hD, fun h' => absurd h' h⟩
  choose D₁ obtain_extra_2 hb₁ using hd
  choose D₂ d_bound hb₂ using fun k : Fin 17 => h3 (-1 + (k : ℝ) * (1 / 8))
  let e := Fintype.equivFin ((Fin A × Fin A) ⊕ Fin 17)
  refine ⟨_, fun i => Sum.elim D₁ D₂ (e.symm i), ?_, fun i => ?_, fun z coordinate_satisfies_H hz2 => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hA]; norm_num
  · show domain_conditions (Sum.elim D₁ D₂ (e.symm i))
    rcases e.symm i with p | k
    · exact obtain_extra_2 p
    · exact d_bound k
  · obtain ⟨a1, a2⟩ := abs_lt.1 coordinate_satisfies_H
    by_cases h : 20 ≤ z.im
    · obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := scaled_product_sum (1 / 8) (z.re + 1) 2 17 (by norm_num) (by linarith) (by linarith)
        (by norm_num)
      refine ⟨e (.inr k), ?_⟩
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact hb₂ k ⟨by rw [abs_le]; constructor <;> linarith, h⟩
    · obtain ⟨i, i_two_ge_one, inv_gamma_mul_eq_one⟩ := scaled_product_sum r (z.re + 1) 20 A hr0 (by linarith) (by linarith) h_twenty_over_r_lt_a
      obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := scaled_product_sum r (z.im - 3 / 4) 20 A hr0 (by linarith) (by linarith) h_twenty_over_r_lt_a
      refine ⟨e (.inl (i, k)), ?_⟩
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      refine hb₁ (i, k) (by show 3 / 4 + (k : ℝ) * r ≤ 20; linarith) ?_
      rw [mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      simp only [Complex.sub_re, Complex.sub_im]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

def sign_form (c : ℕ) : ℕ → ℕ → ℕ
  | 0, M => (M + 2) ^ (4 * (M + 1) ^ 2)
  | N + 1, M => (M + 100) ^ c * sign_form c N ((M + 100) ^ c)

theorem monotone_of_growth_function (c N : ℕ) : Monotone (sign_form c N) := by
  induction N with
  | zero =>
    intro a b h
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by gcongr))
  | succ N ih =>
    intro a b h
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (ih (Nat.pow_le_pow_left (by omega) _))

theorem growth_bound_by_power (c : ℕ) (hc : 1 ≤ c) (N : ℕ) : ∀ M y, (M + 100) ^ (c + 1) ^ N ≤ y →
    sign_form c N M ≤ y ^ N * sign_form c 0 y := by
  induction N with
  | zero =>
    intro M y h
    rw [pow_zero, pow_one] at h
    rw [pow_zero, one_mul]
    exact monotone_of_growth_function c 0 (by omega)
  | succ N ih =>
    intro M y h
    have h1 : M + 100 ≤ (M + 100) ^ c := Nat.le_self_pow (by omega) _
    have h2 : (M + 100) ^ c + 100 ≤ (M + 100) ^ (c + 1) := by rw [pow_succ]; nlinarith
    have h3 : ((M + 100) ^ c + 100) ^ (c + 1) ^ N ≤ y := by
      refine (Nat.pow_le_pow_left h2 _).trans ?_
      rwa [← pow_mul, ← pow_succ']
    have h4 : (M + 100) ^ c ≤ y :=
      le_trans (le_trans (by omega) (Nat.le_self_pow (by positivity) _)) h3
    calc sign_form c (N + 1) M = (M + 100) ^ c * sign_form c N ((M + 100) ^ c) := rfl
      _ ≤ y * (y ^ N * sign_form c 0 y) := Nat.mul_le_mul h4 (ih _ y h3)
      _ = _ := by rw [pow_succ' y N, mul_assoc]

theorem core_existence_from_parameters (c n N M : ℕ) (hc : 1 ≤ c) (hc' : c + 1 ≤ 2 ^ 11) (hn : n ≤ 65536 ^ 100) (hN : N ≤ M) :
    n ^ N * sign_form c N (6 * M) ≤ iterated_power_tower_bounded_height_finiteness 6 (M + 16) := by
  obtain ⟨M', hM'⟩ : ∃ M', M' = 2 ^ (M + 16) := ⟨_, rfl⟩
  have m_le_m_sq : M < 2 ^ M := Nat.lt_two_pow_self
  have e1 : M' = 2 ^ M * 65536 := by rw [hM', pow_add]; norm_num
  have hB : growth_param_conditions M' := by show 65536 ≤ M'; omega
  have nonzero_weight_existence_main_implication_chains_2 : iterated_power_tower_bounded_height_finiteness 6 (M + 16) = iterated_power_tower_bounded_height_finiteness 5 M' := by rw [hM']; exact (polynomial_ring_hom_composition 5 1 _).symm
  have hNM : N ≤ M' := by omega
  have hy : (6 * M + 100) ^ (c + 1) ^ N ≤ iterated_power_tower_bounded_height_finiteness 2 M' := by
    refine up_pow_commutes (k := 0) (c := 11) hB (by norm_num) (le_trans (by omega) (iterate_extensive 1 M')) ?_
    calc (c + 1) ^ N ≤ (2 ^ 11) ^ N := Nat.pow_le_pow_left hc' _
      _ = (2 ^ N) ^ 11 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ M' ^ 11 := Nat.pow_le_pow_left (by
          have : 2 ^ N ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hN
          omega) _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = iterated_power_tower_bounded_height_finiteness 2 M' := ⟨_, rfl⟩
  have h_kappa_prop : 65536 ≤ Y := by rw [hY]; exact hB.iterated_power_tower_bounded_height_finiteness 2
  have a1 : n ^ N ≤ iterated_power_tower_bounded_height_finiteness 4 M' := by
    refine le_trans (up_pow_commutes (k := 0) (c := 1) hB (by norm_num) (up (k := 0) (c := 100) hB (by norm_num)
      (hn.trans (Nat.pow_le_pow_left hB _))) (by rw [pow_one]; exact hNM)) (iterated_op_monotone (by omega) _)
  have a2 : Y ^ N ≤ iterated_power_tower_bounded_height_finiteness 4 M' := up_pow_commutes (k := 2) (c := 1) hB (by norm_num)
    (by rw [hY]; exact iterated_op_monotone_succ 2 _) (by rw [pow_one]; exact hNM.trans (iterate_extensive 2 _))
  have a3 : sign_form c 0 Y ≤ iterated_power_tower_bounded_height_finiteness 4 M' := up_pow_commutes (k := 2) (c := 3) hB (by norm_num)
    (up (k := 2) (c := 2) hB (by norm_num) (by rw [← hY]; nlinarith)) (by
      rw [← hY]
      have : Y ^ 3 = Y * Y ^ 2 := by ring
      nlinarith)
  rw [nonzero_weight_existence_main_implication_chains_2]
  refine up (k := 4) (c := 3) hB (by norm_num) ?_
  calc n ^ N * sign_form c N (6 * M) ≤ iterated_power_tower_bounded_height_finiteness 4 M' * (iterated_power_tower_bounded_height_finiteness 4 M' * iterated_power_tower_bounded_height_finiteness 4 M') :=
        Nat.mul_le_mul a1 ((growth_bound_by_power c hc N _ Y (hY ▸ hy)).trans (Nat.mul_le_mul a2 a3))
    _ = _ := by ring

def matrix_reduction_relation (c : ℕ) (D : matrix_inverse_data ℂ) : Prop :=
  equidistribution_structure D 30 inverse_2pi_i_eta ∧ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (C : matrix_inverse_data X) (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → equidistribution_structure C 30 ξ → uniform_zero_bound C b →
      uniform_zero_bound (C.height_prod_le D) (fun M => (M + 100) ^ c * b ((M + 100) ^ c))

theorem sub_fin_succ (h3 : base_case_prop) (c N : ℕ) : ∀ D : Fin N → matrix_inverse_data ℂ, (∀ i, matrix_reduction_relation c (D i)) →
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (C : matrix_inverse_data X) (ξ : X → X →L[ℝ] X) (φ : (Fin N → ℂ) →L[ℝ] X), equidistribution_structure C 30 ξ ∧ uniform_zero_bound C (sign_form c N) ∧
      Function.Bijective φ ∧ (∀ z, (∀ i, z i ∈ (D i).U) → φ z ∈ C.U) ∧
      ∀ i d g, hermitian_complex_structure (D i) d g → ∃ f, hermitian_complex_structure C d f ∧ ∀ z, g (z i) = f (φ z) := by
  induction N with
  | zero =>
    intro D _
    refine ⟨Fin 0 → ℂ, inferInstance, inferInstance, inferInstance, ⟨univ, ∅⟩, fun _ => .id ℝ _,
      .id ℝ _, ⟨⟨isOpen_univ, fun _ h => h.elim⟩, fun _ _ => Function.bijective_id, fun _ h => h.elim,
        ⟨_, .mono (Nat.zero_le _) (.const 0), fun _ _ => le_rfl, fun _ => (toFinite _).isCompact⟩,
        fun _ _ ζ hζ => absurd (Subsingleton.elim _ _) hζ⟩, h3, Function.bijective_id,
      fun _ _ => mem_univ _, fun i => i.elim0⟩
  | succ N ih =>
    intro D hD
    obtain ⟨X, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, C, ξ, φ, hN, hK, hφ, hU, hG⟩ := ih (fun i => D i.succ) fun i => hD i.succ
    refine ⟨X × ℂ, inferInstance, inferInstance, inferInstance, C.height_prod_le (D 0), _,
      (φ.comp (ContinuousLinearMap.pi fun i : Fin N =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℂ) i.succ)).prod (.proj 0),
      taylor_product_rule hN (hD 0).1, (hD 0).2 X C ξ _ (monotone_of_growth_function c N) hN hK, ⟨fun z w h => ?_, fun p => ?_⟩,
      fun z hz => ⟨hU (fun i => z i.succ) fun i => hz i.succ, hz 0⟩, fun i => ?_⟩
    · funext i
      refine Fin.cases (Prod.ext_iff.1 h).2 (fun j => ?_) i
      exact congrFun (hφ.1 (Prod.ext_iff.1 h).1) j
    · obtain ⟨w, hw⟩ := hφ.2 p.1
      exact ⟨Fin.cons p.2 w, Prod.ext hw rfl⟩
    · refine Fin.cases (fun d g hg => ⟨_, taylor_shift_snd_component hg, fun _ => rfl⟩) (fun j d g hg => ?_) i
      obtain ⟨f, hf, he⟩ := hG j d g hg
      exact ⟨_, taylor_shift_fst_component hf, fun z => he fun i => z i.succ⟩

end bounded_height_finiteness.K.growth_tower_construction

namespace bounded_height_finiteness.K

open Set Module smoothness_algebra cont_diff_preservation bounded_function_algebra approximation_transfer_2 growth_tower_construction

theorem final_product_growth_bound_under_hypotheses (h3 : base_case_prop) (delta_x_expansion_sum : galois_sum_bound) (delta_eq_difference : s_unit_equation_bound) (h_main_implication : strip_domain_existence) : product_growth_bound_lift_frame_transfer := by
  intro N
  obtain ⟨n, D, hn, hD, hcov⟩ := finsupp_from_box delta_eq_difference h_main_implication
  choose D' hU hN p1 p2 two_pow_le_ack_three pow_four_le_two_pow ad_H_is_diagonalizable hst using fun i => delta_x_expansion_sum (D i) (hD i)
  have left_kernel_of_one_minus_eps : IsOpen (structure_main_data_bundle N).U := by
    show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
        (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
  have key : uniform_zero_bound (structure_main_data_bundle N) (fun M => n ^ N * sign_form 2000 N (6 * M)) := by
    refine approx_rate_local_to_global (b := fun M => sign_form 2000 N (6 * M)) (n ^ N)
      (fun k => {z | ∀ i, z i ∈ (D' (finFunctionFinEquiv.symm k i)).U}) (fun z hz => ?_) fun k => ?_
    · choose f hf using fun i => hcov (z i) (hz i).1 (hz i).2
      refine mem_iUnion.2 ⟨finFunctionFinEquiv f, fun i => ?_⟩
      rw [Equiv.symm_apply_apply, hU]; exact hf i
    · obtain ⟨X, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, C, ξ, φ, hC, hK, hφ, hm, hG⟩ := sub_fin_succ h3 2000 N
        (fun i => D' (finFunctionFinEquiv.symm k i)) fun i => ⟨hN _, hst _⟩
      refine approx_rate_composition φ 6 (by norm_num) hC.smooth (left_kernel_of_one_minus_eps.inter ?_) (fun z hz => hm z hz.2) hφ.1.injOn
        (fun z _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact hφ⟩) ?_ hK
      · rw [setOf_forall]
        exact isOpen_iInter_of_finite fun i => (hN _).smooth.1.preimage (continuous_apply i)
      · rintro h ⟨i, f, hf, hh⟩
        have hP : weakly_constructible (D' (finFunctionFinEquiv.symm k i)) 6 f := by
          rcases hf with rfl | rfl | rfl | rfl | rfl
          exacts [p1 _, p2 _, two_pow_le_ack_three _, pow_four_le_two_pow _, ad_H_is_diagonalizable _]
        rcases hh with rfl | rfl
        · obtain ⟨g, hg, he⟩ := hG i 6 _ ((complex_degree_iff_real_imag_parts _ _).1 hP).1
          exact ⟨g, hg, fun z _ => he z⟩
        · obtain ⟨g, hg, he⟩ := hG i 6 _ ((complex_degree_iff_real_imag_parts _ _).1 hP).2
          exact ⟨g, hg, fun z _ => he z⟩
  intro M W _ _ _ hM V _ _ _ F hF Z one_point_weighted_sum_probabilistic_independence_bounds
  refine (key M W hM V F hF Z one_point_weighted_sum_probabilistic_independence_bounds).trans (core_existence_from_parameters 2000 n N M (by norm_num) (by norm_num) hn ?_)
  have : finrank ℝ (Fin N → ℂ) = N * 2 := by
    rw [Module.finrank_pi_fintype]; simp
  omega

end bounded_height_finiteness.K
