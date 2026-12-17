import Proofs.transcendence_degree_bounds_2
import Proofs.val_norm_properties

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework Real
open bounded_height_framework.distance_completeness Height
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis)

namespace depth_size_tower_bounds

private theorem nat_lt_two_pow_depth_size_tower_bounds (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem tower_two_eq_two_pow_two_pow (x : ℕ) : sub_fin_succ 2 x = 2 ^ 2 ^ x := rfl

private theorem depth_lower_bound_depth_size_tower_bounds (g : ℕ) : g + 1 ≤ depth g := by
  have h : g + 1 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    have h1 : g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [depth, tower_two_eq_two_pow_two_pow]
  generalize 10 ^ 24 * (g + 2) ^ 2 = y at h
  exact h.trans ((nat_lt_two_pow_depth_size_tower_bounds y).le.trans (nat_lt_two_pow_depth_size_tower_bounds _).le)

private theorem g_leq_size_of_depth (g : ℕ) : g ≤ size (depth g) := by
  have h := depth_lower_bound_depth_size_tower_bounds g
  unfold size
  generalize depth g = D at h ⊢
  exact (by omega : g ≤ D).trans ((nat_lt_two_pow_depth_size_tower_bounds D).le.trans (nat_lt_two_pow_depth_size_tower_bounds _).le)

private theorem poly_bound_by_tower (D c : ℕ) (hc : 1 ≤ c) : D + c ^ 3 ≤ 2 ^ (2 ^ 2 ^ (D + c ^ 2) + 1) := by
  have norm_inv_two_complex_le_one : c ≤ c ^ 2 := by nlinarith
  have hdc_2 : D ≤ D * c := Nat.le_mul_of_pos_right _ hc
  have h0 : D + c ^ 3 ≤ (D + c ^ 2) * c := by nlinarith
  generalize hm : D + c ^ 2 = m at h0
  have h1 : D + c ^ 3 ≤ m * m := h0.trans (Nat.mul_le_mul_left _ (by omega))
  have h2 : m * m < 2 ^ (m + m) := by rw [pow_add]; exact Nat.mul_self_lt_mul_self (nat_lt_two_pow_depth_size_tower_bounds m)
  have h3 : m + m ≤ 2 ^ 2 ^ m + 1 := by
    have a := nat_lt_two_pow_depth_size_tower_bounds m
    have b : 2 ^ (m + 1) ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right two_pos a
    rw [pow_succ] at b
    omega
  exact h1.trans (h2.le.trans (Nat.pow_le_pow_right two_pos h3))

private theorem depth_plus_ackermann_leq_bound (g : ℕ) : depth g + threshold_power (g + 1) 3 ≤ fiber_card g := by
  unfold fiber_card size_bound_transcendence_degree_height_bounds threshold_power size
  exact poly_bound_by_tower _ _ (by omega)

private theorem exp_depth_plus_ackermann_leq_bound (g : ℕ) : 2 ^ (depth g + threshold_power (g + 1) 2) ≤ size_bound_transcendence_degree_height_bounds g := by
  unfold size_bound_transcendence_degree_height_bounds size
  exact (nat_lt_two_pow_depth_size_tower_bounds _).le

private theorem size_depth_pow_leq_bound (g n : ℕ) (hn : n ≤ g + 1) : (size (depth g) + 2) ^ (n + 3) ≤ size_bound_transcendence_degree_height_bounds g := by
  unfold size_bound_transcendence_degree_height_bounds size threshold_power
  generalize depth g = D
  generalize hc : 1000 * (g + 1 + 1) = c
  have hS : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have h_iter_le : 2 ≤ 2 ^ 2 ^ D := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 2 ^ D := Nat.pow_le_pow_right two_pos hS
  have hb : 2 ^ 2 ^ D + 2 ≤ 2 ^ (2 ^ D + 1) := by rw [pow_succ]; omega
  have norm_inv_two_complex_le_one : 2 * (g + 4) ≤ 2 ^ c ^ 2 := by
    have h1 : 2 * (g + 4) ≤ c := by omega
    have h2 : c ≤ c ^ 2 := by nlinarith
    exact h1.trans (h2.trans (nat_lt_two_pow_depth_size_tower_bounds _).le)
  calc (2 ^ 2 ^ D + 2) ^ (n + 3) ≤ (2 ^ (2 ^ D + 1)) ^ (n + 3) := Nat.pow_le_pow_left hb _
    _ = 2 ^ ((2 ^ D + 1) * (n + 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (D + c ^ 2) := by
      apply Nat.pow_le_pow_right two_pos
      rw [pow_add]
      calc (2 ^ D + 1) * (n + 3) ≤ (2 * 2 ^ D) * (g + 4) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ D * (2 * (g + 4)) := by ring
        _ ≤ 2 ^ D * 2 ^ c ^ 2 := Nat.mul_le_mul_left _ norm_inv_two_complex_le_one

private theorem linear_times_size_leq_exp_bound (g n : ℕ) (hn : n ≤ g + 1) : n * (size (depth g) + 1) ≤ 2 ^ size_bound_transcendence_degree_height_bounds g := by
  have h := size_depth_pow_leq_bound g n hn
  generalize size (depth g) = s at h ⊢
  generalize size_bound_transcendence_degree_height_bounds g = β at h ⊢
  have h1 : n ≤ (s + 2) ^ n := (nat_lt_two_pow_depth_size_tower_bounds n).le.trans (Nat.pow_le_pow_left (by omega) n)
  have h2 : s + 1 ≤ (s + 2) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  calc n * (s + 1) ≤ (s + 2) ^ n * (s + 2) ^ 3 := Nat.mul_le_mul h1 h2
    _ = (s + 2) ^ (n + 3) := (pow_add _ _ _).symm
    _ ≤ β := h
    _ ≤ 2 ^ β := (nat_lt_two_pow_depth_size_tower_bounds β).le

private theorem iff_depth_size_tower_bounds {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} : MainHypothesis 2 b P ↔ bounded_height_number_field_structure b P :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure b P) :
    bounded_height_number_field_structure b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem size_bound_implies {σ K : Type} [CommRing K] {y : σ → K} {f : K} {b L : ℕ} (hb : b ≤ size L)
    (h : bounded_dependence_with_constant b y f) : field_extension_data 2 L y f :=
  let ⟨H, hH, hB, frame_derivative_formula⟩ := h
  ⟨H, hH, iff_depth_size_tower_bounds.2 (poly_degree_monotone_algebraic_independence_bounding hb hB), frame_derivative_formula⟩

private theorem germ_nonvanishing_implies_bound {F : Type} [Field F] (𝒢 : Germ F) {a L k : ℕ} (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L)
    (h : ¬ 𝒢.valuation_compatibility_state_machine_expansion a 2 L k) : bounded_algebraic_dependence (size (L + threshold_power a k)) (𝒢.z.val ∘ 𝒢.T) := by
  unfold Germ.valuation_compatibility_state_machine_expansion at h
  push_neg at h
  obtain ⟨H, hH, hS, frame_derivative_formula⟩ := h hs h_a_le_l le_rfl
  exact ⟨H, hH, iff_depth_size_tower_bounds.1 hS, frame_derivative_formula⟩

private theorem bound_of_one {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) : w.bound 1 = 1 := by
  have h : w.norm (((1 : ℕ+) : ℕ) : F) = 1 := by
    rw [PNat.one_coe, Nat.cast_one]
    have h0 : w.norm (1 : F) ≠ 0 := fun h0 => one_ne_zero ((main_hypotheses_bundle_main_approximation_theorem.val_norm_eq_zero_iff w 1).1 h0)
    have h1 := main_hypotheses_bundle_main_approximation_theorem.val_norm_mul w 1 1
    rw [mul_one] at h1
    exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  simp only [valuation_subring_data_reduced_basis_valuation.bound, h, inv_one, max_self]

private theorem ring_hom_preserves_one_discriminant_height_main {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 1 = 1 := by
  unfold pointed_stalk_hom.val
  rw [dif_pos z.A.one_mem]
  exact map_one z.φ

private theorem dual_basis_eval_eq (P : Pair) (u : Fin P.n → P.K) : wronskian_determinant_diophantine_approximation_framework_2_2 (fun i => P.shift_deriv i) u = P.determinant_ratio u := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2 Pair.determinant_ratio
  rw [← Matrix.det_transpose]
  rfl

private theorem log_height_solution_bound {F : Type} [Field F] [NumberField F] (P : Pair) (z : pointed_stalk_hom P.K F) (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight (z.val ∘ P.x) := by
  rw [logHeight₁_eq_logHeight]
  have h : ![z.val (P.x b), 1] = (z.val ∘ P.x) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, ring_hom_preserves_one_discriminant_height_main]
  rw [h]
  exact logHeight_comp_le _ _

def construct_germ (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (hD : constructible_set_conclusion_bundle.pair_orthogonality_condition P T)
    {F : Type} [Field F] (z : pointed_stalk_hom P.K F) (hloc : height_bound_framework_2.is_closed_under_inverse z) (fraction_surj : Subfield.closure (z.A : Set P.K) = ⊤)
    (hmem : ∀ b, P.x b ∈ z.A) : Germ F where
  K := P.K
  s := P.n
  T := P.x ∘ T
  basis := hT
  D i := P.shift_deriv i
  dual i j := by
    show P.shift_deriv i (P.x (T j)) = _
    rw [hD j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  fraction_ring_representation := fraction_surj
  mem i := hmem (T i)

end depth_size_tower_bounds

open depth_size_tower_bounds in
theorem conjecture_hypotheses_main : transcendence_degree_height_bounds.depth_size_tower_bounds := by
  intro _ hSR wronskian_vanishing_membership hCe factorization_eq e err h_option_equiv_eq g P T h_extra_55 theta_in_nonunits h_dual_derivations F _ _ y hy
  obtain ⟨z, h_z_in_analytic, hzx, hloc, fraction_surj⟩ := factorization_eq P.K F (Fin (P.M + 1)) P.x y P.adjoin_eq_top_4 hy
  let 𝒢 := construct_germ P T h_extra_55.1 h_dual_derivations z hloc fraction_surj h_z_in_analytic
  have complex_sign_to_zmod2 : 𝒢.z.val ∘ 𝒢.T = y ∘ T := funext fun i => congrFun hzx (T i)
  have hn : P.n ≤ g + 1 := h_extra_55.2.1
  have h_g_d_bound := depth_lower_bound_depth_size_tower_bounds g
  have hdc_2 : depth g ≤ fiber_card g := (Nat.le_add_right _ _).trans (depth_plus_ackermann_leq_bound g)
  by_cases valuation_compat_expansion : 𝒢.valuation_compatibility_state_machine_expansion (g + 1) 2 (depth g) 3
  swap
  · left
    obtain ⟨H, hH, hB, frame_derivative_formula⟩ := germ_nonvanishing_implies_bound 𝒢 hn h_g_d_bound valuation_compat_expansion
    refine ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding ?_ hB, complex_sign_to_zmod2 ▸ frame_derivative_formula⟩
    exact (size_monotone_inductive_step_arithmetic ((depth_plus_ackermann_leq_bound g).trans (Nat.le_succ _))).trans (Nat.le_add_left _ _)
  by_cases r_nonneg : 𝒢.valuation_compatibility_state_machine_expansion (fiber_card g) 2 (fiber_card g) 0
  swap
  · left
    obtain ⟨H, hH, hB, frame_derivative_formula⟩ := germ_nonvanishing_implies_bound 𝒢 (hn.trans (h_g_d_bound.trans hdc_2)) le_rfl r_nonneg
    exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding (Nat.le_add_left _ _) hB, complex_sign_to_zmod2 ▸ frame_derivative_formula⟩
  obtain ⟨hfin, hcard⟩ := hCe P.K (Fin P.n) (size (depth g)) (P.x ∘ T) theta_in_nonunits.2.1
  rw [Fintype.card_fin] at hcard
  have h_antidiag_card_bound := hcard.trans (Nat.pow_le_pow_right two_pos (size_depth_pow_leq_bound g P.n hn))
  have hreg : ∀ f, bounded_dependence_with_constant (size (depth g)) (P.x ∘ T) f → 𝒢.is_wth_power_form 2 (depth g) f := fun f hf =>
    hSR F (Fin (P.M + 1)) 𝒢 (g + 1) 2 (depth g) P.x valuation_compat_expansion
      (fun b => ⟨h_z_in_analytic b, size_bound_implies (g_leq_size_of_depth g) (theta_in_nonunits.2.2.1 b)⟩) P.adjoin_eq_top_4 f
      (size_bound_implies le_rfl hf)
  rcases h_option_equiv_eq F 𝒢 (g + 1) (g + 1) (depth g) (size_bound_transcendence_degree_height_bounds g) hfin.toFinset hn valuation_compat_expansion (exp_depth_plus_ackermann_leq_bound g)
    (by have h := Set.ncard_eq_toFinset_card _ hfin; rw [h] at h_antidiag_card_bound; exact h_antidiag_card_bound)
    (fun u hu => hreg u ((Set.Finite.mem_toFinset hfin).1 hu)) with h_poly_comb_prop | h_extra_hypothesis_7
  · left
    obtain ⟨H, hH, hB, frame_derivative_formula⟩ := h_poly_comb_prop
    exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding (Nat.le_add_right _ _) hB, complex_sign_to_zmod2 ▸ frame_derivative_formula⟩
  right
  refine ⟨z, hzx, ⟨fun f hf => (hreg f hf).1, ?_, ?_⟩⟩
  · intro A B hAB hO w hw
    have hAs : A ⊆ {f | bounded_dependence_with_constant (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inl hx)
    have hBs : B ⊆ {f | bounded_dependence_with_constant (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inr hx)
    letI := (hfin.subset hAs).fintype
    letI := (hfin.subset hBs).fintype
    have hermitian_matrix_eq : Fintype.card A ≤ 2 ^ size_bound_transcendence_degree_height_bounds g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hAs hfin).trans h_antidiag_card_bound
    have h_nonvanishing_14 : Fintype.card B ≤ 2 ^ size_bound_transcendence_degree_height_bounds g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hBs hfin).trans h_antidiag_card_bound
    have fiber_count_indexed : Fintype.card A + Fintype.card B ≤ fiber_card g := by
      have : fiber_card g = 2 ^ size_bound_transcendence_degree_height_bounds g + 2 ^ size_bound_transcendence_degree_height_bounds g := by rw [fiber_card, pow_succ]; ring
      omega
    have h_valuation_cond_7 : ∀ x, bounded_dependence_with_constant (size (depth g)) (P.x ∘ T) x → 𝒢.is_wth_power_form 2 (fiber_card g) x := fun x hx =>
      ⟨(hreg x hx).1, size_bound_implies (size_monotone_inductive_step_arithmetic hdc_2) hx⟩
    obtain ⟨j, -, hj⟩ := wronskian_vanishing_membership F A B 𝒢 (fiber_card g) (fiber_card g) (fun x => (x : P.K)) (fun x => (x : P.K)) r_nonneg fiber_count_indexed
      (fun i => h_valuation_cond_7 i.1 (hAs i.2)) (fun j => h_valuation_cond_7 j.1 (hBs j.2))
      (fun O h_pair_6 => let ⟨b, hb, h1⟩ := hO O h_pair_6; ⟨⟨b, hb⟩, h1⟩) w 1
      (fun i => (hw i.1 i.2).trans (bound_of_one w).ge)
    exact ⟨j.1, j.2, hj⟩
  · intro N' ℓ hℓ hw
    have hF := h_extra_hypothesis_7 N' ℓ hℓ fun w => by
      obtain ⟨u, ⟨hu, left_kernel_of_one_minus_eps⟩, hle⟩ := hw w
      have hJ' : wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u = P.determinant_ratio u := dual_basis_eval_eq P u
      refine ⟨u, fun i => Finset.mem_coe.2 ((Set.Finite.mem_toFinset hfin).2 (hu i)), ?_, ?_⟩
      · rw [hJ']; exact left_kernel_of_one_minus_eps
      · rw [hJ']; exact hle
    have key : (1 / 2 ^ size_bound_transcendence_degree_height_bounds g : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
        1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
      show (1 / 2 ^ size_bound_transcendence_degree_height_bounds g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ _
      have h_alg_indep_apply : 0 ≤ logHeight (z.val ∘ P.x) := logHeight_nonneg _
      have hsum : ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ P.n * logHeight (z.val ∘ P.x) := by
        calc _ ≤ ∑ _i : Fin P.n, logHeight (z.val ∘ P.x) := Finset.sum_le_sum fun i _ => log_height_solution_bound P z (T i)
          _ = P.n * logHeight (z.val ∘ P.x) := by simp
      have hnb : (P.n : ℝ) * ((size (depth g) : ℝ) + 1) ≤ 2 ^ size_bound_transcendence_degree_height_bounds g := by
        have h := Nat.cast_le (α := ℝ) |>.2 (linear_times_size_leq_exp_bound g P.n hn)
        rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
      have h2 : (0 : ℝ) < 2 ^ size_bound_transcendence_degree_height_bounds g := by positivity
      have hs1 : (0 : ℝ) < (size (depth g) : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) (size (depth g))
        linarith
      calc (1 / 2 ^ size_bound_transcendence_degree_height_bounds g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i)))
          ≤ 1 / 2 ^ size_bound_transcendence_degree_height_bounds g * (P.n * logHeight (z.val ∘ P.x)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ h2 hs1]
          calc (P.n : ℝ) * logHeight (z.val ∘ P.x) * ((size (depth g) : ℝ) + 1)
              = logHeight (z.val ∘ P.x) * ((P.n : ℝ) * ((size (depth g) : ℝ) + 1)) := by ring
            _ ≤ logHeight (z.val ∘ P.x) * 2 ^ size_bound_transcendence_degree_height_bounds g := mul_le_mul_of_nonneg_left hnb h_alg_indep_apply
    exact hF.trans (add_le_add (add_le_add key le_rfl) le_rfl)

end bounded_height_framework.transcendence_degree_height_bounds
