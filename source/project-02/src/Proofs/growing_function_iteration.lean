module
public import Proofs.valuation_height_bound
public import Proofs.nonarchimedean_root_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Finset MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace growing_function_iteration_bounds

section Bounds
variable {G G' : ℕ → ℕ}

theorem grow_gt_id (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (grow_gt_id hG _).le

theorem iterate_growth_bound_growing_function_iteration_bounds (hG : good_function_structure_probabilistic_independence_bounds G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := grow_gt_id hG (G^[n] b)
    omega

theorem iterate_bound_under_domination (left_kernel_of_one_minus_eps : level_relation 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 g (by have := iterate_growth_bound_growing_function_iteration_bounds left_kernel_of_one_minus_eps.1 g 99; omega)
  have h3 : iterated_99_composition G g ≤ G' g := by simpa using left_kernel_of_one_minus_eps.2 g
  exact h2.trans h3

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨total_coeff_degree, hsum⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  exact ⟨H, hH, ⟨total_coeff_degree.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩

theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_rational_expression g w x) (hg : g ≤ g') : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, h0, he⟩

theorem iterate_product_bound_growing_function_iteration_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {g n D m : ℕ} (hn : n ≤ G g) (hD : D ≤ G g) (hm : m ≤ g) :
    n * (D + 1) ^ m + 1 ≤ G (G g) := by
  have hg : g ≤ G g := (grow_gt_id hG g).le
  have hpos : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc n * (D + 1) ^ m + 1 ≤ G g * (G g + 1) ^ g + 1 := by
        gcongr
        omega
    _ ≤ (G g + 1) ^ (g + 1) := by rw [pow_succ]; nlinarith
    _ ≤ (G g + 2) ^ (G g + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G g) := hG.2 _

end Bounds

theorem support_card_bound_bivariate_root_height_bounds_3 {R ι : Type} [CommSemiring R] [Fintype ι]
    {P : MvPolynomial ι R} {D : ℕ} (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  calc P.support.card ≤ (Fintype.piFinset fun _ : ι => range (D + 1)).card := by
        refine card_le_card_of_injOn (fun d i => d i) (fun d hd => ?_) fun d _ d' _ iterated_deriv_eq => ?_
        · simp only [mem_coe, Fintype.mem_piFinset, mem_range]
          exact fun i => Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i (mem_coe.mp hd)).trans
            ((degreeOf_le_totalDegree P i).trans h))
        · exact DFunLike.ext d d' (congrFun iterated_deriv_eq)
    _ = (D + 1) ^ Fintype.card ι := by simp

section Relation
variable {K ι : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K}

open Classical in
def coefficients_finset (W : Polynomial (MvPolynomial ι κ)) : Finset K :=
  (range W.natDegree).biUnion fun k => (W.coeff k).support.image fun d => ((W.coeff k).coeff d : K)

theorem coeff_value_in_set {W : Polynomial (MvPolynomial ι κ)} {k : ℕ}
    {d : ι →₀ ℕ} (hk : k < W.natDegree) (hd : d ∈ (W.coeff k).support) :
    ((W.coeff k).coeff d : K) ∈ coefficients_finset W := by
  classical
  unfold coefficients_finset
  exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩

theorem coeff_set_surjective {W : Polynomial (MvPolynomial ι κ)} {a : K}
    (ha : a ∈ coefficients_finset W) :
    ∃ k < W.natDegree, ∃ d, ((W.coeff k).coeff d : K) = a := by
  classical
  unfold coefficients_finset at ha
  simp only [mem_biUnion, mem_range, mem_image] at ha
  obtain ⟨k, hk, d, -, rfl⟩ := ha
  exact ⟨k, hk, d, rfl⟩

theorem root_absolute_value_bound_field_extension_transfer {F : Type} [Field F] {y : ι → K} {ρ : K}
    {W : Polynomial (MvPolynomial ι κ)} (hW : W.Monic)
    (hρ : W.eval₂ (aeval y).toRingHom ρ = 0) (z : bounded_height_framework.V.pointed_stalk_hom K F)
    (hSA : ∀ a ∈ coefficients_finset W, a ∈ z.A) (hy : ∀ i, y i ∈ z.A) (h_rho_eval_nonzero : ρ ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ ν : ℝ} {D : ℕ} (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hD : ∀ k, (W.coeff k).totalDegree ≤ D)
    (w_in_s : ∀ a ∈ coefficients_finset W, w (z.val a) ≤ ν) (hwy : ∀ i, w (z.val (y i)) ≤ μ) :
    w (z.val ρ) ≤ ((∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 : ℕ) : ℝ) * (ν * μ ^ D) ∧
      (IsNonarchimedean w → w (z.val ρ) ≤ ν * μ ^ D) := by
  classical
  set n := W.natDegree
  have complex_sign_to_zmod2 : ∀ (x : K) (hx : x ∈ z.A), z.val x = z.φ ⟨x, hx⟩ := fun x hx => by
    simp [bounded_height_framework.V.pointed_stalk_hom.val, hx]
  have hermitian_matrix_eq : ∀ k d, ((W.coeff k).coeff d : K) ∈ z.A := by
    intro k d
    by_cases hd : d ∈ (W.coeff k).support
    · rcases lt_or_ge k n with hk | hk
      · exact hSA _ (coeff_value_in_set hk hd)
      rcases hk.eq_or_lt with h | h
      · rw [← h, hW.coeff_natDegree, coeff_one]
        split_ifs
        exacts [z.A.one_mem, z.A.zero_mem]
      · rw [W.coeff_eq_zero_of_natDegree_lt h]
        simp [z.A.zero_mem]
    · rw [notMem_support_iff.mp hd]
      exact z.A.zero_mem
  have hB : 1 ≤ ν * μ ^ D := one_le_mul_of_one_le_of_one_le hν (one_le_pow₀ hμ)
  have H_product_rule : ∀ k, ∀ d ∈ (W.coeff k).support,
      w (∏ i ∈ d.support, z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ μ ^ D := by
    intro k d hd
    rw [map_prod w]
    calc ∏ i ∈ d.support, w (z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ∏ i ∈ d.support, μ ^ d i := by
          refine Finset.prod_le_prod₀ (fun i _ => w.nonneg _) fun i _ => ?_
          rw [map_pow, w.map_pow, ← complex_sign_to_zmod2]
          exact pow_le_pow_left₀ (w.nonneg _) (hwy i) _
      _ = μ ^ (∑ i ∈ d.support, d i) := prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ D := pow_le_pow_right₀ hμ ((le_totalDegree hd).trans (hD k))
  have log_height_bound : ∀ k < n, ∀ d ∈ (W.coeff k).support,
      w (z.φ ((⟨_, hermitian_matrix_eq k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ν * μ ^ D := by
    intro k hk d hd
    rw [map_mul, w.map_mul, map_prod, ← complex_sign_to_zmod2]
    exact mul_le_mul (w_in_s _ (coeff_value_in_set hk hd)) (H_product_rule k d hd) (w.nonneg _) (by linarith)
  let b : ℕ → z.A := fun k => ∑ d ∈ (W.coeff k).support,
    (⟨_, hermitian_matrix_eq k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i
  have hb : ∀ k, (b k : K) = aeval y (W.coeff k) := by
    intro k
    rw [aeval_def, eval₂_eq]
    push_cast [b]
    rfl
  have hbw : ∀ k < n, w (z.φ (b k)) ≤ (W.coeff k).support.card * (ν * μ ^ D) := by
    intro k hk
    rw [map_sum]
    refine (w.sum_le _ _).trans ((sum_le_sum fun d hd => log_height_bound k hk d hd).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have h_root_eq_zero : ρ ^ n + ∑ k ∈ range n, aeval y (W.coeff k) * ρ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, hW.coeff_natDegree, map_one, one_mul,
      add_comm] at hρ
    exact hρ
  have matrix_poly_eq_zero : (⟨ρ, h_rho_eval_nonzero⟩ : z.A) ^ n + ∑ k ∈ range n, b k * (⟨ρ, h_rho_eval_nonzero⟩ : z.A) ^ k = 0 := by
    apply Subtype.val_injective
    push_cast
    rw [← h_root_eq_zero]
    simp only [hb]
  have h_sum_eval_zero_2 : z.val ρ ^ n + ∑ k ∈ range n, z.φ (b k) * z.val ρ ^ k = 0 := by
    rw [complex_sign_to_zmod2 ρ h_rho_eval_nonzero]
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg z.φ matrix_poly_eq_zero
  have hs : (0 : ℝ) ≤ ∑ k ∈ range n, ((W.coeff k).support.card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(bounded_height_framework.V.derivation_logarithmic_matrix.root_absolute_value_bound_derivation_logarithmic_matrix w n _ _ h_sum_eval_zero_2).trans (max_le ?_ ?_), fun hw =>
    bounded_height_framework.V.derivation_logarithmic_matrix.root_absolute_value_bound_nonarchimedean w hw n _ _ hB (fun k hk => ?_) h_sum_eval_zero_2⟩
  · push_cast
    nlinarith
  · push_cast
    rw [add_mul, one_mul, sum_mul]
    have := sum_le_sum fun k hk => hbw k (mem_range.mp hk)
    linarith
  · rw [map_sum]
    exact bounded_height_framework.V.derivation_logarithmic_matrix.nonarchimedean_sum_bound_height_bounds_finite_places hw _ _ (by linarith)
      (log_height_bound k (mem_range.mp hk))

end Relation

end growing_function_iteration_bounds

open growing_function_iteration_bounds in
theorem main_result_148 : growing_function_iteration_bounds := by
  classical
  intro G G' left_kernel_of_one_minus_eps hT E g γ ι _ _ c y f hc hy hf hO F _ z hz w μ ν hμ hν hwy hwc
  have hG := left_kernel_of_one_minus_eps.1
  have h_closed_bound : has_nat_size.entropy_admissibility G := hT.1
  have hg1 : G g ≤ G' g := by simpa using iterate_bound_under_domination left_kernel_of_one_minus_eps g (n := 1) (by norm_num)
  have hg0 : g ≤ G' g := (grow_gt_id hG g).le.trans hg1
  have hg2 : G (G g) ≤ G' g := by simpa using iterate_bound_under_domination left_kernel_of_one_minus_eps g (n := 2) (by norm_num)
  set A := Algebra.adjoin (gen c) (Set.range y) with hA
  have hmem : f ∈ (⨅ V : {V : ValuationSubring E.K // (A : Set E.K) ⊆ V.toSubring}, V.1.toSubring) := by
    refine Subring.mem_iInf.2 fun V => ?_
    refine hO V.1 (fun a ha => V.2 ?_) fun i => V.2 (Algebra.subset_adjoin ⟨i, rfl⟩)
    exact A.algebraMap_mem (⟨a, ha⟩ : gen c)
  rw [iInf_valuationSubring_superset] at hmem
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsIntegral (Subring.closure (A : Set E.K)) f := (mem_integralClosure_iff _ _).1 hmem
  have hint : IsIntegral A f := by
    have hle : Subring.closure (A : Set E.K) ≤ A.toSubring := Subring.closure_le.2 fun x hx => hx
    exact IsIntegral.map_of_comp_eq (Subring.inclusion hle) (RingHom.id E.K) (by ext; rfl) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨W, hW, total_coeff_degree, hcoeff, h_sign_zmod2⟩ := h_closed_bound.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y f hc hy hf hint
  have h_g_dominates : g ≤ G g := (grow_gt_id hG g).le
  have power_series_homogenized_eval : E.good_tuple_structure_truncated_gauge_approximation (G g) c := ⟨hc.1.trans h_g_dominates, hc.2.1.trans h_g_dominates, fun l => evaluation_divisibility_monotone (hc.2.2 l) h_g_dominates⟩
  have h_bounded_dep_mem : ∀ x, bounded_dependence_with_constant (G' g) E.y x → x ∈ z.A := fun x hx => (hz x hx).1
  have hSA : ∀ a ∈ coefficients_finset W, a ∈ z.A := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := coeff_set_surjective ha
    exact h_bounded_dep_mem _ (evaluation_divisibility_monotone ((hcoeff k).2 d) hg1)
  have w_in_s : ∀ a ∈ coefficients_finset W, w (z.val a) ≤ ν := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := coeff_set_surjective ha
    exact hwc _ (approx_monotone_in_bound_v2 (h_closed_bound.2.2.2.2.1 E (G g) γ c _ power_series_homogenized_eval ((hcoeff k).2 d) ((W.coeff k).coeff d).2) hg2)
      (h_bounded_dep_mem _ (evaluation_divisibility_monotone ((hcoeff k).2 d) hg1))
  have hyA : ∀ i, y i ∈ z.A := fun i => h_bounded_dep_mem _ (evaluation_divisibility_monotone (hy.2.2 i) hg0)
  have hfA : f ∈ z.A := h_bounded_dep_mem _ (evaluation_divisibility_monotone hf hg0)
  obtain ⟨h1, h2⟩ := root_absolute_value_bound_field_extension_transfer hW h_sign_zmod2 z hSA hyA hfA w hμ hν (fun k => (hcoeff k).1) w_in_s hwy
  have h_upper_bound : ∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 ≤ G' g := by
    refine le_trans ?_ ((iterate_product_bound_growing_function_iteration_bounds hG total_coeff_degree le_rfl hy.2.1).trans hg2)
    gcongr
    refine (sum_le_sum fun k _ => support_card_bound_bivariate_root_height_bounds_3 (hcoeff k).1).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  have house_pow_le_pow_house : μ ^ G g ≤ μ ^ G' g := pow_le_pow_right₀ hμ hg1
  have h_nonneg_7 : 0 ≤ ν := by linarith
  have hB : 0 ≤ ν * μ ^ G g := mul_nonneg h_nonneg_7 (pow_nonneg (by linarith) _)
  refine ⟨h1.trans (le_trans (mul_le_mul (Nat.cast_le.2 h_upper_bound) (mul_le_mul_of_nonneg_left house_pow_le_pow_house h_nonneg_7) hB
    (Nat.cast_nonneg _)) (le_of_eq (by ring))), fun hw => (h2 hw).trans (mul_le_mul_of_nonneg_left house_pow_le_pow_house h_nonneg_7)⟩

end valuation_height_bounds_3.derivation_height_main
