module
public import Proofs.field_extension_transfer
public import Proofs.nonarchimedean_root_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open Finset MvPolynomial

section Relation
variable {K ι : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K}

open Classical in
private def coefficients_finset (W : Polynomial (MvPolynomial ι κ)) : Finset K :=
  (range W.natDegree).biUnion fun k => (W.coeff k).support.image fun d => ((W.coeff k).coeff d : K)

private theorem coeff_in_coeff_set {W : Polynomial (MvPolynomial ι κ)} {k : ℕ}
    {d : ι →₀ ℕ} (hk : k < W.natDegree) (hd : d ∈ (W.coeff k).support) :
    ((W.coeff k).coeff d : K) ∈ coefficients_finset W := by
  classical
  unfold coefficients_finset
  exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩

private theorem coeff_set_surjective {W : Polynomial (MvPolynomial ι κ)} {a : K}
    (ha : a ∈ coefficients_finset W) :
    ∃ k < W.natDegree, ∃ d, ((W.coeff k).coeff d : K) = a := by
  classical
  unfold coefficients_finset at ha
  simp only [mem_biUnion, mem_range, mem_image] at ha
  obtain ⟨k, hk, d, -, rfl⟩ := ha
  exact ⟨k, hk, d, rfl⟩

private theorem coeff_set_card_bound (W : Polynomial (MvPolynomial ι κ)) :
    (coefficients_finset W).card ≤ ∑ k ∈ range W.natDegree, (W.coeff k).support.card := by
  classical
  unfold coefficients_finset
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

private theorem root_absolute_value_bound_field_extension_transfer {F : Type} [Field F] {y : ι → K} {ρ : K}
    {W : Polynomial (MvPolynomial ι κ)} (hW : W.Monic)
    (hρ : W.eval₂ (aeval y).toRingHom ρ = 0) (z : bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2 K F)
    (hSA : ∀ a ∈ coefficients_finset W, a ∈ z.A) (hy : ∀ i, y i ∈ z.A) (h_rho_eval_nonzero : ρ ∈ z.A)
    (w : AbsoluteValue F ℝ) (μ : ℝ) (hμ : 1 ≤ μ)
    (w_in_s : ∀ a ∈ coefficients_finset W, w (z.val a) ≤ μ) (hwy : ∀ i, w (z.val (y i)) ≤ 1) :
    w (z.val ρ) ≤ ((∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 : ℕ) : ℝ) * μ ∧
      (IsNonarchimedean w → w (z.val ρ) ≤ μ) := by
  classical
  set n := W.natDegree
  have complex_sign_to_zmod2 : ∀ (x : K) (hx : x ∈ z.A), z.val x = z.φ ⟨x, hx⟩ := fun x hx => by
    simp [bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2.val, hx]
  have hermitian_matrix_eq : ∀ k d, ((W.coeff k).coeff d : K) ∈ z.A := by
    intro k d
    by_cases hd : d ∈ (W.coeff k).support
    · rcases lt_or_ge k n with hk | hk
      · exact hSA _ (coeff_in_coeff_set hk hd)
      rcases hk.eq_or_lt with h | h
      · rw [← h, hW.coeff_natDegree, coeff_one]
        split_ifs
        exacts [z.A.one_mem, z.A.zero_mem]
      · rw [W.coeff_eq_zero_of_natDegree_lt h]
        simp [z.A.zero_mem]
    · rw [notMem_support_iff.mp hd]
      exact z.A.zero_mem
  have H_product_rule : ∀ d : ι →₀ ℕ, w (∏ i ∈ d.support, z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ 1 :=
    fun d => prod_induction _ (fun t => w t ≤ 1)
      (fun a b ha hb => by
        rw [w.map_mul]
        exact (mul_le_mul ha hb (w.nonneg _) zero_le_one).trans (mul_one 1).le)
      (by rw [w.map_one]) fun i _ => by
        rw [map_pow, w.map_pow, ← complex_sign_to_zmod2]
        exact pow_le_one₀ (w.nonneg _) (hwy i)
  have log_height_bound : ∀ k < n, ∀ d ∈ (W.coeff k).support,
      w (z.φ ((⟨_, hermitian_matrix_eq k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i)) ≤ μ := by
    intro k hk d hd
    rw [map_mul, w.map_mul, map_prod, ← complex_sign_to_zmod2]
    exact (mul_le_mul (w_in_s _ (coeff_in_coeff_set hk hd)) (H_product_rule d) (w.nonneg _)
      (by linarith)).trans (mul_one μ).le
  let b : ℕ → z.A := fun k => ∑ d ∈ (W.coeff k).support,
    (⟨_, hermitian_matrix_eq k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i
  have hb : ∀ k, (b k : K) = aeval y (W.coeff k) := by
    intro k
    rw [aeval_def, eval₂_eq]
    push_cast [b]
    rfl
  have hbw : ∀ k < n, w (z.φ (b k)) ≤ (W.coeff k).support.card * μ := by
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
  have h_sum_eval_zero : z.val ρ ^ n + ∑ k ∈ range n, z.φ (b k) * z.val ρ ^ k = 0 := by
    rw [complex_sign_to_zmod2 ρ h_rho_eval_nonzero]
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg z.φ matrix_poly_eq_zero
  refine ⟨(bounded_height_framework.V.derivation_logarithmic_matrix.root_absolute_value_bound_derivation_logarithmic_matrix w n _ _ h_sum_eval_zero).trans (max_le ?_ ?_), fun hw =>
    bounded_height_framework.V.derivation_logarithmic_matrix.nonarchimedean_root_bound_derivation_logarithmic_matrix w hw n _ _ hμ (fun k hk => ?_) h_sum_eval_zero⟩
  · push_cast
    nlinarith [sum_nonneg fun k (_ : k ∈ range n) =>
      Nat.cast_nonneg (α := ℝ) (W.coeff k).support.card]
  · push_cast
    rw [add_mul, one_mul, sum_mul]
    nlinarith [sum_le_sum fun k hk => hbw k (mem_range.mp hk)]
  · rw [map_sum]
    exact bounded_height_framework.V.derivation_logarithmic_matrix.nonarchimedean_abs_sum_le_max hw _ _ (by linarith)
      (log_height_bound k (mem_range.mp hk))

end Relation

private theorem support_card_bound_bivariate_root_height_bounds_3 {R ι : Type} [CommSemiring R] [Fintype ι]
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

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨total_coeff_degree, hsum⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  exact ⟨H, hH, ⟨total_coeff_degree.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩

private theorem growth_dominates_identity {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : id ≤ G := fun b =>
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem lift_composition_bound_field_extension_transfer_2 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) :
    G (G b) ≤ G' b :=
  calc G (G b) = G^[2] b := rfl
    _ ≤ G^[97] (G^[2] b) := Function.id_le_iterate_of_id_le (growth_dominates_identity hG.1) 97 _
    _ = G^[99] b := (Function.iterate_add_apply G 97 2 b).symm
    _ ≤ G' b := hG.2 b

private theorem lift_polynomial_bound {G G' : ℕ → ℕ} (hG : Lift G G') {g n D m : ℕ} (hn : n ≤ G g)
    (hD : D ≤ G g) (hm : m ≤ g) : n * (D + 1) ^ m + 1 ≤ G' g := by
  have hg : g ≤ G g := growth_dominates_identity hG.1 g
  have hpos : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc n * (D + 1) ^ m + 1 ≤ G g * (G g + 1) ^ g + 1 := by
        gcongr
        omega
    _ ≤ (G g + 1) ^ (g + 1) := by rw [pow_succ]; nlinarith
    _ ≤ (G g + 2) ^ (G g + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G g) := hG.1.2 _
    _ ≤ G' g := lift_composition_bound_field_extension_transfer_2 hG g

theorem field_prop_lift_preserves_integral_bound : valuation_ring_hom_properties_2 := by
  classical
  intro G G' hG hL E g γ ι _ _ c y ρ hc hy hρ hint
  obtain ⟨W, hW, total_coeff_degree, hcoeff, squared_norm_bound_2⟩ := hL.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y ρ hc hy hρ hint
  have h_upper_bound : ∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 ≤ G' g := by
    refine le_trans ?_ (lift_polynomial_bound hG total_coeff_degree le_rfl hy.2.1)
    gcongr
    refine (sum_le_sum fun k _ => support_card_bound_bivariate_root_height_bounds_3 (hcoeff k).1).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  have hGG' : G g ≤ G' g := (growth_dominates_identity hG.1 _).trans (lift_composition_bound_field_extension_transfer_2 hG g)
  refine ⟨coefficients_finset W, ⟨(coeff_set_card_bound W).trans (by omega),
    fun a ha => ?_⟩, fun a ha => ?_, fun F _ z hSA hyA h_rho_eval_nonzero w μ hμ w_in_s hwy => ?_⟩
  · obtain ⟨k, -, d, rfl⟩ := coeff_set_surjective ha
    exact monotone_in_degree_parameter_height_bound_implication_chain ((hcoeff k).2 d) hGG'
  · obtain ⟨k, -, d, rfl⟩ := coeff_set_surjective ha
    exact ((W.coeff k).coeff d).2
  obtain ⟨h, hna⟩ := root_absolute_value_bound_field_extension_transfer hW squared_norm_bound_2 z hSA hyA h_rho_eval_nonzero w μ hμ w_in_s hwy
  exact ⟨h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_upper_bound) (by linarith)), hna⟩

end bounded_height_framework.V.algebraic_independence_bounding.Field
