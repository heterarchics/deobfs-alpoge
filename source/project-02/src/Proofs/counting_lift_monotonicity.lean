module
public import Proofs.height_bound_auxiliary

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g')
    (hp : bounded_height_number_field_structure g p) :
    bounded_height_number_field_structure g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private lemma approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, kernel_nonzero, he⟩ := hx
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, kernel_nonzero, he⟩

private lemma pair_degree_monotone {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ}
    {f : Fin N → P.K} (h : g ≤ g') (hf : good_index_and_degree_bound g P T m k f) : good_index_and_degree_bound g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hs, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => eval_vanishes_monotone h (halg b),
    fun j => poly_degree_monotone_algebraic_independence_bounding h (hg j)⟩, hs.trans h,
    fun i => approx_monotone_in_bound_v2 h (hq i)⟩

private lemma monotone_in_g_without_type {g g' : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (h : g ≤ g')
    (hf : gaussian_space_structure g P m k f) : gaussian_space_structure g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => approx_monotone_in_bound_v2 h (hu l), hfr⟩

private lemma nat_bound_b_plus_two_sq_le_pow (b : ℕ) : b + 2 * (b + 1) ^ 2 ≤ (b + 2) ^ (b + 2) := by
  rcases b with _ | b
  · norm_num
  · have h3 : (b + 1 + 2) ^ 3 ≤ (b + 1 + 2) ^ (b + 1 + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    refine le_trans ?_ h3
    ring_nf
    nlinarith

private lemma pair_eval_zero_when_unit {P : Pair} (hP : ∃ j, P.g j = 1) {F : Type} [Field F]
    [NumberField F]
    (y : Fin (P.M + 1) → F) : P.height_from_valuations y = 0 := by
  obtain ⟨j, hj⟩ := hP
  have total_coeff_degree : P.deg j = 0 := by
    have h1 := P.homogeneous j
    rw [hj] at h1
    exact h1.inj_right (isHomogeneous_one _ _) one_ne_zero
  unfold Pair.height_from_valuations
  refine div_eq_zero_iff.2 (Or.inl (finsum_eq_zero_of_forall_eq_zero fun v => ?_))
  have : IsEmpty (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine ⟨fun frame_derivative_formula => ?_⟩
    obtain ⟨b, hb⟩ := frame_derivative_formula j
    rw [hj, total_coeff_degree] at hb
    simp at hb
  exact finsum_of_isEmpty _

theorem lift_product_to_zero_form_height_bound_counting_lift_2 : derivation_wronskian_height := by
  intro hreg G G' hGG' hL g P T m f h_witness_117 hR hind F _ _ y hy
  obtain ⟨⟨hmono, house_pow_le_pow_house⟩, is_match_at⟩ := hGG'
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ b, b + 2 * (b + 1) ^ 2 ≤ G b := fun b => (nat_bound_b_plus_two_sq_le_pow b).trans (house_pow_le_pow_house b)
  have fiber_product_construction : id ≤ G := fun b => le_trans (Nat.le_add_right _ _) (log_height_upper_bound_height_bounds_and_monotonicity b)
  have h_iso : ∀ b, G (G b) ≤ G' b := fun b =>
    le_trans (Function.monotone_iterate_of_id_le fiber_product_construction (show 2 ≤ 99 by norm_num) b) (is_match_at b)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) h_witness_117.1.1
  have hg' : ∀ d, g + 2 * (P.M + 1) ^ 2 + d ≤ G (g + d) := fun d => by
    have : (P.M + 1) ^ 2 ≤ (g + d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have := log_height_upper_bound_height_bounds_and_monotonicity (g + d)
    omega
  have h_extra_hypothesis_7 := monotone_in_g_without_type (show 2 * (P.M + 1) ^ 2 ≤ g + 2 * (P.M + 1) ^ 2 by omega)
    (hreg P m 0 _ f hR)
  have h_alg_closure_result := pair_degree_monotone (show g ≤ g + 2 * (P.M + 1) ^ 2 by omega) h_witness_117
  rcases hL _ P T m f h_alg_closure_result h_extra_hypothesis_7 hind F y hy with hE | hH
  · exact Or.inl (eval_vanishes_monotone (le_trans (hmono (by simpa using hg' 0)) (h_iso g)) hE)
  · right
    beta_reduce at hH ⊢
    rw [pair_eval_zero_when_unit hR.1] at hH
    rw [pair_eval_zero_when_unit hR.1]
    have l_pos : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have hc : (G (g + 2 * (P.M + 1) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast (hmono (hg' _)).trans (h_iso _)
    simp only [Nat.cast_zero, mul_zero, zero_add] at hH ⊢
    exact hH.trans (mul_le_mul_of_nonneg_right hc (by linarith))

end bounded_height_framework.height_bound_counting_lift
