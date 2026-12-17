module
public import Proofs.ultrafilter_discriminant_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.weighted_family.implication_to_frame_existence
open NumberField Module diophantine_approximation_height_bounds Filter Height

theorem val_eq_phi_on_sub {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem valuation_one_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  rw [val_eq_phi_on_sub z (one_mem z.A)]
  exact map_one z.φ

theorem valuation_additive_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_phi_on_sub z (add_mem hx hy), val_eq_phi_on_sub z hx, val_eq_phi_on_sub z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem valuation_multiplicative_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_phi_on_sub z (mul_mem hx hy), val_eq_phi_on_sub z hx, val_eq_phi_on_sub z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem adjoin_full_implies_countable {K : Type} [Field K] [CharZero K] {M : ℕ} (x : Fin M → K)
    (h : IntermediateField.adjoin ℚ (Set.range x) = ⊤) : Countable K := by
  haveI : Countable (MvPolynomial (Fin M) ℚ) :=
    inferInstanceAs (Countable (AddMonoidAlgebra ℚ (Fin M →₀ ℕ)))
  have hs : Function.Surjective fun p : MvPolynomial (Fin M) ℚ × MvPolynomial (Fin M) ℚ =>
      MvPolynomial.aeval x p.1 / MvPolynomial.aeval x p.2 := by
    intro y
    have hy : y ∈ IntermediateField.adjoin ℚ (Set.range x) := h ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, rfl⟩ := hs
    exact ⟨(p, q), rfl⟩
  exact hs.countable

theorem log_height_one_eq_degree_times_height_valuation_torque_morphism_properties {F : Type} [Field F] [NumberField F] (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  have h : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  unfold ht
  field_simp

end bounded_height_framework.V.adelic_transcendence_setup.weighted_family.implication_to_frame_existence

namespace bounded_height_framework.V.adelic_transcendence_setup.weighted_family
open NumberField Module diophantine_approximation_height_bounds Filter Height implication_to_frame_existence

theorem frame_existence_from_six_hypotheses : implication_to_frame_existence := by
  classical
  intro h_applied_lemma_2 complex_sign_to_zmod2 log_height_rational_bound hypothesis_name hle hno d
  unfold height_upper_bound_property_diophantine_approximation_framework_2
  intro P B _ u hu det_ratio_eq ε hε
  by_contra hcon
  have key : ∀ (G : Finset P.K) (C : ℝ), ∃ (F : Type) (_ : Field F) (_ : NumberField F) (z : valuation_data_diophantine_approximation_framework_2 P.K F)
      (a : InfinitePlace F → B) (b : FinitePlace F → B), finrank ℚ F = d ∧ (∀ g ∈ G, g ∈ z.A) ∧
      ε * logHeight (fun k => z.val (P.x k)) + (Real.log |(discr F : ℝ)| + C) <
        height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β k => z.val (u β k)) a b := by
    intro G C
    by_contra h
    refine hcon ⟨G, fun d' hd' => ⟨C, fun F _ _ hF z hG _ a b => ?_⟩⟩
    rw [Set.mem_singleton_iff] at hd'
    exact not_lt.mp fun hlt => h ⟨F, _, _, z, a, b, hF.trans hd', hG, hlt⟩
  haveI := adjoin_full_implies_countable P.x P.adjoin_eq_top
  obtain ⟨e, he⟩ := exists_surjective_nat P.K
  choose F instF alg_points_inst z a b total_coeff_degree hG h_det_norm_lower_bound using fun i : ℕ => key ((Finset.range (i + 1)).image e) i
  have hd : 0 < d := by
    rw [← total_coeff_degree 0]
    exact Module.finrank_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmem : ∀ y, ∀ᶠ i in (U : Filter ℕ), y ∈ (z i).A := by
    intro y
    obtain ⟨k, rfl⟩ := he y
    exact ((eventually_ge_atTop k).mono fun i hi => hG i _
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))).filter_mono hU
  have hsub : ∀ S : Finset P.K, ∀ᶠ i in (U : Filter ℕ), ∀ g ∈ S, g ∈ (z i).A := fun S =>
    (eventually_all_finset S).2 fun g _ => hmem g
  let J : ℕ → ℝ := fun i => logHeight fun k => (z i).val (P.x k)
  have j_squared_eq_neg_one : ∀ i, 0 ≤ J i := fun i => logHeight_nonneg _
  have hcs : ∀ i, ∑ k, ht ((z i).val (P.x k)) ≤ ((P.M : ℝ) + 1) * (J i / d) := by
    intro i
    have h0 : (fun k => (z i).val (P.x k)) 0 = 1 := by
      simp only [P.x_zero]
      exact valuation_one_height_bound_algebraic_independence _
    calc ∑ k, ht ((z i).val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), J i / d := Finset.sum_le_sum fun k _ => by
          unfold ht
          rw [total_coeff_degree i]
          gcongr
          exact hypothesis_name (F i) P.M (fun k => (z i).val (P.x k)) h0 k
      _ = ((P.M : ℝ) + 1) * (J i / d) := by simp
  have r_exists : ∀ y : P.K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in (U : Filter ℕ), ht ((z i).val y) ≤ C * (1 + ((P.M : ℝ) + 1) * (J i / d)) := by
    intro y
    obtain ⟨G, C, hC, galois_equivariance⟩ := log_height_rational_bound P.K (Fin (P.M + 1)) P.x {y} (by
      intro f _
      rw [P.adjoin_eq_top]
      exact IntermediateField.mem_top)
    refine ⟨C, hC, (hsub G).mono fun i hi => ?_⟩
    exact (galois_equivariance (F i) (z i) hi y (Finset.mem_singleton_self y)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hcs i]) hC)
  have hD : ∀ i, 0 ≤ Real.log |(discr (F i) : ℝ)| := fun i =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero (F i)))
  obtain ⟨G, C, hC, galois_equivariance⟩ := log_height_rational_bound P.K (Fin (P.M + 1)) P.x (Finset.univ.image fun β => P.determinant_ratio (u β)) (by
    intro f _
    rw [P.adjoin_eq_top]
    exact IntermediateField.mem_top)
  have ideal_restriction_norm_bound : ∀ᶠ i in (U : Filter ℕ),
      ((i : ℕ) : ℝ) < Fintype.card B * (C * d + C * ((P.M : ℝ) + 1) * J i) := by
    filter_upwards [hsub G] with i hi
    have bilinear_form_sub_left := hle (F i) B (Fin P.n) (fun β => (z i).val (P.determinant_ratio (u β)))
      (fun β k => (z i).val (u β k)) (a i) (b i)
    have hb : ∀ β, logHeight₁ ((z i).val (P.determinant_ratio (u β))) ≤
        d * (C * (1 + ((P.M : ℝ) + 1) * (J i / d))) := by
      intro β
      rw [log_height_one_eq_degree_times_height_valuation_torque_morphism_properties, total_coeff_degree i]
      exact mul_le_mul_of_nonneg_left ((galois_equivariance (F i) (z i) hi _
        (Finset.mem_image_of_mem _ (Finset.mem_univ β))).trans
        (mul_le_mul_of_nonneg_left (by linarith [hcs i]) hC)) (Nat.cast_nonneg d)
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => hb β
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have e1 : (d : ℝ) * (C * (1 + ((P.M : ℝ) + 1) * (J i / d))) = C * d + C * ((P.M : ℝ) + 1) * J i := by
      field_simp
    rw [e1] at hsum
    have := h_det_norm_lower_bound i
    have t1_mul_eps_eq : 0 ≤ ε * J i := mul_nonneg hε.le (j_squared_eq_neg_one i)
    have := hD i
    linarith
  have left_kernel_of_one_minus_eps : Tendsto J (U : Filter ℕ) atTop := by
    rw [tendsto_atTop]
    intro R
    have hK : 0 ≤ (Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) := by positivity
    filter_upwards [ideal_restriction_norm_bound, (eventually_ge_atTop
      ⌈(Fintype.card B : ℝ) * (C * d) + ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R⌉₊).filter_mono hU]
      with i hi hi'
    have h1 : (Fintype.card B : ℝ) * (C * d) + ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R ≤ i :=
      (Nat.le_ceil _).trans (by exact_mod_cast hi')
    have h2 : ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R <
        ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * J i := by
      nlinarith [j_squared_eq_neg_one i]
    exact (lt_of_mul_lt_mul_left h2 (by positivity)).le
  obtain ⟨𝔸⟩ := h_applied_lemma_2 U J F left_kernel_of_one_minus_eps
  obtain ⟨-, -, -, -, hinj, -⟩ := complex_sign_to_zmod2 U J F 𝔸
  have hι : ∀ y : P.K, ∃ t : 𝔸.L, ∀ᶠ i in (U : Filter ℕ), 𝔸.val i t = (z i).val y := by
    intro y
    obtain ⟨C, hC, h_extend_poly_y⟩ := r_exists y
    refine 𝔸.complete (fun i => (z i).val y) (C * (1 + ((P.M : ℝ) + 1) / d)) ?_
    filter_upwards [h_extend_poly_y, left_kernel_of_one_minus_eps.eventually_ge_atTop 1] with i h1 h2
    calc ht ((z i).val y) ≤ C * (1 + ((P.M : ℝ) + 1) * (J i / d)) := h1
      _ ≤ C * (J i + ((P.M : ℝ) + 1) * (J i / d)) := by gcongr
      _ = C * (1 + ((P.M : ℝ) + 1) / d) * J i := by ring
  choose ring_hom_from_K h_coeff_eq using hι
  have h1 : ring_hom_from_K 1 = 1 := hinj _ _ (by
    filter_upwards [h_coeff_eq 1, 𝔸.val_one] with i h h'
    rw [h, h', valuation_one_height_bound_algebraic_independence])
  have hmul : ∀ y y', ring_hom_from_K (y * y') = ring_hom_from_K y * ring_hom_from_K y' := fun y y' => hinj _ _ (by
    filter_upwards [h_coeff_eq (y * y'), h_coeff_eq y, h_coeff_eq y', 𝔸.val_mul (ring_hom_from_K y) (ring_hom_from_K y'), hmem y, hmem y']
      with i h hy hy' hm my measurable_p_y
    rw [h, hm, hy, hy', valuation_multiplicative_height_bound_algebraic_independence _ my measurable_p_y])
  have bound_add_diophantine_approximation_bounds_7 : ∀ y y', ring_hom_from_K (y + y') = ring_hom_from_K y + ring_hom_from_K y' := fun y y' => hinj _ _ (by
    filter_upwards [h_coeff_eq (y + y'), h_coeff_eq y, h_coeff_eq y', 𝔸.val_add (ring_hom_from_K y) (ring_hom_from_K y'), hmem y, hmem y']
      with i h hy hy' hm my measurable_p_y
    rw [h, hm, hy, hy', valuation_additive_height_bound_algebraic_independence _ my measurable_p_y])
  have h0 : ring_hom_from_K 0 = 0 := by
    have h := bound_add_diophantine_approximation_bounds_7 0 0
    rw [add_zero] at h
    linear_combination -h
  let ι : P.K →+* 𝔸.L :=
    { toFun := ring_hom_from_K, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := bound_add_diophantine_approximation_bounds_7 }
  let 𝒰 : height_bound_algebraic_independence.pair_nonvanishing_indexed_family P := { B := B, u := u, ne_zero := hu, nonzero_charzero := det_ratio_eq }
  have hj : ∀ᶠ i in (U : Filter ℕ), ∀ β, 𝔸.val i (ring_hom_from_K (P.determinant_ratio (u β))) = (z i).val (P.determinant_ratio (u β)) :=
    eventually_all.2 fun β => h_coeff_eq _
  have hu' : ∀ᶠ i in (U : Filter ℕ), ∀ β k, 𝔸.val i (ring_hom_from_K (u β k)) = (z i).val (u β k) :=
    eventually_all.2 fun β => eventually_all.2 fun k => h_coeff_eq _
  have cubic_growth_dominance : ∀ᶠ i in (U : Filter ℕ), ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
      height_sum_diophantine_approximation_framework_2_2 (fun β => 𝔸.val i (ι (P.determinant_ratio (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b := by
    filter_upwards [hj, hu'] with i e1 e2
    refine ⟨a i, b i, ?_⟩
    have f1 : (fun β => 𝔸.val i (ι (P.determinant_ratio (𝒰.u β)))) = fun β => (z i).val (P.determinant_ratio (u β)) :=
      funext e1
    have f2 : (fun β k => 𝔸.val i (ι (𝒰.u β k))) = fun β k => (z i).val (u β k) :=
      funext fun β => funext (e2 β)
    rw [f1, f2]
    have := h_det_norm_lower_bound i
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  exact (hno P 𝒰 d ε hε).elim
    { U := U, J := J, tendsto := left_kernel_of_one_minus_eps, F := F, degree := total_coeff_degree, 𝔸 := 𝔸, ι := ι, cubic_growth_dominance := cubic_growth_dominance }

end bounded_height_framework.V.adelic_transcendence_setup.weighted_family
