module
public import Proofs.specialization_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_specialization
open diophantine_approximation_height_bounds NumberField Height Real Module

def extend_algebra_hom_to_ring_hom {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) : valuation_data_diophantine_approximation_framework_2 K F where
  A := A.toSubring
  φ :=
    { toFun := fun y => φ ⟨y.1, y.2⟩
      map_one' := by first | exact map_one φ | (convert map_one φ using 2)
      map_mul' := fun y y' => by first | exact map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2)
      map_zero' := by first | exact map_zero φ | (convert map_zero φ using 2)
      map_add' := fun y y' => by first | exact map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2) }

theorem extend_ring_hom_eval {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) {y : K} (hy : y ∈ A) : (extend_algebra_hom_to_ring_hom φ).val y = φ ⟨y, hy⟩ := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  split_ifs with h
  · rfl
  · exact absurd hy h

theorem main_implication_chain_approximation_bound : main_implication_chain_height_bound_specialization := by
  intro hcover hbounds h_extra_11 h_factorization_4 𝒟 err frame P m k N f hf rational_in_zmultiples_implies_zero ε hε
  classical
  obtain ⟨block_to_move_alt⟩ := hcover P m k N f hf
  obtain ⟨n, R, u, G, hR, hu, left_kernel_of_one_minus_eps, hb⟩ := hbounds P m k N f rational_in_zmultiples_implies_zero block_to_move_alt
  have hε' : 0 < ε / (m + 1) := by positivity
  obtain ⟨G', hG'⟩ := frame P (Fin n) u hu left_kernel_of_one_minus_eps (ε / (m + 1)) hε'
  let t : Finset P.K := Finset.univ.image P.x ∪ Finset.univ.image f ∪ G ∪ G'
  let U : P.FinitelyGeneratedSubalgebra f :=
    { A := Algebra.adjoin ℚ (t : Set P.K)
      fg := ⟨t, rfl⟩
      x_map_in_span_singleton := fun i => Algebra.subset_adjoin (by simp [t])
      curve_coeff_in_ring := fun i => Algebra.subset_adjoin (by simp [t]) }
  refine ⟨U, fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG' d hd
  refine ⟨C, (m + 2) * Real.log R, ?_⟩
  intro F _ _ hF φ
  let z : valuation_data_diophantine_approximation_framework_2 P.K F := extend_algebra_hom_to_ring_hom φ
  have complex_sign_to_zmod2 : ∀ (y : P.K) (hy : y ∈ U.A), z.val y = φ ⟨y, hy⟩ := fun y hy => extend_ring_hom_eval φ hy
  have h_z_in_analytic : ∀ y ∈ t, y ∈ z.A := fun y hy =>
    (Algebra.subset_adjoin (Finset.mem_coe.2 hy) : y ∈ Algebra.adjoin ℚ (t : Set P.K))
  have hG : ∀ g ∈ G, g ∈ z.A := fun g hg => h_z_in_analytic g (by simp [t, hg])
  have h_g_in_z_a : ∀ g ∈ G', g ∈ z.A := fun g hg => h_z_in_analytic g (by simp [t, hg])
  have hQ : ∀ q : ℚ, (q : P.K) ∈ z.A := fun q => by
    first
      | exact (U.A.algebraMap_mem q : _)
      | simpa using U.A.algebraMap_mem q
      | exact (by simpa [h_algebra_map_mem_2] using U.A.algebraMap_mem q : (q : P.K) ∈ U.A)
  obtain ⟨hy0, j_eq_inv_mul, u_ne_zero_2, hg, indicator_threshold_function, hb_result, hloc⟩ := hb F z hG
  have hfin := (h_factorization_4 P F (fun b => z.val (P.x b))).2.2 hg
  have pred_trace := (h_factorization_4 P F (fun b => z.val (P.x b))).1
  have hx0 : (fun b => z.val (P.x b)) ≠ 0 := by
    intro h
    have h0 : z.val (P.x 0) = 0 := congrFun h 0
    have h1 : (⟨P.x 0, U.x_map_in_span_singleton 0⟩ : U.A) = 1 := Subtype.ext P.x_zero
    rw [complex_sign_to_zmod2 _ (U.x_map_in_span_singleton 0), h1, map_one] at h0
    exact one_ne_zero h0
  have hsum := h_extra_11 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i))
    (fun b => z.val (P.x b)) (fun a => z.val (P.determinant_ratio (u a))) (fun a i => z.val (u a i))
    (bad_finite_place_condition P fun b => z.val (P.x b)) indicator_threshold_function hb_result hR hy0 hx0 j_eq_inv_mul u_ne_zero_2 hfin hloc
  have hframe : ∀ l : Fin m, height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i))
      (indicator_threshold_function l) (hb_result l) ≤ ε / (m + 1) * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|) :=
    fun l => hC F hF z h_g_in_z_a hQ (indicator_threshold_function l) (hb_result l)
  have hS : ∑ l : Fin m, height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i))
      (indicator_threshold_function l) (hb_result l) ≤ m * (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
        err C (Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
          err C (Real.log |(discr F : ℝ)|)) := Finset.sum_le_sum fun l _ => hframe l
      _ = _ := by
        first
          | rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          | simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
          | (simp; ring)
  have hH : 0 ≤ logHeight (fun i => z.val (P.x i)) := by
    first
      | exact logHeight_nonneg _
      | exact Real.log_nonneg (one_le_mulHeight _)
      | (unfold logHeight; positivity)
  have hm : (m : ℝ) * (ε / (m + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h_log_height_bound_5 : (m : ℝ) * (ε / (m + 1)) * logHeight (fun i => z.val (P.x i)) ≤
      ε * logHeight (fun i => z.val (P.x i)) := mul_le_mul_of_nonneg_right hm hH
  have hD : (0 : ℝ) < d := by
    rw [← hF]
    first
      | exact_mod_cast Module.finrank_pos
      | exact_mod_cast FiniteDimensional.finrank_pos
  have moller_character_formula : (d : ℝ) ≠ 0 := hD.ne'
  rw [hF] at pred_trace hsum
  have eval_mv_poly_map : logHeight (fun i => φ ⟨f i, U.curve_coeff_in_ring i⟩) = logHeight (fun i => z.val (f i)) := by
    congr 1; funext i; exact (complex_sign_to_zmod2 _ _).symm
  have ex : logHeight (fun i => φ ⟨P.x i, U.x_map_in_span_singleton i⟩) = logHeight (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (complex_sign_to_zmod2 _ _).symm
  have cylinder_indicator : P.height_from_valuations (fun i => φ ⟨P.x i, U.x_map_in_span_singleton i⟩) = P.height_from_valuations (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (complex_sign_to_zmod2 _ _).symm
  show logHeight (fun i => φ ⟨f i, U.curve_coeff_in_ring i⟩) / d ≤ m * P.height_from_valuations (fun i => φ ⟨P.x i, U.x_map_in_span_singleton i⟩) +
    (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.x_map_in_span_singleton i⟩) / d) +
      (m * (err C (Real.log |(discr F : ℝ)|) / d) + (m + 2) * Real.log R)
  rw [eval_mv_poly_map, ex, cylinder_indicator, pred_trace, div_le_iff₀ hD]
  calc _ ≤ (m : ℝ) * (∑ᶠ (w) (_ : bad_finite_place_condition P (fun b => z.val (P.x b)) w), log_abs_norm_algebraic_height_and_house_bound w) +
        (k + ε) * logHeight (fun i => z.val (P.x i)) + m * err C (Real.log |(discr F : ℝ)|) +
        (m + 2) * Real.log R * d := by linear_combination hsum + hS + h_log_height_bound_5
    _ = _ := by
      first
        | (field_simp; ring)
        | field_simp
        | (rw [eq_comm]; field_simp; ring)

end bounded_height_framework.V.height_bound_specialization
