module
public import Proofs.bounded_kernel_lift_degree
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype Matrix
open scoped Nat

section cramer_rule_determinant
variable {R C : Type} [Fintype R] [Fintype C]

theorem dot_product_bound_bounded_integral_presentation {ι : Type} [Fintype ι] (u v : ι → ℤ) {X Y : ℤ} (hu : ∀ i, |u i| ≤ X)
    (ratio_le_sum_cross : ∀ i, |v i| ≤ Y) : |u ⬝ᵥ v| ≤ card ι * (X * Y) := by
  calc |u ⬝ᵥ v| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, X * Y := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hu i) (ratio_le_sum_cross i) (abs_nonneg _) ((abs_nonneg _).trans (hu i))
    _ = card ι * (X * Y) := by simp [Finset.card_univ]

theorem integer_linear_system_rational_solution_bound (M : Matrix R C ℤ) (c : R → ℤ) {r n B : ℕ} (hr : card R ≤ r) (hn : card C ≤ n)
    (hM : ∀ i j, (M i j).natAbs ≤ B) (hc : ∀ i, (c i).natAbs ≤ B)
    (h_solution_exists : ∃ v : C → ℚ, M.map (Int.castRingHom ℚ) *ᵥ v = Int.castRingHom ℚ ∘ c) :
    ∃ (N : ℕ) (w : C → ℤ), 0 < N ∧ N ≤ n ! * (r * B * B + 1) ^ n ∧
      (∀ j, (w j).natAbs ≤ n * (n * (n ! * (r * B * B + 1) ^ n * (r * B * B + 1)))) ∧
      M *ᵥ w = (N : ℤ) • c := by
  classical
  obtain ⟨v, ratio_le_sum_cross⟩ := h_solution_exists
  set f := Int.castRingHom ℚ with hf
  let col : C → R → ℚ := fun j i => f (M i j)
  obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' ℚ col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hκ : card κ ≤ n := (Fintype.card_le_of_injective a ha).trans hn
  let Q : Matrix C κ ℤ := Matrix.of fun j s => if a s = j then 1 else 0
  let P : Matrix R κ ℤ := M * Q
  have hP : ∀ i s, P i s = M i (a s) := by
    intro i s; simp [P, Q, Matrix.mul_apply]
  let Γ : Matrix κ κ ℤ := Pᵀ * P
  have int_matrix_vec_mul_commute_reduction : ∀ {X Y : Type} [Fintype Y] (A : Matrix X Y ℤ) (u : Y → ℤ),
      f ∘ (A *ᵥ u) = A.map f *ᵥ (f ∘ u) := fun A u => funext fun i => RingHom.map_mulVec f A u i
  have map_vec_eq_sum : ∀ u : κ → ℚ, P.map f *ᵥ u = ∑ s, u s • col (a s) := by
    intro u; ext i; simp [mulVec, dotProduct, Finset.sum_apply, hP, col, mul_comm]
  have h_map_mul_vec : M.map f *ᵥ v = ∑ j, v j • col j := by
    ext i; simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm]
  obtain ⟨y, hy⟩ : ∃ y : κ → ℚ, P.map f *ᵥ y = f ∘ c := by
    have hmem : f ∘ c ∈ Submodule.span ℚ (Set.range (col ∘ a)) := by
      rw [h_deformation, ← ratio_le_sum_cross, h_map_mul_vec]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
    exact ⟨y, by rw [map_vec_eq_sum]; exact hy⟩
  have hΓ : Γ.map f = (P.map f)ᵀ * P.map f := by simp [Γ, Matrix.map_mul, Matrix.transpose_map]
  have h_statement : (Γ.map f).det = f Γ.det := by rw [RingHom.map_det]; rfl
  have det_bound_divisibility : Γ.det ≠ 0 := by
    intro h0
    have k_nonneg_2 : (Γ.map f).det = 0 := by rw [h_statement, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 k_nonneg_2
    have surj_witness : P.map f *ᵥ u = 0 := by
      have h1 : (P.map f *ᵥ u) ⬝ᵥ (P.map f *ᵥ u) = 0 := by
        have h2 : u ⬝ᵥ (Γ.map f *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
        rwa [hΓ, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h2
      exact dotProduct_self_eq_zero.1 h1
    rw [map_vec_eq_sum] at surj_witness
    exact hu0 (funext (Fintype.linearIndependent_iff.1 hli u surj_witness))
  let ws : κ → ℤ := Γ.adjugate *ᵥ (Pᵀ *ᵥ c)
  have hadj : Γ.adjugate.map f = (Γ.map f).adjugate := RingHom.map_adjugate f Γ
  have f_comp_ws : f ∘ ws = f Γ.det • y := by
    rw [int_matrix_vec_mul_commute_reduction, int_matrix_vec_mul_commute_reduction, hadj, Matrix.transpose_map, ← hy, mulVec_mulVec y (P.map f)ᵀ, ← hΓ, mulVec_mulVec,
      adjugate_mul, smul_mulVec, one_mulVec, h_statement]
  have hws : P *ᵥ ws = Γ.det • c := by
    have h1 : f ∘ (P *ᵥ ws) = f ∘ (Γ.det • c) := by
      rw [int_matrix_vec_mul_commute_reduction, f_comp_ws, mulVec_smul, hy]
      ext i; simp
    funext i
    exact Int.cast_injective (congrFun h1 i)
  set E : ℕ := r * B * B + 1 with hE
  have habs : ∀ {x : ℤ} {b : ℕ}, x.natAbs ≤ b → |x| ≤ (b : ℤ) := fun h => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have logHeight_nat_bound : ∀ {x : ℤ} {b : ℕ}, |x| ≤ (b : ℤ) → x.natAbs ≤ b := fun h => by
    rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  have h_coeff_bound_25 : ∀ i s, |P i s| ≤ (B : ℤ) := fun i s => by rw [hP]; exact habs (hM _ _)
  have h_card_bound_38 : (card R : ℤ) * ((B : ℤ) * B) ≤ E := by
    have : (card R : ℤ) ≤ r := by exact_mod_cast hr
    push_cast [hE]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) B) (Nat.cast_nonneg (α := ℤ) B)]
  have gamma_bound_2 : ∀ s t, |Γ s t| ≤ (E : ℤ) := fun s t => by
    change |(Pᵀ * P) s t| ≤ _
    rw [Matrix.mul_apply']
    exact (dot_product_bound_bounded_integral_presentation _ _ (fun i => h_coeff_bound_25 i s) (fun i => h_coeff_bound_25 i t)).trans h_card_bound_38
  have pt_c_bounded : ∀ s, |(Pᵀ *ᵥ c) s| ≤ (E : ℤ) := fun s =>
    (dot_product_bound_bounded_integral_presentation (fun i => P i s) c (fun i => h_coeff_bound_25 i s) (fun i => habs (hc i))).trans h_card_bound_38
  have fourier_parity : (1 : ℤ) ≤ E := by rw [hE]; exact_mod_cast Nat.le_add_left 1 _
  have h_intro_70 : ∀ X : Matrix κ κ ℤ, (∀ s t, |X s t| ≤ E) → |X.det| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro X hX
    refine (Matrix.det_le (abv := AbsoluteValue.abs) hX).trans ?_
    rw [nsmul_eq_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hκ) (pow_le_pow_right₀ fourier_parity hκ) (by positivity)
      (by positivity)
  have h_adjugate_bound : ∀ s t, |Γ.adjugate s t| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro s t
    rw [adjugate_apply]
    refine h_intro_70 _ fun i j => ?_
    rcases eq_or_ne i t with rfl | hi
    · rw [updateRow_self]
      rcases eq_or_ne j s with rfl | hj
      · simpa using fourier_parity
      · simp [hj]
    · rw [updateRow_ne hi]; exact gamma_bound_2 i j
  have h_abs_bound_4 : ∀ s, |ws s| ≤ ((n * (n ! * E ^ n * E) : ℕ) : ℤ) := fun s => by
    refine (dot_product_bound_bounded_integral_presentation (fun t => Γ.adjugate s t) _ (h_adjugate_bound s) pt_c_bounded).trans ?_
    have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
    push_cast
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hwb : ∀ j, |(Q *ᵥ ws) j| ≤ ((n * (n * (n ! * E ^ n * E)) : ℕ) : ℤ) := fun j => by
    refine (dot_product_bound_bounded_integral_presentation (fun s => Q j s) ws (X := 1) (fun s => ?_) h_abs_bound_4).trans ?_
    · simp only [Q, of_apply]; split_ifs <;> simp
    · have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
      push_cast
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right this (by positivity)
  refine ⟨Γ.det.natAbs, Γ.det.sign • (Q *ᵥ ws), Int.natAbs_pos.2 det_bound_divisibility, logHeight_nat_bound (h_intro_70 Γ gamma_bound_2), fun j => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero det_bound_divisibility, one_mul]
    exact logHeight_nat_bound (hwb j)
  · rw [mulVec_smul, mulVec_mulVec, hws, smul_smul, Int.sign_mul_self_eq_natAbs]
end cramer_rule_determinant

theorem finsupp_single_le_sum_bounded_integral_presentation {σ : Type} (d : σ →₀ ℕ) (i : σ) : d i ≤ d.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ d.support
  · exact Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.1 hi]

section section_name_61
variable {σ : Type} [Fintype σ]

open Classical in
def finsupp_bounded_finset (σ : Type) [Fintype σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => k)).filter fun d => (d.sum fun _ e => e) ≤ k

theorem mem_finsupp_bounded_iff {k : ℕ} {d : σ →₀ ℕ} : d ∈ finsupp_bounded_finset σ k ↔ (d.sum fun _ e => e) ≤ k := by
  simp only [finsupp_bounded_finset, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h
  rw [Finsupp.le_def]
  intro i
  simpa using (finsupp_single_le_sum_bounded_integral_presentation d i).trans h

theorem bounded_degree_finsupp_set_card_bound (k : ℕ) : (finsupp_bounded_finset σ k).card ≤ (k + 1) ^ card σ := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finsupp.card_Iic]
  calc _ ≤ (k + 1) ^ (Finsupp.equivFunOnFinite.symm fun _ : σ => k).support.card :=
        Finset.prod_le_pow_card _ _ _ fun i _ => by simp
    _ ≤ (k + 1) ^ card σ := Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.card_le_univ _)

variable {R : Type} [CommRing R] {μ ι : Type}

def mv_polynomial_matrix_coefficient_extraction (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    Matrix (μ × finsupp_bounded_finset σ E) (ι × finsupp_bounded_finset σ D) R :=
  Matrix.of fun p q => if (q.2 : σ →₀ ℕ) ≤ p.2 then (A p.1 q.1).coeff (p.2 - q.2) else 0

def reconstruct_mv_polynomial_from_coeffs (D : ℕ) (w : ι × finsupp_bounded_finset σ D → R) : ι → MvPolynomial σ R :=
  fun i => ∑ d : finsupp_bounded_finset σ D, monomial (d : σ →₀ ℕ) (w (i, d))

theorem reconstructed_poly_coeff (D : ℕ) (w : ι × finsupp_bounded_finset σ D → R) (i : ι) (d : σ →₀ ℕ) :
    (reconstruct_mv_polynomial_from_coeffs D w i).coeff d = if h : d ∈ finsupp_bounded_finset σ D then w (i, ⟨d, h⟩) else 0 := by
  classical
  simp only [reconstruct_mv_polynomial_from_coeffs, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨d, h⟩]
    · simp
    · intro d' hd'
      have : (d' : σ →₀ ℕ) ≠ d := fun e => hd' (Subtype.ext e)
      simp [this]
  · refine Finset.sum_eq_zero fun d' _ => ?_
    have : (d' : σ →₀ ℕ) ≠ d := fun e => h (e ▸ d'.2)
    simp [this]

theorem reconstructed_poly_total_degree_bound (D : ℕ) (w : ι × finsupp_bounded_finset σ D → R) (i : ι) :
    (reconstruct_mv_polynomial_from_coeffs D w i).totalDegree ≤ D :=
  totalDegree_finsetSum_le fun d _ => (totalDegree_monomial_le _ _).trans (mem_finsupp_bounded_iff.1 d.2)

theorem monomial_expansion_inverse (D : ℕ) (x : ι → MvPolynomial σ R) (hx : ∀ i, (x i).totalDegree ≤ D) :
    reconstruct_mv_polynomial_from_coeffs D (fun q => (x q.1).coeff q.2) = x := by
  funext i
  ext d
  rw [reconstructed_poly_coeff]
  split_ifs with h
  · rfl
  · refine (coeff_eq_zero_of_totalDegree_lt ((hx i).trans_lt ?_)).symm
    rw [mem_finsupp_bounded_iff, not_le] at h
    exact h

theorem matrix_vector_mul_coefficient_commutes [Fintype ι] (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) (w : ι × finsupp_bounded_finset σ D → R)
    (m : μ) (e : finsupp_bounded_finset σ E) : ((A *ᵥ reconstruct_mv_polynomial_from_coeffs D w) m).coeff e = (mv_polynomial_matrix_coefficient_extraction A D E *ᵥ w) (m, e) := by
  simp [mulVec, dotProduct, reconstruct_mv_polynomial_from_coeffs, Finset.mul_sum, coeff_mul_monomial', mv_polynomial_matrix_coefficient_extraction,
    Fintype.sum_prod_type]

theorem coeff_extraction_commutes_with_ring_hom {S : Type} [CommRing S] (f : R →+* S) (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    mv_polynomial_matrix_coefficient_extraction (A.map (map f)) D E = (mv_polynomial_matrix_coefficient_extraction A D E).map f := by
  ext p q
  simp only [mv_polynomial_matrix_coefficient_extraction, of_apply, map_apply, coeff_map]
  split_ifs <;> simp

end section_name_61

theorem coeff_natAbs_bounded {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g p) (a : σ →₀ ℕ) :
    (p.coeff a).natAbs ≤ 2 ^ g := by
  classical
  by_cases ha : a ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
  · simp [notMem_support_iff.1 ha]

theorem poly_exp_bound_208_2000 {G G' : ℕ → ℕ} (hL : Lift G G') {g β D P Q E : ℕ} (hβ : β ≤ G g) (hD : D = g + β)
    (hP : P = (D + g + 1) ^ g) (hQ : Q = g * P) (hE : E = Q * 2 ^ g * 2 ^ g + 1) :
    D ≤ G' g ∧ Q ! * E ^ Q ≤ G' g ∧ P * (Q * (Q * (Q ! * E ^ Q * E))) ≤ G' g := by
  subst hD hP hQ hE
  have h := hL.1
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : β ≤ G^[1] g := by simpa using hβ
  have local_cont_diff_congruence : g + β ≤ G^[2] g := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.up h0 (by norm_num)) h1
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_double_iterate g)
  have h_valuation_bound_5 : g + β + g ≤ G^[3] g := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings local_cont_diff_congruence (h.up h0 (by norm_num))
  have iter_bound : g + β + g + 1 ≤ G^[4] g := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_valuation_bound_5 (h.up house_one_le_one_house_function_and_theta_polynomials (by norm_num))
  have lam_pow_bound : (g + β + g + 1) ^ g ≤ G^[5] g := h.two_pow_q_le_C iter_bound (h.up h0 (by norm_num))
  have h_entropy_bound_7 : g * (g + β + g + 1) ^ g ≤ G^[6] g := h.valuation_mul_mono (h.up h0 (by norm_num)) lam_pow_bound
  have hB : 2 ^ g ≤ G^[1] g := h.two_pow_le_V_pow h0
  have h7 := h.valuation_mul_mono h_entropy_bound_7 (h.up hB (by norm_num))
  have z_sub_x_ne_zero := h.valuation_mul_mono h7 (h.up hB (by norm_num))
  have c_plus_8_le_c := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings z_sub_x_ne_zero (h.up house_one_le_one_house_function_and_theta_polynomials (by norm_num))
  have hF := h.factorial_le_iterate_succ_iterate_growth_coefficient h_entropy_bound_7
  have h_adjoin_le_q := h.two_pow_q_le_C c_plus_8_le_c (h.up h_entropy_bound_7 (by norm_num))
  have hN := h.valuation_mul_mono (h.up hF (by norm_num)) h_adjoin_le_q
  have h12 := h.valuation_mul_mono hN (h.up c_plus_8_le_c (by norm_num))
  have h13 := h.valuation_mul_mono (h.up h_entropy_bound_7 (by norm_num)) h12
  have one_minus_s_sq := h.valuation_mul_mono (h.up h_entropy_bound_7 (by norm_num)) h13
  have h_pow_le_3 := h.valuation_mul_mono (h.up lam_pow_bound (by norm_num)) one_minus_s_sq
  exact ⟨hL.le local_cont_diff_congruence (by norm_num), hL.le hN (by norm_num), hL.le h_pow_le_3 (by norm_num)⟩

theorem lift_preserves_opaque_property_bounded_integral_presentation_4 : lift_preserves_to_under_hypothesis_bounded_integral_presentation_2 := by
  intro hH G G' hL algebraic_input g σ μ ι _ _ _ A b hA hb h_solution_exists
  classical
  obtain ⟨hcard, prod_in_weight_submodule⟩ := hA
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ p : MvPolynomial σ ℤ, (int_to_ring_map ℚ p).totalDegree ≤ p.totalDegree := fun p =>
    Finset.sup_mono (support_map_subset (Int.castRingHom ℚ) p)
  have hβ : total_degree_bound_gaussian_theta_transformations_2 (card σ) g ≤ G g := algebraic_input _ _ (by omega)
  obtain ⟨x, hx⟩ := h_solution_exists
  obtain ⟨x', x_prime_exists, h_witness_53⟩ := (hH g ℚ σ μ ι (A.map (int_to_ring_map ℚ)) (by omega)
    (fun m i => (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _).trans (prod_in_weight_submodule m i).1)).2 x g fun m => by
      rw [hx]; exact (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _).trans (hb m).1
  obtain ⟨D, hD⟩ : ∃ D, D = g + total_degree_bound_gaussian_theta_transformations_2 (card σ) g := ⟨_, rfl⟩
  rw [← hD] at h_witness_53
  obtain ⟨P, hP⟩ : ∃ P, P = (D + g + 1) ^ g := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = g * P := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Q * 2 ^ g * 2 ^ g + 1 := ⟨_, rfl⟩
  obtain ⟨h_obtain_mid, h_factorial_bound, h_s_le_bound⟩ := poly_exp_bound_208_2000 hL hβ hD hP hQ hE
  have card_bound_6 : ∀ k ≤ D + g, card (finsupp_bounded_finset σ k) ≤ P := fun k hk => by
    rw [Fintype.card_coe, hP]
    exact (bounded_degree_finsupp_set_card_bound k).trans ((Nat.pow_le_pow_left (show k + 1 ≤ D + g + 1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  let c : μ × finsupp_bounded_finset σ (D + g) → ℤ := fun p => (b p.1).coeff p.2
  obtain ⟨N, w, valuation_bound_submodule, hN, hw, h_sup_w_pos⟩ := integer_linear_system_rational_solution_bound (mv_polynomial_matrix_coefficient_extraction A D (D + g)) c (r := Q) (n := Q)
    (B := 2 ^ g) (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (card_bound_6 _ le_rfl))
    (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (card_bound_6 _ (by omega)))
    (fun p q => by
      simp only [mv_polynomial_matrix_coefficient_extraction, of_apply]
      split_ifs
      · exact coeff_natAbs_bounded (prod_in_weight_submodule _ _) _
      · simp)
    (fun p => coeff_natAbs_bounded (hb _) _)
    ⟨fun q => (x' q.1).coeff q.2, by
      ext ⟨m, e⟩
      rw [← coeff_extraction_commutes_with_ring_hom, ← matrix_vector_mul_coefficient_commutes, monomial_expansion_inverse D x' h_witness_53, x_prime_exists, hx]
      simp [c, coeff_map]⟩
  simp only [← hE] at hN hw
  refine ⟨N, reconstruct_mv_polynomial_from_coeffs D w, valuation_bound_submodule, h_factorial_bound.trans' hN, fun i => ⟨(reconstructed_poly_total_degree_bound D w i).trans h_obtain_mid, ?_⟩, ?_⟩
  · have hsub : (reconstruct_mv_polynomial_from_coeffs D w i).support ⊆ finsupp_bounded_finset σ D := fun d hd => by
      rw [mem_support_iff, reconstructed_poly_coeff] at hd
      by_contra h
      exact hd (by simp [h])
    calc ∑ a ∈ (reconstruct_mv_polynomial_from_coeffs D w i).support, ((reconstruct_mv_polynomial_from_coeffs D w i).coeff a).natAbs
        ≤ ∑ a ∈ finsupp_bounded_finset σ D, ((reconstruct_mv_polynomial_from_coeffs D w i).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ ≤ ∑ _a ∈ finsupp_bounded_finset σ D, Q * (Q * (Q ! * E ^ Q * E)) :=
          Finset.sum_le_sum fun a ha => by simp only [reconstructed_poly_coeff, ha, ↓reduceDIte]; exact hw _
      _ ≤ P * (Q * (Q * (Q ! * E ^ Q * E))) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by simpa using card_bound_6 D (by omega))
      _ ≤ G' g := h_s_le_bound
      _ ≤ 2 ^ G' g := (G' g).lt_two_pow_self.le
  · funext m
    ext e
    by_cases he : e ∈ finsupp_bounded_finset σ (D + g)
    · rw [matrix_vector_mul_coefficient_commutes A D (D + g) w m ⟨e, he⟩, h_sup_w_pos]
      rw [Pi.smul_apply, Pi.smul_apply, coeff_smul]
      simp [c]
    · have hlt : D + g < ∑ i ∈ e.support, e i := by
        rw [mem_finsupp_bounded_iff, not_le] at he
        exact he
      have hAx : ((A *ᵥ reconstruct_mv_polynomial_from_coeffs D w) m).totalDegree ≤ D + g :=
        totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by
          have := (prod_in_weight_submodule m i).1
          have := reconstructed_poly_total_degree_bound D w i
          beta_reduce
          omega)
      rw [coeff_eq_zero_of_totalDegree_lt (hAx.trans_lt hlt), Pi.smul_apply, coeff_smul,
        coeff_eq_zero_of_totalDegree_lt (((hb m).1.trans (by omega)).trans_lt hlt), smul_zero]

end bounded_height_framework_2.bounded_integral_presentation
