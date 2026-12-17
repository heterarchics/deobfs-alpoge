import Proofs.norm_growth_det_bounds

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.lift_implies_another_property

open MvPolynomial Matrix bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data matrix_quadratic_forms multivariable_power_series_bounds ring_automorphism_lifting.K
open scoped Nat

variable {g M s D : ℕ}

abbrev query_data_type (g M s D : ℕ) : Type :=
  (Fin s → derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) × (Fin D → Fin s × (Fin g → even_indexed_pair_type g M) × Fin g)

abbrev fiber_index_set (q : query_data_type g M s D) (j : Fin s) : Type := {i : Fin D // (q.2 i).1 = j}

def matrix_entry_expansion (q : query_data_type g M s D) (j : Fin s) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑ x : fiber_index_set q j → Fin g, (∏ i, (M : ℂ) ^ (g - 1) * adjugate_entry_of_transposed_matrix τ (q.2 i.1).2 (x i)) *
    ∑ t ∈ (Finset.univ : Finset (fiber_index_set q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
      (((M : ℂ) ^ t.card * rational_point_lattice_term (t.val.map x) M τ 0 (q.1 j).1) *
        ((M : ℂ) ^ (Finset.univ \ t).card * rational_point_lattice_term ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2))

theorem matrix_entry_identity_norm_growth_and_determinant_bounds (hH : theta_shifted_eval) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (q : query_data_type g M s D) (j : Fin s) :
    shifted_eval_sum τ (q.1 j) (∏ i with (q.2 i).1 = j, modified_matrix_determinant τ (q.2 i).2) =
      ∑ x : fiber_index_set q j → Fin g, (∏ i, adjugate_entry_of_transposed_matrix τ (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (fiber_index_set q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (rational_point_lattice_term (t.val.map x) M τ 0 (q.1 j).1 * rational_point_lattice_term ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2) := by
  obtain ⟨h_linear_map_3, hmono⟩ := hH g M τ (q.1 j) hτ
  let L : MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ := IsLinearMap.mk' _ h_linear_map_3
  have hL : ∀ P, shifted_eval_sum τ (q.1 j) P = L P := fun _ => rfl
  rw [Finset.prod_subtype (Finset.univ.filter fun i => (q.2 i).1 = j) (p := fun i => (q.2 i).1 = j)
    (fun i => by simp)]
  simp only [as_polynomial]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, hL, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, C_mul', map_smul, smul_eq_mul, ← hL, hmono]

theorem matrix_power_times_product_identity (hH : theta_shifted_eval) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (q : query_data_type g M s D) : (M : ℂ) ^ (g * D) * product_over_groups τ q = ∏ j, matrix_entry_expansion q j τ := by
  have hcard : D = ∑ j : Fin s, Fintype.card (fiber_index_set q j) := by
    simp only [fiber_index_set, Fintype.card_subtype]
    simpa using Finset.card_eq_sum_card_fiberwise (f := fun i => (q.2 i).1) (s := Finset.univ)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have house_pow_le_pow_house : (M : ℂ) ^ (g * D) = ∏ j : Fin s, (M : ℂ) ^ (g * Fintype.card (fiber_index_set q j)) := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← hcard]
  rw [house_pow_le_pow_house, product_over_groups, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  set n := Fintype.card (fiber_index_set q j)
  have hn : g * n = (g - 1) * n + n := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have : n = 0 := Fintype.card_eq_zero_iff.2 ⟨fun i => by have := (q.2 i.1).2.2.isLt; omega⟩
      simp [this]
    · rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  rw [matrix_entry_identity_norm_growth_and_determinant_bounds hH hτ, matrix_entry_expansion]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  have ht : t.card + (Finset.univ \ t).card = n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t), Finset.card_univ]
  have e : (M : ℂ) ^ (g * n) = ((M : ℂ) ^ (g - 1)) ^ n * ((M : ℂ) ^ t.card * (M : ℂ) ^ (Finset.univ \ t).card) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ht, hn]
  rw [e]
  ring

theorem sym2_card_le_g_sq (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ g * g := by
  simpa using Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))

def complexity_bound_g (g : ℕ) : ℕ := g * (1 + 2 * g + Fintype.card (Sym2 (Fin g))) + g !

def complexity_bound_g_D (g D : ℕ) : ℕ := D * (complexity_bound_g g + Fintype.card (Sym2 (Fin g))) +
  (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) + Fintype.card (Sym2 (Fin g)) + (g + 1) ^ D

theorem linear_form_bound_step (e : even_indexed_pair_type g M) (j : Fin g) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (1 + 2 * g) fun ξ => (M : ℂ) * eval_even_pair (scaled_symmetric_matrix M ξ) e j := by
  have h := bound_for_norm_growth_and_determinant_bounds (M := M) {j} e.1
  rw [Multiset.card_singleton] at h
  exact h.congr fun ξ _ => by rw [pow_one]; rfl

theorem multilinear_form_bound_norm_growth_and_determinant_bounds (q : (Fin g → even_indexed_pair_type g M) × Fin g) (l : Fin g) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (complexity_bound_g g) fun ξ => (M : ℂ) ^ (g - 1) * adjugate_entry_of_transposed_matrix (scaled_symmetric_matrix M ξ) q l := by
  have h := bounded_order_power_series_expansion.det (H := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}) (A := 1 + 2 * g)
    (F := fun ξ => ((M : ℂ) • (of fun i j => eval_even_pair (scaled_symmetric_matrix M ξ) (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1))
    fun i j => ?_
  · rw [Fintype.card_fin] at h
    exact h.congr fun ξ _ => (adjugate_entry_as_determinant _ q l).symm
  · by_cases hi : i = l
    · by_cases hj : j = q.2
      · exact ((bounded_order_power_series_expansion.const (H := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}) (z := 1) IsOfFinOrder.one).mono
          (Nat.zero_le _)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
      · exact ((bounded_order_power_series_expansion.finsum_x (H := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}) (A := 1 + 2 * g) (s := (∅ : Finset Unit))
          (F := fun _ _ => 0) (by simp)).mono (by simp)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
    · exact (linear_form_bound_step (q.1 j) i).congr fun ξ _ => by simp [updateRow_apply, hi]

theorem norm_sum_le_card_times_bound_norm_growth_and_determinant_bounds {ι : Type} (T : Finset ι) {f : ι → ℂ} {B : ℝ} (h : ∀ i ∈ T, ‖f i‖ ≤ B) :
    ‖∑ i ∈ T, f i‖ ≤ T.card * B :=
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

theorem product_form_bound (q : query_data_type g M s D) (j : Fin s) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (complexity_bound_g_D g D) fun ξ => matrix_entry_expansion q j (scaled_symmetric_matrix M ξ) := by
  set H : Set (Sym2 (Fin g) → ℂ) := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}
  have hn : Fintype.card (fiber_index_set q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  have hP : ∀ x : fiber_index_set q j → Fin g, bounded_order_power_series_expansion H (Fintype.card (fiber_index_set q j) * (complexity_bound_g g + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      ∏ i, (M : ℂ) ^ (g - 1) * adjugate_entry_of_transposed_matrix (scaled_symmetric_matrix M ξ) (q.2 i.1).2 (x i) := fun x => by
    simpa using bounded_order_power_series_expansion.finset_prod_x (s := Finset.univ) fun i _ => multilinear_form_bound_norm_growth_and_determinant_bounds (M := M) (q.2 i.1).2 (x i)
  have hm : ∀ (u : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M) (k : ℕ), Multiset.card u = k → k ≤ D →
      bounded_order_power_series_expansion H (D + 2 * g) fun ξ => (M : ℂ) ^ k * rational_point_lattice_term u M (scaled_symmetric_matrix M ξ) 0 c := by
    rintro u c k rfl hk
    exact (bound_for_norm_growth_and_determinant_bounds u c).mono (by omega)
  have hI : ∀ a : ℕ, IsOfFinOrder (Complex.I ^ a) := fun a =>
    (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Complex.I_pow_four⟩).pow
  have hS : ∀ x : fiber_index_set q j → Fin g, bounded_order_power_series_expansion H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) fun ξ =>
      ∑ t ∈ (Finset.univ : Finset (fiber_index_set q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
        (((M : ℂ) ^ t.card * rational_point_lattice_term (t.val.map x) M (scaled_symmetric_matrix M ξ) 0 (q.1 j).1) *
          ((M : ℂ) ^ (Finset.univ \ t).card *
            rational_point_lattice_term ((Finset.univ \ t).val.map x) M (scaled_symmetric_matrix M ξ) 0 (q.1 j).2)) := fun x => by
    have hT : ∀ t ∈ (Finset.univ : Finset (fiber_index_set q j)).powerset, bounded_order_power_series_expansion H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)))
        fun ξ => Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * rational_point_lattice_term (t.val.map x) M (scaled_symmetric_matrix M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              rational_point_lattice_term ((Finset.univ \ t).val.map x) M (scaled_symmetric_matrix M ξ) 0 (q.1 j).2)) := fun t _ => by
      have h1 := hm (t.val.map x) (q.1 j).1 t.card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ t).trans hn)
      have h2 := hm ((Finset.univ \ t).val.map x) (q.1 j).2 (Finset.univ \ t).card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ _).trans hn)
      exact ((h1.mul h2).bounded_mul_const (hI _)).mono (le_of_eq (by ring))
    refine (bounded_order_power_series_expansion.finsum_x hT).mono ?_
    rw [Finset.card_powerset, Finset.card_univ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn
    omega
  have hX : ∀ x : fiber_index_set q j → Fin g, bounded_order_power_series_expansion H (complexity_bound_g_D g D - (g + 1) ^ D) fun ξ =>
      (∏ i, (M : ℂ) ^ (g - 1) * adjugate_entry_of_transposed_matrix (scaled_symmetric_matrix M ξ) (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (fiber_index_set q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * rational_point_lattice_term (t.val.map x) M (scaled_symmetric_matrix M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              rational_point_lattice_term ((Finset.univ \ t).val.map x) M (scaled_symmetric_matrix M ξ) 0 (q.1 j).2)) := fun x => by
    refine ((hP x).mul (hS x)).mono ?_
    have := Nat.mul_le_mul_right (complexity_bound_g g + Fintype.card (Sym2 (Fin g))) hn
    simp only [complexity_bound_g_D]
    omega
  refine (bounded_order_power_series_expansion.finsum_x fun x _ => hX x).mono ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have h1 : g ^ Fintype.card (fiber_index_set q j) ≤ (g + 1) ^ D :=
    (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
  simp only [complexity_bound_g_D]
  generalize 2 ^ D = u
  omega

section Norm
variable {K : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem norm_bound_linear_map_norm_growth_and_determinant_bounds (hK : 0 < K) (sym_implies : imaginary_part_lower_bound_matrix_quadratic_forms (1 / (K : ℝ)) Ω) (e : even_indexed_pair_type g M) (j : Fin g) :
    ‖(M : ℂ) * eval_even_pair Ω e j‖ ≤ M * 12 ^ (K * g) := by
  have h := norm_upper_bound_norm_growth_and_determinant_bounds (M := M) hK {j} e.1 sym_implies
  rw [Multiset.card_singleton, Nat.cast_one, one_pow, one_mul] at h
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem norm_bound_multilinear (hM : 0 < M) (hK : 0 < K) (sym_implies : imaginary_part_lower_bound_matrix_quadratic_forms (1 / (K : ℝ)) Ω)
    (q : (Fin g → even_indexed_pair_type g M) × Fin g) (l : Fin g) :
    ‖(M : ℂ) ^ (g - 1) * adjugate_entry_of_transposed_matrix Ω q l‖ ≤ g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g := by
  rw [adjugate_entry_as_determinant]
  refine matrix_determinant_norm_bound_padic_norm_bounds_and_embeddings _ fun i k => ?_
  have hB : (1 : ℝ) ≤ M * 12 ^ (K * g) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))
  by_cases hi : i = l
  · rw [updateRow_apply, if_pos hi]
    by_cases hk : k = q.2
    · simp [hk, hB]
    · simp only [Pi.single_apply, hk, if_false, norm_zero]
      linarith
  · rw [updateRow_apply, if_neg hi, Matrix.smul_apply, transpose_apply, of_apply, smul_eq_mul]
    exact norm_bound_linear_map_norm_growth_and_determinant_bounds hK sym_implies _ _

theorem norm_bound_symmetric_multiset (hK : 0 < K) (sym_implies : imaginary_part_lower_bound_matrix_quadratic_forms (1 / (K : ℝ)) Ω) (u : Multiset (Fin g))
    (c : derivation_rank_kernel_structure g M) {k : ℕ} (hu : Multiset.card u = k) (hk : k ≤ D) :
    ‖(M : ℂ) ^ k * rational_point_lattice_term u M Ω 0 c‖ ≤ ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g) := by
  have h := norm_upper_bound_norm_growth_and_determinant_bounds (M := M) hK u c sym_implies
  rw [hu] at h
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have h1 : ((M : ℝ) * k) ^ k ≤ ((M : ℝ) * D + 1) ^ D := by
    refine (pow_le_pow_left₀ (by positivity) ?_ k).trans (pow_le_pow_right₀ (by nlinarith [M.cast_nonneg (α := ℝ), D.cast_nonneg (α := ℝ)]) hk)
    have : (k : ℝ) ≤ D := by exact_mod_cast hk
    nlinarith [M.cast_nonneg (α := ℝ)]
  calc (M : ℝ) ^ k * ‖rational_point_lattice_term u M Ω 0 c‖ ≤ (M : ℝ) ^ k * ((k : ℝ) ^ k * 12 ^ (K * g)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((M : ℝ) * k) ^ k * 12 ^ (K * g) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem norm_bound_product_component (hM : 0 < M) (hK : 0 < K) (sym_implies : imaginary_part_lower_bound_matrix_quadratic_forms (1 / (K : ℝ)) Ω)
    (q : query_data_type g M s D) (j : Fin s) :
    ‖matrix_entry_expansion q j Ω‖ ≤ ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g) ^ D *
      (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)) ^ 2)) := by
  have hn : Fintype.card (fiber_index_set q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  set star_direction_dichotomy : ℝ := g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g
  set is_norm_on_R2 : ℝ := ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)
  have h_n_ne_zero : 1 ≤ star_direction_dichotomy := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 g.factorial_ne_zero)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))))
  have mem_adjoin_inverse_eval : 0 ≤ is_norm_on_R2 := by positivity
  rw [matrix_entry_expansion]
  refine (norm_sum_le_card_times_bound_norm_growth_and_determinant_bounds _ (B := star_direction_dichotomy ^ D * (2 ^ D * is_norm_on_R2 ^ 2)) fun x _ => ?_).trans ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [norm_prod]
      calc ∏ i, ‖(M : ℂ) ^ (g - 1) * adjugate_entry_of_transposed_matrix Ω (q.2 i.1).2 (x i)‖ ≤ ∏ _i : fiber_index_set q j, star_direction_dichotomy := by
            gcongr with i
            exact norm_bound_multilinear hM hK sym_implies _ _
        _ = star_direction_dichotomy ^ Fintype.card (fiber_index_set q j) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ star_direction_dichotomy ^ D := pow_le_pow_right₀ h_n_ne_zero hn
    · refine (norm_sum_le_card_times_bound_norm_growth_and_determinant_bounds _ (B := is_norm_on_R2 ^ 2) fun t _ => ?_).trans ?_
      · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_mul, sq]
        exact mul_le_mul
          (norm_bound_symmetric_multiset hK sym_implies _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ t).trans hn))
          (norm_bound_symmetric_multiset hK sym_implies _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ _).trans hn)) (norm_nonneg _) mem_adjoin_inverse_eval
      · rw [Finset.card_powerset, Finset.card_univ]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : g ^ Fintype.card (fiber_index_set q j) ≤ (g + 1) ^ D :=
      (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
    exact_mod_cast this

end Norm

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.lift_implies_another_property
