import Proofs.dual_number_product_coeff

section

noncomputable section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results

namespace nonarchimedean_beta_bound

open Polynomial

variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

def all_coeffs_bounded_by_one (p : F[X]) : Prop := ∀ n, w (p.coeff n) ≤ 1

variable {w}

theorem max_coeff_sum_le (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i ∈ s, w (f i) ≤ x) : w (∑ i ∈ s, f i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans (sup_le (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem fin_sum_truncation (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 < x)
    (h : ∀ i ∈ s, w (f i) < x) : w (∑ i ∈ s, f i) < x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans_lt (sup_lt_iff.2 ⟨h c (Finset.mem_insert_self c s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩)

theorem le_supr_of_le_singleton (hw : IsNonarchimedean w) (x y : F) : w (x - y) ≤ w x ⊔ w y := by
  have h := hw x (-y)
  rwa [← sub_eq_add_neg, w.map_neg] at h

theorem val_le_one_of_finset_prod {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    w (∏ i ∈ s, f i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun i _ => w.nonneg _) h

theorem val_le_e_of_finset_prod_diff (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (x y : ι → F) {e : ℝ}
    (he : 0 ≤ e) (hx : ∀ i ∈ s, w (x i) ≤ 1) (hy : ∀ i ∈ s, w (y i) ≤ 1)
    (hxy : ∀ i ∈ s, w (x i - y i) ≤ e) : w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert c s hc ih =>
    have hs : ∀ i ∈ s, i ∈ insert c s := fun i hi => Finset.mem_insert_of_mem hi
    have hc' := Finset.mem_insert_self c s
    rw [Finset.prod_insert hc, Finset.prod_insert hc]
    have key : x c * ∏ i ∈ s, x i - y c * ∏ i ∈ s, y i =
        x c * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x c - y c) * ∏ i ∈ s, y i := by ring
    rw [key]
    refine (hw _ _).trans (sup_le ?_ ?_)
    · rw [map_mul]
      calc w (x c) * w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ 1 * e :=
            mul_le_mul (hx c hc') (ih (fun i hi => hx i (hs i hi)) (fun i hi => hy i (hs i hi))
              (fun i hi => hxy i (hs i hi))) (w.nonneg _) zero_le_one
        _ = e := one_mul e
    · rw [map_mul]
      calc w (x c - y c) * w (∏ i ∈ s, y i) ≤ e * 1 :=
            mul_le_mul (hxy c hc') (val_le_one_of_finset_prod s y fun i hi => hy i (hs i hi)) (w.nonneg _) he
        _ = e := mul_one e

theorem all_coeffs_bounded_by_one.mul (hw : IsNonarchimedean w) {p r : F[X]} (hp : all_coeffs_bounded_by_one w p)
    (hr : all_coeffs_bounded_by_one w r) : all_coeffs_bounded_by_one w (p * r) := by
  intro n
  rw [coeff_mul]
  refine max_coeff_sum_le hw _ _ zero_le_one fun x _ => ?_
  rw [map_mul]
  calc w (p.coeff x.1) * w (r.coeff x.2) ≤ 1 * 1 :=
        mul_le_mul (hp _) (hr _) (w.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem all_coeffs_bounded_by_one.sub_2 (hw : IsNonarchimedean w) {p r : F[X]} (hp : all_coeffs_bounded_by_one w p)
    (hr : all_coeffs_bounded_by_one w r) : all_coeffs_bounded_by_one w (p - r) := fun n => by
  rw [coeff_sub]
  exact (le_supr_of_le_singleton hw _ _).trans (sup_le (hp n) (hr n))

theorem integral_poly_C {c : F} (hc : w c ≤ 1) : all_coeffs_bounded_by_one w (C c) := fun n => by
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

theorem integral_poly_X : all_coeffs_bounded_by_one w (X : F[X]) := fun n => by
  rw [coeff_X]
  split_ifs <;> simp

theorem integral_poly_prod_linear (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (z : ι → F)
    (hz : ∀ a, w (z a) ≤ 1) : all_coeffs_bounded_by_one w (∏ a ∈ s, (X - C (z a))) := by
  refine Finset.prod_induction _ (all_coeffs_bounded_by_one w) (fun p r hp hr => hp.mul hw hr) ?_
    fun a _ => integral_poly_X.sub_2 hw (integral_poly_C (hz a))
  rw [← C_1]
  exact integral_poly_C (by simp)

variable {d : ℕ}

def lagrange_like_poly (z γ : Fin d → F) : F[X] := ∑ b, C (γ b) * ∏ a ∈ Finset.univ.erase b, (X - C (z a))

theorem coeff_of_lagrange_like_poly (z γ : Fin d → F) (i : Fin d) : vandermonde_main_results.dual_product_coeff z γ i = -(lagrange_like_poly z γ).coeff i := by
  unfold vandermonde_main_results.dual_product_coeff lagrange_like_poly
  rw [coeff_neg]

theorem nat_degree_erase_prod (z : Fin d → F) (b : Fin d) :
    (∏ a ∈ Finset.univ.erase b, (X - C (z a))).natDegree = d - 1 := by
  rw [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C (z a)]
  simp [Finset.card_erase_of_mem]

theorem coeff_d_minus_one_of_lagrange_like (z γ : Fin d → F) : (lagrange_like_poly z γ).coeff (d - 1) = ∑ b, γ b := by
  rw [lagrange_like_poly, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_C_mul, ← nat_degree_erase_prod z b,
    (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C (z a)).coeff_natDegree, mul_one]

theorem coeff_above_degree_zero (z γ : Fin d → F) {n : ℕ} (hn : d ≤ n) :
    (lagrange_like_poly z γ).coeff n = 0 := by
  rw [lagrange_like_poly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := b.pos
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [nat_degree_erase_prod]; omega), mul_zero]

theorem integral_poly_lagrange_like {z γ : Fin d → F} (h : ∀ i, w (vandermonde_main_results.dual_product_coeff z γ i) ≤ 1) :
    all_coeffs_bounded_by_one w (lagrange_like_poly z γ) := fun n => by
  by_cases hn : n < d
  · have := h ⟨n, hn⟩
    rwa [coeff_of_lagrange_like_poly, w.map_neg] at this
  · rw [coeff_above_degree_zero z γ (not_lt.1 hn)]
    simp

theorem lagrange_like_mul_linear_identity (z γ : Fin d → F) (c : F) :
    lagrange_like_poly z (fun b => γ b * (z b - c)) =
      (X - C c) * lagrange_like_poly z γ - C (∑ b, γ b) * ∏ a, (X - C (z a)) := by
  simp only [lagrange_like_poly, Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun a => X - C (z a)) (Finset.mem_univ b)]
  simp only [map_mul, map_sub]
  ring

def modified_gamma (z β : Fin d → F) (U : Finset (Fin d)) (b : Fin d) : F := β b * ∏ c ∈ U, (z b - z c)

theorem integral_poly_modified_gamma (hw : IsNonarchimedean w) {z β : Fin d → F} (hz : ∀ a, w (z a) ≤ 1)
    (hβ : all_coeffs_bounded_by_one w (lagrange_like_poly z β)) (U : Finset (Fin d)) :
    all_coeffs_bounded_by_one w (lagrange_like_poly z (modified_gamma z β U)) := by
  induction U using Finset.induction_on with
  | empty =>
    have e : modified_gamma z β ∅ = β := funext fun b => by simp [modified_gamma]
    rw [e]
    exact hβ
  | insert c U hc ih =>
    have e : modified_gamma z β (insert c U) = fun b => modified_gamma z β U b * (z b - z c) := by
      funext b
      simp only [modified_gamma, Finset.prod_insert hc]
      ring
    rw [e, lagrange_like_mul_linear_identity, ← coeff_d_minus_one_of_lagrange_like]
    exact ((integral_poly_X.sub_2 hw (integral_poly_C (hz c))).mul hw ih).sub_2 hw
      ((integral_poly_C (ih _)).mul hw (integral_poly_prod_linear hw _ z hz))

theorem nonarchimedean_norm_sum_lower_bound (hw : IsNonarchimedean w) {x y : F} {m : ℝ} (hx : w x = m) (hy : w y < m) :
    m ≤ w (x + y) := by
  have h := hw (x + y) (-y)
  rw [add_neg_cancel_right, w.map_neg, hx] at h
  rcases le_sup_iff.1 h with h | h
  · exact h
  · exact absurd h (not_le.2 hy)

end nonarchimedean_beta_bound

open nonarchimedean_beta_bound in
theorem nonarchimedean_norm_sum_lower_bound_ref : vandermonde_main_results.nonarchimedean_beta_bound := by
  intro F _ w d q z β hw hq hn hz hs hβ a
  by_contra hlt
  have hM : q ≤ w (β a) := not_lt.1 hlt
  have zero_character_bounded_denominator : 0 < q := one_pos.trans hq
  have omega1_relation : 0 < w (β a) := zero_character_bounded_denominator.trans_le hM
  set U := Finset.univ.filter (fun c => ¬ w (z c - z a) < 1) with hU
  set N := Finset.univ.filter (fun b => w (z b - z a) < 1) with hN
  have hint : w (∑ b, modified_gamma z β U b) ≤ 1 := by
    rw [← coeff_d_minus_one_of_lagrange_like]
    exact integral_poly_modified_gamma hw hz (integral_poly_lagrange_like hs) U _
  have hsupp : ∑ b, modified_gamma z β U b = ∑ b ∈ N, modified_gamma z β U b := by
    rw [hN, Finset.sum_filter_of_ne]
    intro b _ hb
    by_contra hb'
    exact hb (mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'⟩) (sub_self _)))
  have hfac : w (∏ c ∈ U, (z a - z c)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun c hc => ?_
    have hc' : ¬ w (z c - z a) < 1 := (Finset.mem_filter.1 hc).2
    refine le_antisymm ((le_supr_of_le_singleton hw _ _).trans (sup_le (hz a) (hz c))) ?_
    rw [w.map_sub]
    exact not_lt.1 hc'
  have h_sum_bound_2 : ∀ b ∈ N, w (modified_gamma z β U b - β a * ∏ c ∈ U, (z a - z c)) < w (β a) := by
    intro b hb
    have hb' : w (z b - z a) < 1 := (Finset.mem_filter.1 hb).2
    have split : modified_gamma z β U b - β a * ∏ c ∈ U, (z a - z c) =
        (β b - β a) * ∏ c ∈ U, (z b - z c) +
          β a * (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) := by
      simp only [modified_gamma]
      ring
    rw [split]
    refine (hw _ _).trans_lt (sup_lt_iff.2 ⟨?_, ?_⟩)
    · rw [map_mul]
      calc w (β b - β a) * w (∏ c ∈ U, (z b - z c)) ≤ w (β b - β a) * 1 :=
            mul_le_mul_of_nonneg_left (val_le_one_of_finset_prod _ _ fun c _ =>
              (le_supr_of_le_singleton hw _ _).trans (sup_le (hz b) (hz c))) (w.nonneg _)
        _ = w (β b - β a) := mul_one _
        _ ≤ q * w (z b - z a) := hβ b a
        _ < q := mul_lt_of_lt_one_right zero_character_bounded_denominator hb'
        _ ≤ w (β a) := hM
    · rw [map_mul]
      have hd : w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (z b - z a) :=
        val_le_e_of_finset_prod_diff hw U _ _ (w.nonneg _)
          (fun c _ => (le_supr_of_le_singleton hw _ _).trans (sup_le (hz b) (hz c)))
          (fun c _ => (le_supr_of_le_singleton hw _ _).trans (sup_le (hz a) (hz c)))
          (fun c _ => by rw [sub_sub_sub_cancel_right])
      calc w (β a) * w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (β a) * w (z b - z a) :=
            mul_le_mul_of_nonneg_left hd (w.nonneg _)
        _ < w (β a) * 1 := mul_lt_mul_of_pos_left hb' omega1_relation
        _ = w (β a) := mul_one _
  have haN : a ∈ N := by simp [hN]
  have hcard : w (N.card : F) = 1 :=
    hn _ (Finset.card_pos.2 ⟨a, haN⟩) ((Finset.card_filter_le _ _).trans (by simp))
  have hsplit : ∑ b ∈ N, modified_gamma z β U b = (N.card : F) * (β a * ∏ c ∈ U, (z a - z c)) +
      ∑ b ∈ N, (modified_gamma z β U b - β a * ∏ c ∈ U, (z a - z c)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have log_bound : w (β a) ≤ w (∑ b, modified_gamma z β U b) := by
    rw [hsupp, hsplit]
    refine nonarchimedean_norm_sum_lower_bound hw ?_ (fin_sum_truncation hw _ _ omega1_relation h_sum_bound_2)
    rw [map_mul, map_mul, hcard, hfac, one_mul, mul_one]
  linarith

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results
