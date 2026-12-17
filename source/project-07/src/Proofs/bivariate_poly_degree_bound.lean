module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace bivariate_poly_equivalence.bivariate_poly_equivalence_2

open MvPolynomial
open scoped Polynomial

variable {K : Type*} [Field K]

theorem bivariate_swap_coeff_symm (p : K[X][X]) (j k : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff j).coeff k = (p.coeff k).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg]
    | monomial m r =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = k <;> simp [Polynomial.coeff_monomial, hm, hn]

theorem map_C_minus_C_natDegree (c : K[X]) :
    (c.map Polynomial.C - Polynomial.C c).natDegree = c.natDegree := by
  rw [Polynomial.natDegree_sub_C,
    Polynomial.natDegree_map_eq_of_injective (Polynomial.C_injective) c]

theorem divisibility_degree_bound {Φ : K[X][X]} {c : K[X]} {i : ℕ}
    (hi : Φ.coeff i = c) (hc : 0 < c.natDegree)
    (hdvd : Φ ∣ c.map Polynomial.C - Polynomial.C c) : c.natDegree ≤ Φ.natDegree := by
  classical
  set D : K[X][X] := c.map Polynomial.C - Polynomial.C c with hD
  obtain ⟨χ, hχ⟩ := hdvd
  have total_deg_le_d : D.natDegree = c.natDegree := map_C_minus_C_natDegree c
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hlc : c.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hc0
  have leading_coeff_eq_2 : D.leadingCoeff = Polynomial.C c.leadingCoeff := by
    rw [Polynomial.leadingCoeff, total_deg_le_d, hD, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (Nat.pos_iff_ne_zero.mp hc), sub_zero, Polynomial.coeff_map]
    rfl
  have hD0 : D ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at total_deg_le_d; omega
  have h_pow : Polynomial.Bivariate.swap D = -D := by
    rw [hD, map_sub, Polynomial.Bivariate.swap_C, Polynomial.Bivariate.swap_map_C, neg_sub]
  have phi_zero : Φ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have h_embed_exists : χ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have h_swap_ne_zero : Polynomial.Bivariate.swap Φ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne phi_zero
  have swap_ne_zero : Polynomial.Bivariate.swap χ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne h_embed_exists
  have nat_degree_le_swap : c.natDegree ≤ (Polynomial.Bivariate.swap Φ).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    intro h
    have := congrArg (fun q : K[X] => q.coeff i) h
    simp only [bivariate_swap_coeff_symm, hi, Polynomial.coeff_zero] at this
    exact hlc this
  have H_product_rule : Polynomial.Bivariate.swap D =
      Polynomial.Bivariate.swap Φ * Polynomial.Bivariate.swap χ := by
    rw [hχ, map_mul]
  have h_deg_eq := congrArg Polynomial.natDegree H_product_rule
  rw [Polynomial.natDegree_mul h_swap_ne_zero swap_ne_zero, h_pow, Polynomial.natDegree_neg, total_deg_le_d] at h_deg_eq
  have swap_nat_degree : (Polynomial.Bivariate.swap χ).natDegree = 0 := by omega
  set w := (Polynomial.Bivariate.swap χ).coeff 0 with hw
  have h_chi_sq_eq_one : Polynomial.Bivariate.swap χ = Polynomial.C w :=
    Polynomial.eq_C_of_natDegree_eq_zero swap_nat_degree
  have hw0 : w ≠ 0 := by
    intro h; rw [h, map_zero] at h_chi_sq_eq_one; exact swap_ne_zero h_chi_sq_eq_one
  have leading_coeff_eq := congrArg Polynomial.leadingCoeff H_product_rule
  rw [h_chi_sq_eq_one, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, h_pow,
    Polynomial.leadingCoeff_neg, leading_coeff_eq_2] at leading_coeff_eq
  have h_nat_degree_eq_2 : w.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree leading_coeff_eq
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C,
      Polynomial.natDegree_mul (Polynomial.leadingCoeff_ne_zero.mpr h_swap_ne_zero) hw0] at h1
    omega
  obtain ⟨e, he⟩ : ∃ e : K, w = Polynomial.C e := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h_nat_degree_eq_2⟩
  have he0 : e ≠ 0 := by
    intro h; rw [h, map_zero] at he; exact hw0 he
  have comp_ring_hom_eq_2 : χ = Polynomial.C (Polynomial.C e) := by
    rw [← Polynomial.Bivariate.swap_swap_apply χ, h_chi_sq_eq_one, he, Polynomial.Bivariate.swap_C_C]
  have hfin := congrArg Polynomial.natDegree hχ
  rw [comp_ring_hom_eq_2, Polynomial.natDegree_mul_C (by simpa using he0), total_deg_le_d] at hfin
  exact hfin.le

end bivariate_poly_equivalence.bivariate_poly_equivalence_2

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
