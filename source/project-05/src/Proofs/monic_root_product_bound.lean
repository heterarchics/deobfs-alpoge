module
public import Proofs.lagrange_interpolation_setup

@[expose] public section

open scoped BigOperators
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial

theorem monic_root_power_expansion {R : Type*} [CommRing R] {P : R[X]} (hP : P.Monic) {x : R}
    (hx : P.eval x = 0) : x ^ P.natDegree = -∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k := by
  rw [hP.as_sum] at hx
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at hx
  exact eq_neg_of_add_eq_zero_left hx

theorem prod_linear_factors_degree_bound {R ι : Type*} [CommRing R] [Fintype ι] (y : ι → R) :
    (∏ i, (X - C (y i))).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le (s := Finset.univ) (f := fun i => X - C (y i))).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun i _ => natDegree_X_sub_C_le (y i)).trans ?_
  simp

theorem prod_linear_factors_vanishes {R ι : Type*} [CommRing R] [Fintype ι] (y : ι → R) (j : ι) :
    (∏ i, (X - C (y i))).eval (y j) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

theorem filtration_product_bound_instance : filtration_product_bound_local_embedding_approximation := by
  intro K S _ _ _ algebraic_dependence_decomposition η ι _ _ y hmono h1 hmul h_deg hbase b k μ hb
  classical
  have key : ∀ m, ∀ μ : η → ℕ, ∑ a, μ a = m → ∑ i, ∏ a, y a i ^ μ a ∈ algebraic_dependence_decomposition (m + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro μ hm
      by_cases h_j_bound_5 : ∀ a, μ a < (∏ i, (X - C (y a i))).natDegree
      · exact hmono (by omega : 1 ≤ m + 1)
          (hbase μ fun a => (h_j_bound_5 a).trans_le (prod_linear_factors_degree_bound (y a)))
      push Not at h_j_bound_5
      obtain ⟨a, ha⟩ := h_j_bound_5
      obtain ⟨P, h_p_def_3⟩ : ∃ P, P = ∏ i, (X - C (y a i)) := ⟨_, rfl⟩
      rw [← h_p_def_3] at ha
      have hP : P.Monic := h_p_def_3 ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y a i)
      have h_main_bound_2 : ∀ i, y a i ^ P.natDegree =
          -∑ k ∈ Finset.range P.natDegree, P.coeff k * y a i ^ k := fun i =>
        monic_root_power_expansion hP (h_p_def_3 ▸ prod_linear_factors_vanishes (y a) i)
      obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d := ⟨_, rfl⟩
      rw [hd] at ha h_main_bound_2
      have existence_special_eigenvector : ∀ i, y a i ^ μ a = -∑ k ∈ Finset.range d, P.coeff k * y a i ^ (μ a - d + k) := by
        intro i
        have e : μ a = (μ a - d) + d := (Nat.sub_add_cancel ha).symm
        conv_lhs => rw [e]
        rw [pow_add, h_main_bound_2 i, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_add]
        ring
      have h_c_times_e_ne_zero : ∀ i, ∏ a', y a' i ^ μ a' = y a i ^ μ a * ∏ x ∈ Finset.univ.erase a, y x i ^ μ x :=
        fun i => (Finset.mul_prod_erase Finset.univ (fun a' => y a' i ^ μ a') (Finset.mem_univ a)).symm
      have H_product_rule : ∀ v i, ∏ a', y a' i ^ Function.update μ a v a' =
          y a i ^ v * ∏ x ∈ Finset.univ.erase a, y x i ^ μ x := by
        intro v i
        rw [← Finset.mul_prod_erase Finset.univ (fun a' => y a' i ^ Function.update μ a v a')
          (Finset.mem_univ a)]
        simp only [Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      have sum_abs_nonneg : ∑ a', μ a' = μ a + ∑ x ∈ Finset.univ.erase a, μ x :=
        (Finset.add_sum_erase Finset.univ μ (Finset.mem_univ a)).symm
      have hsum : ∀ v, ∑ a', Function.update μ a v a' = v + ∑ x ∈ Finset.univ.erase a, μ x := by
        intro v
        rw [← Finset.add_sum_erase Finset.univ (Function.update μ a v) (Finset.mem_univ a),
          Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [Finset.sum_congr rfl fun i _ => h_c_times_e_ne_zero i]
      simp only [existence_special_eigenvector, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine neg_mem (Submodule.sum_mem _ fun j hj => ?_)
      have hj' : j < d := Finset.mem_range.mp hj
      have e : ∑ i, P.coeff j * y a i ^ (μ a - d + j) * ∏ x ∈ Finset.univ.erase a, y x i ^ μ x =
          P.coeff j * ∑ i, ∏ a', y a' i ^ Function.update μ a (μ a - d + j) a' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [H_product_rule]
        ring
      rw [e]
      have hlt : ∑ a', Function.update μ a (μ a - d + j) a' < m := by rw [hsum]; omega
      have hT := hmono (show ∑ a', Function.update μ a (μ a - d + j) a' + 1 ≤ m by omega)
        (ih _ hlt _ rfl)
      have hc : P.coeff j ∈ algebraic_dependence_decomposition 1 := by rw [h_p_def_3]; exact h_deg a j
      have := hmul 1 m (Submodule.mul_mem_mul hc hT)
      rwa [add_comm] at this
  rw [← Finset.mul_sum, add_assoc]
  exact hmul k _ (Submodule.mul_mem_mul hb (key _ μ rfl))

end bounded_height_framework.height_bound_implications.Loc
