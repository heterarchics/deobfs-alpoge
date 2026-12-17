module
public import Proofs.algebraic_independence_bounding_2

public section

namespace bounded_height_framework.V.algebraic_independence_bounding
open NumberField

private theorem condition_monotone_in_params {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : number_field_smoothness d ι κ n s k J₀ Q) (left_kernel_of_one_minus_eps : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : number_field_smoothness d ι κ n s k J₁ Q₁ := by
  intro F _ _ hd J z ρ u g τ γ M h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hdisc : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  refine h F hd J z ρ u g τ γ M ((Nat.cast_le.2 left_kernel_of_one_minus_eps).trans h1)
    ((mul_le_mul_of_nonneg_right hQ' hdisc).trans h2) h3
    (fun i => ⟨(h4 i).1, fun a => ?_, (h4 i).2.2⟩) h5 reduction_coordinate_height_dichotomy h7
  exact (mul_le_mul_of_nonneg_right hQ' (Real.log_nonneg (le_max_left _ _))).trans ((h4 i).2.1 a)

private theorem product_bound_algebraic_independence_bounding (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (k : ℕ) :
    (B (combined_degree_bound_bounded_height_framework k) + 1) * (combined_degree_bound_bounded_height_framework k + 1) ≤ tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework k :=
  (Finset.single_le_sum (f := fun j => (B (combined_degree_bound_bounded_height_framework j) + 1) * (combined_degree_bound_bounded_height_framework j + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)

theorem tower_bound_properties_main : tower_bound_monotonicity := by
  intro B combined_degree_bound_bounded_height_framework hB hO
  refine ⟨⟨fun a b hab => Nat.add_le_add ?_ ?_, fun b => Nat.le_add_right _ _⟩, ?_⟩
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  intro d ι κ _ _ n s k h1 h2 hd hn hnk hs
  have degree_le_2 : k * k ≤ combined_degree_bound_bounded_height_framework k := (sq k).symm.le.trans (hO.1 k)
  have hk : k ≤ combined_degree_bound_bounded_height_framework k := (Nat.le_mul_self k).trans degree_le_2
  have hc := hO.2 d ι κ n s k _ _ h1 h2 hd hn hnk hs
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 hd).trans degree_le_2)
      (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 hd).trans degree_le_2)
      (by rw [Fintype.card_unit]; omega) hn (hnk.trans hk) (hs.trans hk))
  have hb := product_bound_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework k
  exact condition_monotone_in_params hc (le_trans (by nlinarith) hb)
    ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hb)

end bounded_height_framework.V.algebraic_independence_bounding
