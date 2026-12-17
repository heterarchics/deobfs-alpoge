module
public import Proofs.weighted_bilinear_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2

private theorem nonarchimedean_sum_bound_derivation_height_bounds {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {ι : Type}
    (t : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ t, w (f i) ≤ C) : w (∑ i ∈ t, f i) ≤ C := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hC
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw _ _).trans (sup_le (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem determinant_like_identity {F : Type} [Field F] {A : Type} [Fintype A] (s s' α β : A → F) :
    (∑ a, α a * s a) * (∑ b, β b * s' b) - (∑ b, β b * s b) * (∑ a, α a * s' a) =
      ∑ a, ∑ b, α a * β b * (s a * s' b - s' a * s b) := by
  have hswap : (∑ b, β b * s b) * (∑ a, α a * s' a) = ∑ a, ∑ b, β b * s b * (α a * s' a) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [hswap, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem main_theorem_4 : nonarchimedean_determinant_bound_derivation_height_bounds := by
  intro F _ w hw A _ s s' α β μ κ κ' hμ hκ hκ' hW hα hβ
  rw [determinant_like_identity]
  refine nonarchimedean_sum_bound_derivation_height_bounds w hw _ _ (by positivity) fun a _ =>
    nonarchimedean_sum_bound_derivation_height_bounds w hw _ _ (by positivity) fun b _ => ?_
  rw [map_mul, map_mul]
  exact mul_le_mul (mul_le_mul (hα a) (hβ b) (w.nonneg _) hκ) (hW a b) (w.nonneg _) (mul_nonneg hκ hκ')

end bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2
