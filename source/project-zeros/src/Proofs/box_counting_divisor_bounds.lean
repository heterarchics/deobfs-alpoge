module
public import Proofs.bounded_rank_factorization_2

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.field_lifting_and_implicit_function
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma precompose_box_counting_inequalities {D i u m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {X X' A : Type} [Fintype A] {f : X → valuation_and_derivative_properties} {f' : X → A → valuation_and_derivative_properties}
    {n : X → A → Bool → ℕ} (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (r : X' → X) :
    subexponential_growth_ultrafilter_limit_independence D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) :=
  fun x => h (r x)

lemma monotone_in_u {p : parameter_tuple_circuit_complexity_encoding} {h u u' σ : ℕ} (H : p.parameter_constraints_modular_lift_approximations h u σ) (e : u' ≤ u) : p.parameter_constraints_modular_lift_approximations h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (by gcongr) H.2⟩

lemma card_function_type_box_counting_inequalities_3 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun

def counting_estimate_sieve {pair_of_type A : Type} [Fintype pair_of_type] (n : A → Bool → ℕ) (σ : ℕ) (a : pair_of_type → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma product_sum_bound_box_counting_inequalities {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {h i c u m m' σ : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {Z power_series_divisibility_instances pair_of_type X A₁ A₂ : Type} [Fintype Z] [Fintype power_series_divisibility_instances]
    [Fintype pair_of_type] [Fintype A₁] [Fintype A₂] {f : X → valuation_and_derivative_properties} {F₁ : X → A₁ → valuation_and_derivative_properties} {G : X × A₁ → A₂ → valuation_and_derivative_properties}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : subexponential_growth_ultrafilter_limit_independence dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D i p u m f F₁ fun _ => n₁)
    (E₂ : subexponential_growth_ultrafilter_limit_independence dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card pair_of_type * (m' + m + u * (p.m + 2)) + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h)
    (hp : p.parameter_constraints_modular_lift_approximations h (card pair_of_type * u) σ) (ρ : Z × power_series_divisibility_instances × power_series_divisibility_instances → pair_of_type → X) :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : pair_of_type → A₁, ∑ y₂ : pair_of_type → A₂,
      of_submodule (counting_estimate_sieve n₁ σ y₁ ∧ counting_estimate_sieve n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hF₁ := hF.comp_2 le_rfl (by omega) (by omega : i + 1 ≤ i + 2)
  have hF₂ := hF.comp_2 (by omega : i ≤ i + 1) (by omega) le_rfl
  have R₁ := (subexponential_growth_ultrafilter_limit_independence.prod_finite fun t => precompose_box_counting_inequalities E₁ fun q : Z × power_series_divisibility_instances × power_series_divisibility_instances => ρ q t).rw (h := h) (c := c) hF₁
    (by nlinarith [Nat.zero_le (card pair_of_type * m')]) hp
  have hn : ∀ q : Z × power_series_divisibility_instances × power_series_divisibility_instances, ∑ y₁ : pair_of_type → A₁, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (of_submodule (counting_estimate_sieve n₁ σ y₁) : valuation_and_derivative_properties) ≤ 2 ^ (card pair_of_type * m') := by
    intro q
    calc ∑ y₁ : pair_of_type → A₁, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (of_submodule (counting_estimate_sieve n₁ σ y₁) : valuation_and_derivative_properties) ≤ ∑ y_sum_var : pair_of_type → A₁, (1 : ℝ) :=
          sum_le_sum fun y _ => unit_norm_leq_one _
      _ = card (pair_of_type → A₁) := by simp
      _ ≤ 2 ^ (card pair_of_type * m') := by
          rw [card_function_type_box_counting_inequalities_3, mul_comm, pow_mul]; exact_mod_cast Nat.pow_le_pow_left hA _
  have E₂' := (subexponential_growth_ultrafilter_limit_independence.prod_finite fun t => precompose_box_counting_inequalities E₂ fun x : (Z × power_series_divisibility_instances × power_series_divisibility_instances) × (pair_of_type → A₁) => (ρ x.1 t, x.2 t)).derivative_region
    (fun _ y₁ => of_submodule (counting_estimate_sieve n₁ σ y₁)) (fun q y₁ => (q, y₁))
    (fun _ y₁ => by unfold of_submodule; split_ifs; exacts [by exact_mod_cast support_in_range.support_in_interval_coe_int (1 : ℤ), support_in_range.zero_2]) hn
  have R₂ := E₂'.rw (h := h) (c := c) hF₂ (by nlinarith) hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  simp only [counting_estimate_sieve, ← mul_assoc, prop_to_field_indicator_mul, and_comm]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.field_lifting_and_implicit_function
