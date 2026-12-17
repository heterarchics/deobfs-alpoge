module
public import Proofs.bounded_rank_factorization_2

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.matrix_reduction_relation
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma precompose_box_counting_inequalities {D i u m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {X X' A : Type} [Fintype A] {f : X → p_adic_condition} {f' : X → A → p_adic_condition}
    {n : X → A → Bool → ℕ} (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (r : X' → X) :
    subexponential_growth_ultrafilter_limit_independence D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) :=
  fun x => h (r x)

lemma monotone_in_u {p : parameter_tuple_circuit_complexity_encoding} {h u u' σ : ℕ} (H : p.parameter_constraints_modular_lift_approximations h u σ) (e : u' ≤ u) : p.parameter_constraints_modular_lift_approximations h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (by gcongr) H.2⟩

lemma card_function_type_box_counting_inequalities_3 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun

def counting_estimate_sieve {integral_matrix A : Type} [Fintype integral_matrix] (n : A → Bool → ℕ) (σ : ℕ) (a : integral_matrix → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma product_sum_bound_box_counting_inequalities {period_domain_seminorm_axiom_bundle : Frame} {h i c u m m' σ : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {Z divisibility_data integral_matrix X A₁ A₂ : Type} [Fintype Z] [Fintype divisibility_data]
    [Fintype integral_matrix] [Fintype A₁] [Fintype A₂] {f : X → p_adic_condition} {F₁ : X → A₁ → p_adic_condition} {G : X × A₁ → A₂ → p_adic_condition}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : subexponential_growth_ultrafilter_limit_independence period_domain_seminorm_axiom_bundle.D i p u m f F₁ fun _ => n₁)
    (E₂ : subexponential_growth_ultrafilter_limit_independence period_domain_seminorm_axiom_bundle.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : period_domain_seminorm_axiom_bundle.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card integral_matrix * (m' + m + u * (p.m + 2)) + period_domain_seminorm_axiom_bundle.s ≤ h)
    (hp : p.parameter_constraints_modular_lift_approximations h (card integral_matrix * u) σ) (ρ : Z × divisibility_data × divisibility_data → integral_matrix → X) :
    is_morphism_data period_domain_seminorm_axiom_bundle h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : integral_matrix → A₁, ∑ y₂ : integral_matrix → A₂,
      lift_equiv (counting_estimate_sieve n₁ σ y₁ ∧ counting_estimate_sieve n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hF₁ := hF.sub_2 le_rfl (by omega) (by omega : i + 1 ≤ i + 2)
  have hF₂ := hF.sub_2 (by omega : i ≤ i + 1) (by omega) le_rfl
  have R₁ := (subexponential_growth_ultrafilter_limit_independence.height_prod_le fun t => precompose_box_counting_inequalities E₁ fun q : Z × divisibility_data × divisibility_data => ρ q t).rw (h := h) (c := c) hF₁
    (by nlinarith [Nat.zero_le (card integral_matrix * m')]) hp
  have hn : ∀ q : Z × divisibility_data × divisibility_data, ∑ y₁ : integral_matrix → A₁, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (lift_equiv (counting_estimate_sieve n₁ σ y₁) : p_adic_condition) ≤ 2 ^ (card integral_matrix * m') := by
    intro q
    calc ∑ y₁ : integral_matrix → A₁, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (lift_equiv (counting_estimate_sieve n₁ σ y₁) : p_adic_condition) ≤ ∑ y_sum_var : integral_matrix → A₁, (1 : ℝ) :=
          sum_le_sum fun y _ => unit_norm_leq_one _
      _ = card (integral_matrix → A₁) := by simp
      _ ≤ 2 ^ (card integral_matrix * m') := by
          rw [card_function_type_box_counting_inequalities_3, mul_comm, pow_mul]; exact_mod_cast Nat.pow_le_pow_left hA _
  have E₂' := (subexponential_growth_ultrafilter_limit_independence.height_prod_le fun t => precompose_box_counting_inequalities E₂ fun x : (Z × divisibility_data × divisibility_data) × (integral_matrix → A₁) => (ρ x.1 t, x.2 t)).derivative_region
    (fun _ y₁ => lift_equiv (counting_estimate_sieve n₁ σ y₁)) (fun q y₁ => (q, y₁))
    (fun _ y₁ => by unfold lift_equiv; split_ifs; exacts [by exact_mod_cast central_idempotent_structure.val_int_int_cast (1 : ℤ), central_idempotent_structure.integrable_zero_2]) hn
  have R₂ := E₂'.rw (h := h) (c := c) hF₂ (by nlinarith) hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  simp only [counting_estimate_sieve, ← mul_assoc, prop_to_field_indicator_mul, and_comm]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.matrix_reduction_relation
