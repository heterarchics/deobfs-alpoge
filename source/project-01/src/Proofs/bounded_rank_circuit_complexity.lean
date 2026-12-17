module

public import Proofs.bounded_rank_factorization_2

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.matrix_reduction_relation
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma precompose_masking_complexity_framework {D i u m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {X X' A : Type} [Fintype A] {f : X → weight_data} {f' : X → A → weight_data}
    {n : X → A → Bool → ℕ} (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (r : X' → X) :
    subexponential_growth_ultrafilter_limit_independence D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma predicate_monotone_in_upper_bound {p : parameter_tuple_circuit_complexity_encoding} {h u u' σ : ℕ} (H : p.tendsto_cubic_bound h u σ) (e : u' ≤ u) : p.tendsto_cubic_bound h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩

lemma card_function_type_box_counting_inequalities_2 (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun (α := A) (β := B)

def counting_estimate_sieve {bounded_valuation_growth A : Type} [Fintype bounded_valuation_growth] (n : A → Bool → ℕ) (σ : ℕ) (a : bounded_valuation_growth → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma product_sum_bound_under_flatness {dual_basis_structure_galois_valuation_descent : Frame} {h i c u m m' σ : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {Z theta_function_transformation_theta_function_analytic_lattice bounded_valuation_growth X A₁ A₂ : Type} [Fintype Z] [Fintype theta_function_transformation_theta_function_analytic_lattice]
    [Fintype bounded_valuation_growth] [Fintype A₁] [Fintype A₂] {f : X → weight_data} {F₁ : X → A₁ → weight_data} {G : X × A₁ → A₂ → weight_data}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : subexponential_growth_ultrafilter_limit_independence dual_basis_structure_galois_valuation_descent.D i p u m f F₁ fun _ => n₁)
    (E₂ : subexponential_growth_ultrafilter_limit_independence dual_basis_structure_galois_valuation_descent.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card bounded_valuation_growth * (m' + m + u * (p.m + 2)) + dual_basis_structure_galois_valuation_descent.s ≤ h)
    (hp : p.tendsto_cubic_bound h (card bounded_valuation_growth * u) σ) (ρ : Z × theta_function_transformation_theta_function_analytic_lattice × theta_function_transformation_theta_function_analytic_lattice → bounded_valuation_growth → X) :
    rank_approximation_property dual_basis_structure_galois_valuation_descent h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : bounded_valuation_growth → A₁, ∑ y₂ : bounded_valuation_growth → A₂,
      is_unit_of_is_unit_submodule (counting_estimate_sieve n₁ σ y₁ ∧ counting_estimate_sieve n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hc' : c + (card bounded_valuation_growth * m' + card bounded_valuation_growth * m) + card bounded_valuation_growth * u * (p.m + 2) + dual_basis_structure_galois_valuation_descent.s ≤ h := by
    rw [mul_add, mul_add, ← mul_assoc] at hc; omega
  have weighted_summable_submodule : dual_basis_structure_galois_valuation_descent.Flat i (i + 1) h := hF.sub_2 le_rfl (by omega) (by omega)
  have zmod_two : dual_basis_structure_galois_valuation_descent.Flat (i + 1) (i + 1 + 1) h := hF.sub_2 (by omega) (by omega) le_rfl
  have R₁ := (subexponential_growth_ultrafilter_limit_independence.prod_2 fun t : bounded_valuation_growth => precompose_masking_complexity_framework E₁ fun x => ρ x t).rw (h := h) (c := c) weighted_summable_submodule (by omega) hp
  have hn : ∀ _ : Z × theta_function_transformation_theta_function_analytic_lattice × theta_function_transformation_theta_function_analytic_lattice, ∑ y₁ : bounded_valuation_growth → A₁, hermitian_norm dual_basis_structure_galois_valuation_descent.D (is_unit_of_is_unit_submodule (counting_estimate_sieve n₁ σ y₁)) ≤ 2 ^ (card bounded_valuation_growth * m') := fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => weight_valuation_le_one _).trans ?_
    rw [card_univ, card_function_type_box_counting_inequalities_2, nsmul_one, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂ := ((subexponential_growth_ultrafilter_limit_independence.prod_2 fun t : bounded_valuation_growth => precompose_masking_complexity_framework E₂ fun x : bounded_valuation_growth → X × A₁ => x t).derivative_region
    (fun _ y₁ => is_unit_of_is_unit_submodule (counting_estimate_sieve n₁ σ y₁)) (fun x y₁ t => (ρ x t, y₁ t)) (fun _ _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain) hn).rw
    (h := h) (c := c) zmod_two hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc, prop_to_field_indicator_mul, and_comm]
  rfl

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.matrix_reduction_relation
