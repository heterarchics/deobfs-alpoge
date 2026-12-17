module
public import Proofs.coprime_factorization_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem filter_coeff_bound_membership {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] {n : ℕ} {Q : computable_with_exp_bound K (fun _ : ι => n)} {x : ℕ}
    (h : Q ∈ (graded_ideal_generator p (fun _ : ι => n) K n Finset.univ).F x) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((x : ℝ) * p / (p : ℝ) ^ n) := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := (valuation_weight_filtration.weight_filtration_mem_iff.1 h) a ha
  rw [valuation_weight_filtration.weight_nat_to_int_cast (w := indicator_nonneg_real p n (Finset.univ : Finset ι))] at h1
  have h2 : (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset ι)) a : ℝ) ≤ x := by exact_mod_cast h1
  have h3 := weight_finsupp_identity (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have hi : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := by funext l; simp [indicator_function_graded_ideal_witt_constructions]
  rw [hi] at h3
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hp0 : (0 : ℝ) ≤ p := by positivity
  rw [le_div_iff₀ hp, ← h3]
  exact mul_le_mul_of_nonneg_right h2 hp0

private theorem verschieben_satisfies_ideal {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l : ι) (i : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => n) K n Finset.univ) 1 i (teichm_ller_lift p (fun _ : ι => n) K l) := by
  have h := graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => n) (K := K) (n := n) Finset.univ l i
  simpa using h

theorem product_basis_coeff_filtration_bound {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l l' : ι) (e i : ℕ) :
    ((teichm_ller_lift p (fun _ : ι => n) K l) ^ e * teichm_ller_lift p (fun _ : ι => n) K l').coeff i ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hx := (((verschieben_satisfies_ideal (K := K) (p := p) n l i).pow e).mul (verschieben_satisfies_ideal (K := K) (p := p) n l' i)) i le_rfl
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert filter_coeff_bound_membership hx using 2
  push_cast; ring

theorem difference_basis_coeff_filtration_bound {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [CommRing K] (n : ℕ) (l₀ l l' : ι) (e i : ℕ) :
    (teichm_ller_lift p (fun _ : ι => n) K l₀ - (teichm_ller_lift p (fun _ : ι => n) K l) ^ e * teichm_ller_lift p (fun _ : ι => n) K l').coeff i ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hW := ((verschieben_satisfies_ideal (K := K) (p := p) n l i).pow e).mul (verschieben_satisfies_ideal (K := K) (p := p) n l' i)
  have h0 := (verschieben_satisfies_ideal (K := K) (p := p) n l₀ i).mono (valuation_weight_filtration.weight_filtration_monotone _)
    (show (1 : ℤ) ≤ (e : ℤ) * 1 + 1 by omega)
  have hx := (h0.add hW.int_neg_primrec) i le_rfl
  rw [← sub_eq_add_neg] at hx
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert filter_coeff_bound_membership hx using 2
  push_cast; ring

theorem monomial_mul_filtration_cancellation {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) {a : grid_index_type dep} {Q : computable_with_exp_bound K dep} {γ : ℝ}
    (h : monomial a 1 * Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  have hab : a + b ∈ (monomial a 1 * Q).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 hb
  have h1 := mem_closed_sublevel_iff.1 h _ hab
  rw [weighted_sum_additive_in_finsupp (p := p)] at h1
  linarith [finsupp_nonneg_degree_nonneg (p := p) hω a]

end bounded_height_framework.diophantine_approximation_bounds_2
