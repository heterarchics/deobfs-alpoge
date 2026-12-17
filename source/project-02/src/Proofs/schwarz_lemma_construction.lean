module
public import Proofs.valuation_decomposition_cells
public import Proofs.homogeneous_derivation_gluing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.conditional_derivative_property
open MvPolynomial
variable {r : ℕ} {ι' : Type} {F : Type} [Field F] [DecidableEq F]

abbrev poly_index_type (σ : ι' → MvPolynomial (Fin (r + 1)) F) : Type :=
  (i : ι') × ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)

def nonunit_coeff_extract (σ : ι' → MvPolynomial (Fin (r + 1)) F) (s : poly_index_type σ) : F := (σ s.1).coeff s.2

def nonunit_support_lookup (σ : ι' → MvPolynomial (Fin (r + 1)) F) (i : ι') (α : Fin (r + 1) →₀ ℕ) : Option (poly_index_type σ × Fin 4) :=
  if h : α ∈ (σ i).support ∧ (σ i).coeff α ≠ 1 then some (⟨i, α, Finset.mem_filter.2 h⟩, 0) else none

variable [Fintype ι'] [DecidableEq ι']

def combined_field_map (k : Type) [Field k] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (p : Fin (r + 1) × ι') :
    MvPolynomial (Fin (dim (poly_index_type σ) r + 1)) k :=
  ∑ α ∈ (σ p.2).support, Y (p.1, nonunit_support_lookup σ p.2 α) * ∏ m, Y (m, none) ^ α m

variable {k : Type} [Field k]

theorem preserves_under_valuation_decomposition_conditions {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hσ : abelian_function_data σ) :
    abelian_function_data (combined_field_map k σ) := by
  rintro ⟨l, i⟩
  obtain ⟨e, he⟩ := hσ i
  refine ⟨1 + e, ?_⟩
  simp only [combined_field_map, Y]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have total_coeff_degree : ∑ m, α m = e := by
    have := he (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have := (isHomogeneous_X k (stab_sup_pi _ r (l, nonunit_support_lookup σ i α))).mul
    (IsHomogeneous.prod Finset.univ (fun m => (X (stab_sup_pi _ r (m, none)) : MvPolynomial _ k) ^ α m)
      (fun m => 1 * α m) fun m _ => (isHomogeneous_X _ _).pow _)
  simpa [total_coeff_degree] using this

theorem aeval_eq_mul_aeval [Algebra k F] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (z : Fin (r + 1) → F)
    (p : Fin (r + 1) × ι') : aeval (evaluate_point z (nonunit_coeff_extract σ)) (combined_field_map k σ p) = z p.1 * aeval z (σ p.2) := by
  have frame_derivative_formula : ∀ α ∈ (σ p.2).support, evaluate_tag (nonunit_coeff_extract σ) (nonunit_support_lookup σ p.2 α) = (σ p.2).coeff α := by
    intro α hα
    by_cases h1 : (σ p.2).coeff α = 1
    · simp [nonunit_support_lookup, h1, evaluate_tag]
    · simp [nonunit_support_lookup, hα, h1, evaluate_tag, nonunit_coeff_extract]
  have hnone : evaluate_tag (nonunit_coeff_extract σ) (none : cell_type_valuation_decomposition_conditions (poly_index_type σ)) = 1 := rfl
  simp only [combined_field_map, Y, map_sum, map_mul, map_prod, map_pow, aeval_X]
  simp only [evaluate_point, Equiv.symm_apply_apply, hnone, mul_one]
  conv_rhs => rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [frame_derivative_formula α hα]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem aeval_sigma_zero_from {K : Type} [Field K] [Algebra k K] [Algebra F K] (σ : ι' → MvPolynomial (Fin (r + 1)) F)
    (x : Fin (dim (poly_index_type σ) r + 1) → K) (o : Fin (r + 1)) (ho : x (stab_sup_pi _ r (o, none)) = 1)
    (hc : ∀ s, x (stab_sup_pi _ r (o, some (s, 0))) = algebraMap F K (nonunit_coeff_extract σ s))
    (hx : ∀ i, aeval x (combined_field_map k σ (o, i)) = 0) (i : ι') :
    aeval (fun l => x (stab_sup_pi _ r (l, none))) (σ i) = 0 := by
  have frame_derivative_formula : ∀ α ∈ (σ i).support, x (stab_sup_pi _ r (o, nonunit_support_lookup σ i α)) = algebraMap F K ((σ i).coeff α) := by
    intro α hα
    by_cases h1 : (σ i).coeff α = 1
    · simp [nonunit_support_lookup, h1, ho]
    · simp [nonunit_support_lookup, hα, h1, hc, nonunit_coeff_extract]
  have h := hx i
  simp only [combined_field_map, Y, map_sum, map_mul, map_prod, map_pow, aeval_X] at h
  rw [← h, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  exact Finset.sum_congr rfl fun α hα => by rw [frame_derivative_formula α hα]

end valuation_height_bounds_3.derivation_height_main.conditional_derivative_property
