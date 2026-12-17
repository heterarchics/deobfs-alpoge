import Proofs.diophantine_axiom_framework
import Proofs.linear_indep_determinant_2

set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems

theorem implication_chain_ideal_saturation_main_theorems_6 : diophantine_full_statement_extends_hypotheses → nonvanishing_det_condition → span_characterization_ideal_saturation_main_theorems := by
  intro k inner_product_def s N n d a b L _ _ O F h_sum_bound_22 hprim f
  classical
  obtain ⟨G, hFG, hG⟩ := inner_product_def s N n d a b L _ h_sum_bound_22
  obtain ⟨⟨e, -, he⟩, linear_indep_image⟩ := k.logHeight_sum_bound s N d
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have hmul : support_bounded_by_degree_ideal_saturation_main_theorems d F := by
    have h := h_sum_bound_22.additive_map_vanishes_on_closure
    unfold support_bounded_by_degree_ideal_saturation_main_theorems at h ⊢
    rwa [support_map_of_injective _ hinj] at h
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ β, map O.subtype (logHeight_sum_bound d F β) = logHeight_sum_bound d (map O.subtype F) β := fun β => by
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [coeff_map, he, he, coeff_map]
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      refine ⟨?_, (linear_indep_image O F hmul).1 β⟩
      rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
      exact (k.sat N L _).1 (Ideal.subset_span ⟨β, rfl⟩)
    | zero => exact ⟨by rw [map_zero]; exact Ideal.zero_mem _, isHomogeneous_zero _ _ _⟩
    | add x y _ _ hx hy => exact ⟨by rw [map_add]; exact Ideal.add_mem _ hx.1 hy.1, hx.2.add hy.2⟩
    | smul c x _ hx =>
      rw [smul_eq_C_mul]
      exact ⟨by rw [map_mul]; exact Ideal.mul_mem_left _ _ hx.1, hx.2.C_mul c⟩
  · rintro ⟨hf, hfd⟩
    have h_log_height_bound_17 : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
    obtain ⟨-, -, -, -, h5, reduction_coordinate_height_dichotomy, -⟩ := k.matrix_determinant_polynomial_ideal_saturation_main_theorems s N d L G h_log_height_bound_17
    have kernel_nonzero : matrix_determinant_polynomial_ideal_saturation_main_theorems G ≠ 0 := hFG ▸ h_sum_bound_22.ne
    have hli : ∀ u : Fin (s + 1) → L, ∑ j, u j • G j = 0 → u = 0 := fun u hu => by
      funext j
      have h1 := reduction_coordinate_height_dichotomy (Matrix.updateRow 1 j u)
      have h2 := reduction_coordinate_height_dichotomy (Matrix.updateRow 1 j 0)
      have h3 : (fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j u j' i • G i) =
          fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j 0 j' i • G i := by
        funext j'
        by_cases hj : j' = j
        · subst hj
          simp [hu]
        · simp only [Matrix.updateRow_ne hj]
      rw [h3, h2, galois_stability_and_bound_framework.identity_row_update_determinant, galois_stability_and_bound_framework.identity_row_update_determinant] at h1
      exact (C_injective _ _ (mul_right_cancel₀ kernel_nonzero h1)).symm
    have hfin : (Set.range fun α : Fin (s + 1) → Fin N →₀ ℕ =>
        (Matrix.of fun j l => (G j).coeff (α l)).det).Finite := by
      refine (galois_stability_and_bound_framework.mv_polynomial_coefficients_finite (matrix_determinant_polynomial_ideal_saturation_main_theorems G)).subset ?_
      rintro _ ⟨α, rfl⟩
      exact h5 α
    obtain ⟨α, G₀, opaque_X_property_from_group_data, exp_nilpotent_intertiner⟩ := galois_stability_and_bound_framework.valuation_subring_span_decomposition O G hli hfin
    have hd' : ∀ l, (span_2 O.subtype G₀ l).IsHomogeneous d := fun l => ((hG _).1 (opaque_X_property_from_group_data l)).2
    have hd₀ : ∀ l, (G₀ l).IsHomogeneous d := fun l => IsHomogeneous.of_map hinj (hd' l)
    obtain ⟨-, -, -, analytic_zeta_polynomial_dependence_result, -, -, main_hypotheses_implication_lie_lattice_entry_bounds, -⟩ := k.matrix_determinant_polynomial_ideal_saturation_main_theorems s N d O G₀ hd₀
    obtain ⟨-, -, -, -, -, auxiliary_lie_divisor_coefficient_bound, -⟩ := k.matrix_determinant_polynomial_ideal_saturation_main_theorems s N d L _ hd'
    obtain ⟨γ₀, bdd_above_cond⟩ := h5 α
    obtain ⟨u, hF⟩ : ∃ u : O, F = C u * matrix_determinant_polynomial_ideal_saturation_main_theorems G₀ := by
      refine ⟨F.coeff γ₀, map_injective _ hinj ?_⟩
      rw [map_mul, map_C, main_hypotheses_implication_lie_lattice_entry_bounds, ← coeff_map O.subtype F γ₀, hFG, bdd_above_cond, ← auxiliary_lie_divisor_coefficient_bound]
      congr 1
      funext j
      exact exp_nilpotent_intertiner _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨γ, hγ⟩ := hprim.2
    rw [coeff_map] at hγ
    obtain ⟨v, ratio_le_sum_cross⟩ := ((O.valuation_eq_one_iff (F.coeff γ)).2 hγ).exists_left_inv
    have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : ∀ x ∈ Submodule.span O (Set.range (logHeight_sum_bound d (matrix_determinant_polynomial_ideal_saturation_main_theorems G₀))),
        u • x ∈ Submodule.span O (Set.range (logHeight_sum_bound d F)) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨β, rfl⟩ := hx
        refine Submodule.subset_span ⟨β, MvPolynomial.ext _ _ fun δ => ?_⟩
        rw [coeff_smul, he, he, smul_eq_mul, ← coeff_C_mul, ← hF]
      | zero =>
        rw [smul_zero]
        exact zero_mem _
      | add x y _ _ hx hy =>
        rw [smul_add]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_comm]
        exact Submodule.smul_mem _ _ hx
    have hG₀ : ∀ l, G₀ l ∈ Submodule.span O (Set.range (logHeight_sum_bound d F)) := fun l => by
      have h := aeval_homogeneous_scalar_mul_polynomial_kernel_quotient _ (analytic_zeta_polynomial_dependence_result γ l)
      rw [smul_smul, ← coeff_C_mul, ← hF] at h
      have h' := Submodule.smul_mem _ v h
      rwa [smul_smul, ratio_le_sum_cross, one_smul] at h'
    have hf₀ : f = ∑ l, f.coeff (α l) • G₀ l := by
      refine map_injective _ hinj (Eq.trans (exp_nilpotent_intertiner _ ((hG _).2 ⟨hf, hfd.map _⟩)) ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, coeff_map]
    rw [hf₀]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hG₀ l)

end ideal_saturation_main_theorems
