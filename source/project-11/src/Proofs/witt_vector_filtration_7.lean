import Proofs.number_field_degree_bounds
import Proofs.witt_vector_evaluation_3
import Proofs.witt_vector_variables

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def witt_vector_endomorphism (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    computable_with_exp_bound K (fun _ : ι × Fin d => n) →ₐ[K] computable_with_exp_bound K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) (c q.2 a) *
      teichm_ller_lift p (fun _ : ι × Fin d => n) K (q.1, a))

section h_section_8

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {σ : Type} {dep : σ → ℕ}

private def filtered_subgroup_def (ω : σ → ℝ) (s : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep) where
  F γ := (weight_eq_submodule p dep K ω (s * γ)).toAddSubgroup
  one := by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_4 (zero_mem (weight_eq_submodule p dep K ω 0)) 0
  mul ha hb := by simpa [mul_add] using mul_mem_valuation_set_graded_ideal_witt_constructions_4 ha hb

variable {p}

private theorem variable_in_filtered_piece (ω : σ → ℝ) (v : tree_node_tree_pullback_submodule dep) :
    (X v : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω (ω v.1.1 * monomial_weight p v) := by
  simp [mem_valuation_set_iff_val_eq, support_X, field_extension_degree, Finsupp.weight_single]

private theorem constant_in_zero_piece (ω : σ → ℝ) (x : K) : (C x : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω 0 := by
  rw [mem_valuation_set_iff_val_eq]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), field_extension_degree, map_zero]

private theorem filtered_piece_membership_iff {ω : σ → ℝ} {s : ℝ} {γ : ℤ} {x : computable_with_exp_bound K dep} :
    x ∈ (filtered_subgroup_def p ω s).F γ ↔ x ∈ weight_eq_submodule p dep K ω (s * γ) := Iff.rfl

end h_section_8

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {d n : ℕ}

private theorem endomorphism_preserves_filtration_number_field_height_witt (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ)
    (v : tree_node_tree_pullback_submodule fun _ : ι × Fin d => n) :
    witt_vector_endomorphism p K ι d n c (X v) ∈
      weight_eq_submodule p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (ω v.1.1.1 * monomial_weight p v) := by
  let Φ := filtered_subgroup_def p (dep := fun _ : ι × Fin d => n) (K := K) (fun q => ω q.1)
    (ω v.1.1.1 * (p / p ^ n))
  have total_coeff_degree (j : ℕ) : ω v.1.1.1 * (p / p ^ n) * ((1 * (p : ℤ) ^ j : ℤ) : ℝ) =
      ω v.1.1.1 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    push_cast
    ring
  have huni (a : Fin d) : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 v.1.2 (teichm_ller_lift p (fun _ : ι × Fin d => n) K (v.1.1.1, a)) := by
    intro j _
    rw [filtered_piece_membership_iff, total_coeff_degree]
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    split_ifs with h
    · exact variable_in_filtered_piece (dep := fun _ : ι × Fin d => n) _ ⟨((v.1.1.1, a), j), h⟩
    · exact zero_mem _
  have hC (x : K) : algebraMap K (computable_with_exp_bound K fun _ : ι × Fin d => n) x ∈ Φ.F 0 := by
    rw [filtered_piece_membership_iff, Int.cast_zero, mul_zero, algebraMap_eq]
    exact constant_in_zero_piece _ x
  have height_bound_bilinear := valuation_weight_filtration.coeff_in_filter_scaled.base_tag_true hC c huni v.1.1.2 v.1.2 le_rfl
  rw [filtered_piece_membership_iff, total_coeff_degree] at height_bound_bilinear
  rw [witt_vector_endomorphism, ev_witt_X_is_coeff]
  exact height_bound_bilinear

theorem monomial_filtration_bound_number_field_height_witt (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (a : grid_index_type (fun _ : ι × Fin d => n)) :
    witt_vector_endomorphism p K ι d n c (monomial a 1) ∈
      weight_eq_submodule p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (field_extension_degree p (fun q => ω q.1) a) := by
  induction a using Finsupp.induction with
  | zero => simpa [field_extension_degree] using constant_in_zero_piece (p := p) (dep := fun _ : ι × Fin d => n) _ (1 : K)
  | single_add v k a _ _ ih =>
    rw [← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow, weighted_sum_additive_in_finsupp]
    convert mul_mem_valuation_set_graded_ideal_witt_constructions_4 (pow_mem_valuation_set_graded_ideal_witt_constructions_4 (endomorphism_preserves_filtration_number_field_height_witt c ω v) k) ih using 2
    simp [field_extension_degree, Finsupp.weight_single]

theorem endomorphism_composition_formula (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (S : Type) [CommRing S] [Algebra K S]
    (z : witt_vector_family p (ι × Fin d) S) :
    (ev K (fun _ : ι × Fin d => n) z).comp (witt_vector_endomorphism p K ι d n c) =
      ev K (fun _ : ι × Fin d => n)
        (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) := by
  rw [witt_vector_endomorphism]
  have is_unit_preserved_under_ring_map (Q : computable_with_exp_bound K (fun _ : ι × Fin d => n)) := ev_map_commute (ev K (fun _ : ι × Fin d => n) z)
    (fun q => ∑ a : Fin d, WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) (c q.2 a) *
      teichm_ller_lift p (fun _ : ι × Fin d => n) K (q.1, a)) Q
  refine (AlgHom.ext is_unit_preserved_under_ring_map).trans (ev_witt_truncation_invariant fun q => ?_)
  simp only [witt_vector_family.map, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => congr_arg₂ (· * ·) ?_
    (truncate_map_ev_teichmuller (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a))
  congr 1
  ext i
  simp [WittVector.map_coeff]

theorem frobenius_twist_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d) :
    witt_vector_endomorphism p K ι d n c (map_stab p (fun _ : ι × Fin d => n) K (X q)) =
      map_stab p (fun _ : ι × Fin d => n) K
        (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a)) := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : witt_vector_endomorphism p K ι d n c ((teichm_ller_lift p (fun _ : ι × Fin d => n) K q).coeff 0) =
      ∑ a : Fin d, C ((c q.2 a).coeff 0) * (teichm_ller_lift p (fun _ : ι × Fin d => n) K (q.1, a)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [teichm_ller_lift]
    · rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hn, witt_vector_endomorphism, ev_witt_X_is_coeff]
      dsimp only [variable_filtration_witt_coefficient.mk_variable]
      rw [← WittVector.constantCoeff_apply, map_sum]
      simp only [map_mul, WittVector.constantCoeff_apply, WittVector.map_coeff]
  simp only [map_stab, aeval_X, map_pow, house_zero_eq_zero_house_function_and_theta_polynomials, sum_pow_char_pow, map_sum, map_mul, mul_pow, aeval_C,
    algebraMap_eq]

end multivariate_polynomial_homogeneous.number_field_height_witt
