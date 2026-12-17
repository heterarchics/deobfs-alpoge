module
public import Proofs.valuation_ring_linear_comb

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
theorem derivation_preserves_module_transcendental {x : L} (hx : Transcendental index_degree (R.reduce_element x)) (d : Derivation k L L)
    (hd : d x ∈ R.W) {c : L} (hc : c ∈ k⟮x⟯) (hW : c ∈ R.W) : d c ∈ R.W := by
  obtain ⟨a, b, hb, rfl⟩ := transcendental_element_fraction_decomposition hx hc hW
  have hxW : x ∈ R.W := mem_ring_iff_val_le_one.mpr (transcendental_element_maps_to_one hx).le
  have hd' : ∀ p : R.base_valuation_subring[X], d (aeval x p) ∈ R.W := fun p => by
    rw [← aeval_map_algebraMap k, Derivation.map_aeval, derivative_map, aeval_map_algebraMap, smul_eq_mul]
    exact mul_mem (aeval_mem_W_and_valuation hxW _).1 hd
  have h_valuation_subring_4 : (aeval x b)⁻¹ ∈ R.W := mem_ring_iff_val_le_one.mpr (by rw [map_inv₀, hb, inv_one])
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact mul_mem (pow_mem h_valuation_subring_4 2) (sub_mem (mul_mem (aeval_mem_W_and_valuation hxW b).1 (hd' a))
    (mul_mem (aeval_mem_W_and_valuation hxW a).1 (hd' b)))

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
private theorem nat_cast_in_module_and_fixed (m : ℕ) : (m : L) ∈ R.W ∧ R.reduce_element (m : L) = m := by
  refine ⟨natCast_mem R.W m, ?_⟩
  rw [show (m : L) = ((m : R.W) : L) by simp, coeff_coe_subtype, map_natCast]

omit [IsAlgClosed k] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
theorem base_change_fiber_data.derivation_preserves_module_polynomial {x y : L} {n : ℕ} (h : R.base_change_fiber_data x fun j : Fin n => y ^ (j : ℕ)) (hy : y ∈ R.W)
    (hs : dual_separation_condition index_degree (R.reduce_element x)) (d : Derivation k L L) (hd : d x ∈ R.W) {f : L} (hf : f ∈ R.W) :
    d f ∈ R.W := by
  classical
  have h_prod_ne_zero := h.transcendental_element.transcendental
  have hy_witness : ∀ j : ℕ, y ^ j ∈ R.W := fun j => pow_mem hy j
  obtain ⟨g, h_monomial_in, hgy⟩ := h.kernel_span_coefficient_lift (pow_mem hy n)
  have h_y_pow_eq_sum : y ^ n = ∑ j : Fin n, (g j : L) * y ^ (j : ℕ) := by
    rw [hgy]
    simp only [Algebra.smul_def]
    rfl
  have main_theorem_assembly_3 : ∀ j, d (g j : L) ∈ R.W := fun j => derivation_preserves_module_transcendental h_prod_ne_zero d hd (g j).2 (h_monomial_in j)
  set u : L := (n : L) * y ^ (n - 1) - ∑ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) with hu
  have key : u * d y = ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) := by
    have e := congrArg d h_y_pow_eq_sum
    simp only [Derivation.leibniz_pow, map_sum, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul,
      Finset.sum_add_distrib] at e
    rw [hu, sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun j _ =>
      show (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) * d y = (g j : L) * (((j : ℕ) : L) * (y ^ ((j : ℕ) - 1) * d y))
        by ring]
    linear_combination e
  set K := index_degree⟮R.reduce_element x⟯
  let gb : Fin n → K := fun j => ⟨R.reduce_element (g j), valuation_ring_membership_in_transcendental_adjoin h_prod_ne_zero (g j).2⟩
  have hgb : ∀ j, algebraMap K sum_type_with_bool_pair (gb j) = R.reduce_element (g j) := fun _ => rfl
  let G : K[X] := X ^ n - ∑ j : Fin n, C (gb j) * X ^ (j : ℕ)
  have measurable_g : G.Monic := monic_X_pow_sub (degree_sum_fin_lt _)
  have find_spec_prop : G.natDegree ≤ n := natDegree_le_of_degree_le
    ((degree_sub_le _ _).trans (max_le (degree_X_pow_le n) (degree_sum_fin_lt _).le))
  have sum_mem_2 : ∀ j : Fin n, (g j : L) * y ^ (j : ℕ) ∈ R.W := fun j => mul_mem (h_monomial_in j) (hy_witness j)
  have h_g_exists_2 : aeval (R.reduce_element y) G = 0 := by
    have h0 : R.reduce_element (y ^ n - ∑ j : Fin n, (g j : L) * y ^ (j : ℕ)) = 0 := by
      rw [← h_y_pow_eq_sum, sub_self, residue_zero_residue_map_valuation_subring_2]
    rw [coeff_sub_derivation_preserves_valuation_lt_one_group (hy_witness n) (R.W.sum_mem fun j _ => sum_mem_2 j), coeff_pow_x,
      coeff_finset_sum_derivation_preserves_valuation_lt_one_group fun j _ => sum_mem_2 j] at h0
    simp only [G, map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, hgb]
    rw [← h0]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [coeff_mul_2 (h_monomial_in j) (hy_witness j), coeff_pow_x]
  let b := Basis.mk h.linearIndependent h.span_eq_top.ge
  have : FiniteDimensional K sum_type_with_bool_pair := Module.Finite.of_basis b
  have hint : IsIntegral K (R.reduce_element y) := .of_finite K _
  have htop : K⟮R.reduce_element y⟯ = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hle : Submodule.span K (Set.range fun j : Fin n => R.reduce_element (y ^ (j : ℕ))) ≤
        Subalgebra.toSubmodule (K⟮R.reduce_element y⟯).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show R.reduce_element (y ^ (j : ℕ)) ∈ K⟮R.reduce_element y⟯
      rw [coeff_pow_x]
      exact pow_mem (mem_adjoin_simple_self K _) _
    exact hle (h.span_eq_top ▸ Submodule.mem_top)
  have exists_orthogonal_nilpotent_element : (minpoly K (R.reduce_element y)).natDegree = n := by
    rw [← adjoin.finrank hint, htop, finrank_top', finrank_eq_card_basis b, Fintype.card_fin]
  have h_deriv_eq : G = minpoly K (R.reduce_element y) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) measurable_g (minpoly.dvd K _ h_g_exists_2) (find_spec_prop.trans exists_orthogonal_nilpotent_element.ge)
  have := hs.2
  have hsep : G.Separable := by
    rw [h_deriv_eq]
    exact Algebra.IsSeparable.isSeparable K (R.reduce_element y)
  have homogeneous_poly_deriv_at_zero : aeval (R.reduce_element y) (derivative G) ≠ 0 := hsep.aeval_derivative_ne_zero h_g_exists_2
  have log_height_bound_2 : ∀ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) ∈ R.W := fun j =>
    mul_mem (mul_mem (h_monomial_in j) (nat_cast_in_module_and_fixed _).1) (hy_witness _)
  have h_witte_coeff_eq : R.reduce_element u = aeval (R.reduce_element y) (derivative G) := by
    rw [hu, coeff_sub_derivation_preserves_valuation_lt_one_group (mul_mem (nat_cast_in_module_and_fixed n).1 (hy_witness _)) (R.W.sum_mem fun j _ => log_height_bound_2 j),
      coeff_mul_2 (nat_cast_in_module_and_fixed n).1 (hy_witness _), (nat_cast_in_module_and_fixed n).2, coeff_pow_x,
      coeff_finset_sum_derivation_preserves_valuation_lt_one_group fun j _ => log_height_bound_2 j]
    simp only [G, derivative_X_pow, derivative_C_mul_X_pow, map_sub, map_mul,
      aeval_C, aeval_X_pow, map_sum, map_natCast, hgb]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_mul_2 (mul_mem (h_monomial_in j) (nat_cast_in_module_and_fixed _).1) (hy_witness _),
      coeff_mul_2 (h_monomial_in j) (nat_cast_in_module_and_fixed _).1, (nat_cast_in_module_and_fixed _).2, coeff_pow_x]
  have hu1 : R.valuation_map_derivation_preserves_valuation_lt_one_group u = 1 := residue_nonzero_iff_val_eq_one.mp (h_witte_coeff_eq ▸ homogeneous_poly_deriv_at_zero)
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu1
  have hdy : d y ∈ R.W := by
    have hS : ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) ∈ R.W := R.W.sum_mem fun j _ => mul_mem (hy_witness _) (main_theorem_assembly_3 j)
    have e : d y = (∑ j : Fin n, y ^ (j : ℕ) * d (g j : L)) / u :=
      eq_div_of_mul_eq hu0 (by rw [mul_comm]; exact key)
    rw [e]
    exact (valuation_of_quotient_derivation_preserves_valuation_lt_one_group hS hu1).1
  obtain ⟨c, s_comp_c_eq, rfl⟩ := h.kernel_span_coefficient_lift hf
  rw [map_sum]
  refine R.W.sum_mem fun j _ => ?_
  rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  exact add_mem (mul_mem (s_comp_c_eq j) (mul_mem (nat_cast_in_module_and_fixed _).1 (mul_mem (hy_witness _) hdy)))
    (mul_mem (hy_witness _) (derivation_preserves_module_transcendental h_prod_ne_zero d hd (c j).2 (s_comp_c_eq j)))

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
