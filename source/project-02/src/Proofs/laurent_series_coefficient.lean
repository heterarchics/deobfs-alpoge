import Proofs.principal_divisor_class
import Proofs.laurent_uniformizer_coeff
import Proofs.laurent_valuation_derivation
import Proofs.linear_map_coeff_decomposition
import Proofs.truncation_endomorphism
import Proofs.coeff_neg1_product_formula

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical





open laurent_coefficient_valuation.laurent_uniformizer_coefficients laurent_coefficient_valuation.coefficient_linear_map_decomposition laurent_coefficient_valuation.truncation_endomorphism_coefficients
  laurent_coefficient_valuation.coeff_neg1_product_formula laurent_coefficient_valuation.laurent_coefficient_valuation_ring

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : valuation_subring_data_reduced_basis_valuation k F)

private theorem laurent_series_coefficient_vanishing (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {n : ℕ} {h : F} (hh : z ^ n * h ∈ P.R) (j : ℕ) {l : ℤ} (hl : l < -(n : ℤ) + j) :
    (φ (h * z ^ j)).coeff l = 0 := by
  rw [mul_comm, laurent_uniformizer_pow_mul_coeff_nat φ hz]
  have := (hR _).1 hh (l - j + n) (by omega)
  rwa [laurent_uniformizer_pow_mul_coeff_nat φ hz, show l - j + n - n = l - j by ring] at this

private theorem commutator_coefficient_sum_equality (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (h_coord_2 : z ∈ P.R) (π : F →ₗ[k] F) (h_pi_in_sq : ∀ v, π v ∈ P.R) (hπ : ∀ v ∈ P.R, π v = v)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ i ∈ Finset.range (2 * n), (φ ((wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k g - wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i := by
  set T := wit_ring_trunc_comp φ z n
  have h_z_eq_neg_sum : ∀ m : ℕ, z ^ m ∈ P.R := fun m => pow_mem h_coord_2 m
  have hB : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ, (T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => truncation_maps_to_valuation_ring P φ hz hR n fun i hi =>
      laurent_series_coefficient_vanishing P φ hz hR hh j (by omega)
  have hE : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => sub_mem (h_pi_in_sq _) (hB h hh j)
  have h_e_eq_zero : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ n * r) = 0 := by
    intro h hh r hr
    have hx : h * (z ^ n * r) ∈ P.R := by
      rw [← mul_assoc, mul_comm h]
      exact mul_mem hh hr
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hx, truncation_idempotent_on_val_ring P φ z hR n hx, sub_self]
  have implies_euclidean_plane : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i
        = 0 := by
    intro h hh r hr i _
    rw [show z ^ (2 * n) * r = z ^ n * (z ^ n * r) by ring, h_e_eq_zero h hh _ (mul_mem (h_z_eq_neg_sum n) hr),
      map_zero, HahnSeries.coeff_zero]
  have etale_lifting_3 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i = 0 := by
    intro h hh r hr i hi
    have hx : h * (z ^ (2 * n) * r) = z ^ n * ((z ^ n * h) * r) := by ring
    have hy : (z ^ n * h) * r ∈ P.R := mul_mem hh hr
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hx, truncation_idempotent_on_val_ring P φ z hR n (mul_mem (h_z_eq_neg_sum n) hy), laurent_uniformizer_pow_mul_coeff_nat φ hz]
    exact (hR _).1 hy _ (by omega)
  have h1 := commutator_coefficient_symmetry P φ hz hR (T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hB f hf) (hE g hg) (h_e_eq_zero g hg) (etale_lifting_3 f hf)
  have h2 := commutator_coefficient_symmetry P φ hz hR (T ∘ₗ LinearMap.mulLeft k g)
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) n (2 * n) (by omega)
    (hB g hg) (hE f hf) (h_e_eq_zero f hf) (etale_lifting_3 g hg)
  have h3 := commutator_coefficient_symmetry P φ hz hR
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hE f hf) (hE g hg) (h_e_eq_zero g hg) (implies_euclidean_plane f hf)
  have existence_special_eigenvector : ∀ i : ℕ,
      (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
        π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      (φ ((T ∘ₗ LinearMap.mulLeft k f ∘ₗ T ∘ₗ LinearMap.mulLeft k g -
        T ∘ₗ LinearMap.mulLeft k g ∘ₗ T ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i +
      ((φ ((T ∘ₗ LinearMap.mulLeft k f) ((π ∘ₗ LinearMap.mulLeft k g -
          T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) -
      ((φ ((T ∘ₗ LinearMap.mulLeft k g) ((π ∘ₗ LinearMap.mulLeft k f -
          T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i) +
      ((φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) := by
    intro i
    simp only [← HahnSeries.coeff_sub, ← HahnSeries.coeff_add, ← map_sub, ← map_add]
    congr 2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel
  rw [Finset.sum_congr rfl fun i _ => existence_special_eigenvector i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  abel

theorem opaque_theorem_conj_prop_c : conj_prop_b := by
  intro hT hH hO hU hD h_identity_fixes_period hM hA hC h_integral hV hP k F _ _ _ _ Φ P f g π h_pi_in_sq hπ
  have coordinate_satisfies_H : P.to_fin_conversion P.frame_K_of_other_place = 1 := P.valuation_uniformizer_val hP
  obtain ⟨φ, hφ, h_phi_prop_3⟩ := hH k F P P.frame_K_of_other_place coordinate_satisfies_H
  have hR := mem_R_iff_zero P hO h_integral coordinate_satisfies_H φ hφ
  obtain ⟨δ, hij_result, h_iterated_derivations, hδ⟩ := exists_frame_derivative P hD coordinate_satisfies_H φ hφ Φ
  have h_coord_2 : P.frame_K_of_other_place ∈ P.R := (h_integral k F P _).2 (Or.inr (by rw [coordinate_satisfies_H]; norm_num))
  have house_pow_le_pow_house : ∀ (x : F) (m : ℕ), (-(P.to_fin_conversion x)).toNat ≤ m → P.frame_K_of_other_place ^ m * x ∈ P.R := by
    intro x m hm
    rw [h_integral k F P]
    have h1 : P.upper_tail_sup (m : ℤ) (P.frame_K_of_other_place ^ m) :=
      Or.inr (by rw [P.valuation_nat_pow_scales hM (P.valuation_uniformizer_is_nonzero hP), coordinate_satisfies_H]; simp)
    exact P.val_mono_valuation_algebraic_properties_3 (by omega) (P.field_valuation_mul hM h1 (Or.inr le_rfl : P.upper_tail_sup (P.to_fin_conversion x) x))
  set n := (-(P.to_fin_conversion f)).toNat ⊔ (-(P.to_fin_conversion g)).toNat
  have hf : P.frame_K_of_other_place ^ n * f ∈ P.R := house_pow_le_pow_house f n le_sup_left
  have hg : P.frame_K_of_other_place ^ n * g ∈ P.R := house_pow_le_pow_house g n le_sup_right
  have existence_of_differentiable_determinant_function : ∀ r ∈ P.R, (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (P.frame_K_of_other_place ^ (2 * n) * r) = 0 := by
    intro r hr
    have hgr : g * (P.frame_K_of_other_place ^ (2 * n) * r) ∈ P.R := by
      rw [show g * (P.frame_K_of_other_place ^ (2 * n) * r) = (P.frame_K_of_other_place ^ n * g) * (P.frame_K_of_other_place ^ n * r) by ring]
      exact mul_mem hg (mul_mem (pow_mem h_coord_2 n) hr)
    have hfr : f * (P.frame_K_of_other_place ^ (2 * n) * r) ∈ P.R := by
      rw [show f * (P.frame_K_of_other_place ^ (2 * n) * r) = (P.frame_K_of_other_place ^ n * f) * (P.frame_K_of_other_place ^ n * r) by ring]
      exact mul_mem hf (mul_mem (pow_mem h_coord_2 n) hr)
    have h_in_uniformizer : f * (g * (P.frame_K_of_other_place ^ (2 * n) * r)) ∈ P.R := by
      rw [show f * (g * (P.frame_K_of_other_place ^ (2 * n) * r)) =
        (P.frame_K_of_other_place ^ n * f) * (P.frame_K_of_other_place ^ n * g) * r by ring]
      exact mul_mem (mul_mem hf hg) hr
    have h_prod_in_prime_radical : g * (f * (P.frame_K_of_other_place ^ (2 * n) * r)) ∈ P.R := by
      rw [show g * (f * (P.frame_K_of_other_place ^ (2 * n) * r)) = f * (g * (P.frame_K_of_other_place ^ (2 * n) * r)) by ring]
      exact h_in_uniformizer
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hgr, hπ _ h_in_uniformizer, hπ _ hfr, hπ _ h_prod_in_prime_radical, mul_left_comm, sub_self]
  obtain ⟨hfin, pred_trace⟩ := trace_formula_and_range_condition P hT φ h_phi_prop_3 hR _ (2 * n)
    (fun v => sub_mem (h_pi_in_sq _) (h_pi_in_sq _)) existence_of_differentiable_determinant_function
  refine ⟨hfin, ?_⟩
  have hres : Φ.residue_map_abbrev P (f * Φ.D g) = (φ (f * δ g)).coeff (-1) := by
    unfold Frame.residue_map_abbrev
    rw [laurent_coeff_equals_expansion P φ hφ, mul_div_assoc, hδ]
  unfold stable_trace_commutator
  rw [pred_trace, hres, coeff_neg1_f_mul_delta_g_formula P φ h_phi_prop_3 hR δ hij_result h_iterated_derivations n hf hg,
    ← laurent_coefficient_commutator_identity P φ h_phi_prop_3 hR n hf hg]
  exact commutator_coefficient_sum_equality P φ h_phi_prop_3 hR h_coord_2 π h_pi_in_sq hπ n hf hg

end bounded_height_framework.reduced_basis_valuation
