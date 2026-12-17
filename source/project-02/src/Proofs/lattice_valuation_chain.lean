import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem prop_chain_to : prop_chain_to_lattice_reduction_valuation_main_results_7 := by
  intro cl hK hD hL k F _ _ _ hc X σ R e e' i hσ s hs
  have := hc.char_zero_k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hloc := (hK k F X).1
  have hz := R.valuation_uniformizer_val cl.h_val_surjective
  have norm_nonneg_z := R.valuation_uniformizer_is_nonzero cl.h_val_surjective
  set z := R.frame_K_of_other_place
  have h0 := (X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula R hz).1
  obtain ⟨frame_derivative_formula, -⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs.2
  have hδ : ((X.D z)⁻¹ • X.D) z = 1 := by simp [h0]
  generalize (X.D z)⁻¹ • X.D = δ at frame_derivative_formula hδ
  have up : ∀ n f, R.upper_tail_sup n f → R.upper_tail_sup n (σ f) := fun n f h => h.imp (fun h => by simp [h]) fun h => by rwa [hσ]
  have down : ∀ (j : ℕ) n f, R.upper_tail_sup n f → R.upper_tail_sup (n - j) (δ^[j] f) := fun j n f h => by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := ((hD k F X R z hz).1 0 _ (derivation_restrict_scalars_zero δ)).1 0 (by norm_num)
        (Or.inr (by simp [hδ, R.height_one_valuation_one cl.valuation_log_index_multiplicative_height_valuation_decompositio])) _ _ ih
      exact R.val_mono_valuation_algebraic_properties_3 (by push_cast; omega) this
  have hε : ∀ j : ℕ, R.upper_tail_sup j ((σ z - z) ^ j) := fun j => by
    induction j with
    | zero => exact Or.inr (by simp [R.height_one_valuation_one cl.valuation_log_index_multiplicative_height_valuation_decompositio])
    | succ j ih =>
      rw [pow_succ]
      exact R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ih (R.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation (up _ _ (Or.inr hz.ge)) (Or.inr hz.ge))
  let π := Algebra.TensorProduct.productMap (AlgHom.id k F) σ
  let T : F ⊗[k] F →ₗ[k] F := π.toLinearMap -
    ∑ j ∈ Finset.range i, ((j.factorial : k)⁻¹) • LinearMap.mulRight k ((σ z - z) ^ j) ∘ₗ iterated_derivation_tensor_map δ j
  have hT : ∀ s, T s = π s - ∑ j ∈ Finset.range i, algebraMap k F (j.factorial : k)⁻¹ * (iterated_derivation_tensor_map δ j s * (σ z - z) ^ j) :=
    fun s => by simp [T, LinearMap.sum_apply, Algebra.smul_def]
  have analytic_approx : ∀ u f, T (u ⊗ₜ f) = u * T (1 ⊗ₜ f) := fun u f => by
    simp only [hT, iterated_derivation_tmul, π, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, mul_sub, Finset.mul_sum,
      one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have power_2 : ∀ m j : ℕ, δ^[j] (z ^ m) = m.descFactorial j * z ^ (m - j) := fun m j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Nat.descFactorial_succ, Derivation.leibniz, Derivation.leibniz_pow, hδ]
      simp [Nat.sub_sub]
      ring
  have mono : ∀ m < i, T (1 ⊗ₜ (z ^ m)) = 0 := fun m hm => by
    have e1 : π (1 ⊗ₜ (z ^ m)) = (σ z - z + z) ^ m := by simp [π]
    rw [hT, e1, add_pow, sub_eq_zero, Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ i))
      fun j _ hj => by simp [Nat.choose_eq_zero_of_lt (by simpa using hj : m < j)]]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (j.factorial : F) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [iterated_derivation_tmul, power_2, Nat.descFactorial_eq_factorial_mul_choose, map_inv₀, map_natCast]
    push_cast
    field_simp
  have taylor : ∀ d m : ℕ, m + d = i → ∀ f, R.upper_tail_sup m f → R.upper_tail_sup i (T (1 ⊗ₜ f)) := by
    intro d
    induction d with
    | zero =>
      rintro m rfl f hf
      rw [hT]
      refine R.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation (by simpa [π] using up _ _ hf) (R.valuation_sum_of_each_ge cl.multiplicative_to_additive_valuation _ _ _ fun j _ => ?_)
      have := R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (R.zero_algebraMap cl.trivial_on_base (j.factorial : k)⁻¹)
        (R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (down j _ _ hf) (hε j))
      rw [iterated_derivation_tmul, one_mul]
      exact R.val_mono_valuation_algebraic_properties_3 (by simp) this
    | succ d ih =>
      intro m hm f hf
      have hp : R.to_fin_conversion (z ^ m) = m := by rw [R.valuation_nat_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz, mul_one]
      have h1 : R.upper_tail_sup 0 (f * (z ^ m)⁻¹) := by
        simpa using R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio hf (Or.inr (by rw [R.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio (pow_ne_zero _ norm_nonneg_z), hp]) :
          R.upper_tail_sup (-m) (z ^ m)⁻¹)
      have h2 := R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (R.val_reduction_step cl h1) (Or.inr hp.ge)
      rw [sub_mul, inv_mul_cancel_right₀ (pow_ne_zero _ norm_nonneg_z), ← Algebra.smul_def] at h2
      have := ih (m + 1) (by omega) _ (R.val_mono_valuation_algebraic_properties_3 (by push_cast; omega) h2)
      rwa [tmul_sub, tmul_smul, map_sub, map_smul, mono m (by omega), smul_zero, sub_zero] at this
  have label_set : ∀ n : ℤ, R.upper_tail_sup n (z ^ n) := fun n => Or.inr (by rw [R.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz, mul_one])
  have h1 := box_submodule_induction (p := fun s => R.upper_tail_sup i (T s))
    (fun u hu q hq => by
      rw [analytic_approx]
      simpa using R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ((hloc _ _ _).1 hu) (taylor i 0 (by simp) q ((hloc _ _ _).1 hq)))
    (fun s s' h h' => by rw [map_add]; exact cl.multiplicative_to_additive_valuation k F R _ _ _ h h')
    (mul_tmul_mem_box (W := center_subring R 0) (W' := center_subring R 0)
      (fun f hf => (hloc _ _ _).2 (by simpa using R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (label_set (-e)) ((hloc _ _ _).1 hf)))
      (fun f hf => (hloc _ _ _).2 (by simpa using R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (label_set (-e')) ((hloc _ _ _).1 hf))) hs.1 :
        (z ^ (-e)) ⊗ₜ[k] (z ^ (-e')) * s ∈ _)
  rw [hT, Finset.sum_eq_zero fun j hj => by rw [mem_ker_iterated_derivations_iff.1 frame_derivative_formula j (Finset.mem_range.1 hj), zero_mul, mul_zero],
    sub_zero] at h1
  have h2 := R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (label_set e) (up _ _ (label_set e'))) h1
  have e2 : z ^ e * σ (z ^ e') = π ((z ^ e) ⊗ₜ (z ^ e')) := rfl
  rwa [e2, ← map_mul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← zpow_add₀ norm_nonneg_z, ← zpow_add₀ norm_nonneg_z,
    add_neg_cancel, add_neg_cancel, zpow_zero, ← Algebra.TensorProduct.one_def, one_mul] at h2

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
