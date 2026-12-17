import Proofs.valuation_deriv_axioms
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

namespace linear_functional_witness_existence

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem residue_map_is_linear (X : Frame k F) (n : ℤ) (z : F) (P : valuation_subring_data_reduced_basis_valuation k F) (i : ℤ)
    (h1 : ∀ i f g, P.basis_enum z i (f + g) = P.basis_enum z i f + P.basis_enum z i g)
    (h2 : ∀ i (c : k) f, P.basis_enum z i (c • f) = c * P.basis_enum z i f) :
    ∃ φ : F →ₗ[k] k, ∀ q, φ q = dual_coefficient_map X n z P i q :=
  ⟨{ toFun := dual_coefficient_map X n z P i
     map_add' := fun f g => by simp only [dual_coefficient_map, add_div, h1]
     map_smul' := fun c f => by simp only [dual_coefficient_map, smul_div_assoc, h2, RingHom.id_apply, smul_eq_mul] },
    fun _ => rfl⟩

variable [alg_closed_char_zero_with_transcendental_ext k F]

theorem valuation_smul_right (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {m : ℤ} (c : k) {f : F} (hf : P.upper_tail_sup m f) :
    P.upper_tail_sup m (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact P.zero_base_valuation_arithmetic_laurent_series m
  · rw [Algebra.smul_def]
    rcases hf with hf | hf
    · exact Or.inl (by simp [hf])
    · exact Or.inr (by rw [P.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base hc]; exact hf)

theorem single_finsupp_membership_implies_point_condition (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) (n : ℤ) {x P : valuation_subring_data_reduced_basis_valuation k F} (hxP : x ≠ P) (m : ℤ)
    {f : F} (hf : f ∈ X.R n (Finsupp.single x m)) : P.upper_tail_sup (-(n * X.K P)) f := by
  rw [Frame.R, hC.valuation_ring_membership k F] at hf
  simpa [Finsupp.single_apply, hxP] using hf P

theorem existence_of_witness_linear_functional_witness_existence (hC : conjecture_bundle_reduced_basis_valuation) (h_cond_3 : has_valuation_axioms) (X : Frame k F) {n : ℤ} (hg : 2 ≤ genus_2 k F)
    (hn : 2 ≤ n) (P : valuation_subring_data_reduced_basis_valuation k F) (z : F) (hz : P.to_fin_conversion z = 1) : ∃ e, divisor_chart_data X n P z e := by
  obtain ⟨h1, -, h3, h4, h5, -, -, -, h_sub_ne_zero, -⟩ := h_cond_3 k F X P z hz
  have hDz : X.D z ≠ 0 := X.frame_derivative_nonzero_at_root_reduced_basis_valuation hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value P hz
  have independent_on_Z := fun (i : ℤ) (f : F) => (h_sub_ne_zero n i f).trans (h5 i _)
  have house_zero_eq_zero_house_function_and_theta_polynomials : X.R 1 (-(n • X.K)) = ⊥ := by
    show bounded_element_submodule k _ = ⊥
    refine hC.neg_degree_trivial k F _ ?_
    have hg' : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
    rw [divisor_data.add_is_additive, divisor_data.valuation_neg_reduced_basis_valuation, divisor_data.divisor_smul_coeff, divisor_data.divisor_smul_coeff, hC.rank_formula_3 k F X]
    nlinarith
  suffices h : ∀ j : ℕ, ∃ f : F, f ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
      ∀ i, dual_coefficient_map X n z P (neg_index_shift i) f = if i = j then 1 else 0 by
    choose e he using h
    exact ⟨e, he⟩
  intro j
  obtain ⟨f, hf1, hf2⟩ := (hC.dual_height_monotonicity_statement k F X (n • X.K) {P} fun _ => z ^ neg_index_shift j * X.D z ^ n).mpr (by
    intro q hq
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, Submodule.mem_bot] at hq
    rw [hq, Finset.sum_singleton, mul_zero]
    have h0 := (hC.h_frame_map_linearity k F X P 0 0 0).1
    rw [add_zero] at h0
    linear_combination -h0)
  have hd := hf1 P (Finset.mem_singleton_self P)
  rw [Finsupp.smul_apply, smul_eq_mul, show -(n * X.K P) = 0 - n * X.K P by ring, independent_on_Z] at hd
  have hsplit : f / X.D z ^ n = (f - z ^ neg_index_shift j * X.D z ^ n) / X.D z ^ n + z ^ neg_index_shift j * algebraMap k F 1 := by
    rw [map_one, mul_one, sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), mul_one, sub_add_cancel]
  have h_deg : ∀ l < 0, P.basis_enum z l (f / X.D z ^ n) = if l = neg_index_shift j then 1 else 0 := by
    intro l hl
    rw [hsplit, h1, hd l hl, h3, h4, zero_add]
    simp only [sub_eq_zero]
  refine ⟨f, ?_, fun i => ?_⟩
  · rw [Frame.R, hC.valuation_ring_membership k F]
    intro P'
    by_cases hP' : P' = P
    · rw [hP']
      have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P = n * X.K P - neg_index_shift j := by
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, neg_index_shift]
        ring
      rw [hE, show -(n * X.K P - neg_index_shift j) = neg_index_shift j - n * X.K P by ring, independent_on_Z]
      intro l hl
      rw [h_deg l (by unfold neg_index_shift at hl; omega), ite_eq_right_iff]
      exact fun h' => absurd h' (by omega)
    · have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P' = (n • X.K) P' := by
        simp [Ne.symm hP']
      rw [hE]
      exact hf2 P' (by simpa using hP')
  · change P.basis_enum z (neg_index_shift i) (f / X.D z ^ n) = _
    rw [h_deg _ (by unfold neg_index_shift; omega)]
    by_cases hij : i = j <;> simp [hij, neg_index_shift]

theorem subgroup_membership_from_norm (hC : conjecture_bundle_reduced_basis_valuation) (h_cond_3 : has_valuation_axioms) (hL : has_compatible_deriv_val_axioms) (X : Frame k F) (n : ℤ)
    {d : Derivation ℤ k k} {a : Derivation ℤ F F} {D : Finset (valuation_subring_data_reduced_basis_valuation k F)} {z : valuation_subring_data_reduced_basis_valuation k F → F} {N : ℕ}
    {e : valuation_subring_data_reduced_basis_valuation k F → ℕ → F} (hl : good_element_condition_growth_sequence_moments d a) (hp : valuation_height_bounds_2 a D z N) (he : ∀ P ∈ D, divisor_chart_data X n P (z P) (e P))
    {h : F} (hh : h ∈ X.R n 0) :
    twisted_derivation_apply_lattice_reduction_core X n a h - ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a h) • e x j ∈ X.R n 0 := by
  rw [Frame.R, hC.valuation_ring_membership k F] at hh ⊢
  have hE : ∀ P : valuation_subring_data_reduced_basis_valuation k F, (n • X.K + 0) P = n * X.K P := fun P => by simp
  simp only [hE] at hh ⊢
  obtain ⟨-, hLP⟩ := hL k F X d a hl
  intro P
  by_cases hP : P ∈ D
  · obtain ⟨hz, h_prime_contains⟩ := hp.1 P hP
    obtain ⟨h1, h2, -, -, h5, -, -, -, h_sub_ne_zero, -⟩ := h_cond_3 k F X P (z P) hz
    have independent_on_Z := fun (i : ℤ) (f : F) => (h_sub_ne_zero n i f).trans (h5 i _)
    have ideal_restriction_norm_bound := ((hLP P (z P) hz).1 N h_prime_contains (-(n * X.K P)) h (hh P)).2 n
    rw [show -(n * X.K P) - (N : ℤ) = -(N : ℤ) - n * X.K P by ring, independent_on_Z] at ideal_restriction_norm_bound
    rw [show -(n * X.K P) = 0 - n * X.K P by ring, independent_on_Z]
    intro l h_last_bound
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, l = neg_index_shift j' := ⟨(-l - 1).toNat, by unfold neg_index_shift; omega⟩
    obtain ⟨φ, hφ⟩ := residue_map_is_linear X n (z P) P (neg_index_shift j') h1 h2
    change dual_coefficient_map X n (z P) P (neg_index_shift j') _ = 0
    rw [← hφ, map_sub, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hφ]
    rw [Finset.sum_eq_single P (fun x hx hxP => Finset.sum_eq_zero fun j _ => ?_) (fun h' => absurd hP h')]
    · simp only [(he P hP _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [sub_zero]
        exact ideal_restriction_norm_bound _ (by rw [Finset.mem_range, not_lt] at hj; unfold neg_index_shift; omega)
    · have h0 := single_finsupp_membership_implies_point_condition hC X n hxP _ (he x hx j).1
      rw [show -(n * X.K P) = 0 - n * X.K P by ring, independent_on_Z] at h0
      rw [show dual_coefficient_map X n (z P) P (neg_index_shift j') (e x j) = 0 from h0 _ (by unfold neg_index_shift; omega), mul_zero]
  · have hz := P.valuation_uniformizer_val hC.h_val_surjective
    have homogeneous_submodule := (((hLP P P.frame_K_of_other_place hz).2.1 (hp.2 P hP)) h).2 n (hh P)
    refine P.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation homogeneous_submodule (P.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ _ _ fun x hx =>
      P.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ _ _ fun j _ => valuation_smul_right hC P _ ?_)
    exact single_finsupp_membership_implies_point_condition hC X n (ne_of_mem_of_not_mem hx hP) _ (he x hx j).1

end linear_functional_witness_existence

theorem main_result_4 : main_implication_6_lattice_reduction_core := by
  intro hC h_cond_3 hL k F _ _ _ _ X n
  refine ⟨fun hg hn P z hz => linear_functional_witness_existence.existence_of_witness_linear_functional_witness_existence hC h_cond_3 X hg hn P z hz, ?_⟩
  intro d a D z N e r q hl hp he hq
  have hmem : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j =
      twisted_derivation_apply_lattice_reduction_core X n a (q i) - ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q i)) • e x j := by
    intro i
    rw [← Submodule.mem_span_range_iff_exists_fun, hq]
    refine linear_functional_witness_existence.subgroup_membership_from_norm hC h_cond_3 hL X n hl hp he ?_
    rw [← hq]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose m hm using hmem
  refine ⟨_, m, fun i => ?_, rfl⟩
  simp only [hm i, sub_add_cancel]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
