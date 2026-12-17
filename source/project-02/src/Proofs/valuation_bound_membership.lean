import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem span_eq_self_of_submodule_set {M : Type} [AddCommGroup M] [Module k M] (s : Set M)
    (h0 : (0 : M) ∈ s) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, a ∈ s → b ∈ s → a + b ∈ s)
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : k) a, a ∈ s → c • a ∈ s) (x : M) : x ∈ Submodule.span k s ↔ x ∈ s := by
  let p : Submodule k M :=
    { carrier := s
      add_mem' := fun ha hb => bound_add_diophantine_approximation_bounds_7 _ _ ha hb
      zero_mem' := h0
      smul_mem' := fun c _ hx => aeval_scaling_homogeneous_norm_and_integral_dependence c _ hx }
  exact ⟨fun hx => (Submodule.span_le (p := p)).mpr subset_rfl hx,
    fun hx => Submodule.subset_span hx⟩

private theorem membership_finite_exceptional_loci (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (α : valuation_subring_data_reduced_basis_valuation k F → F) :
    α ∈ finite_support_valuations_span k F ↔ {P : valuation_subring_data_reduced_basis_valuation k F | ¬ P.upper_tail_sup 0 (α P)}.Finite := by
  unfold finite_support_valuations_span
  refine span_eq_self_of_submodule_set _ ?_ ?_ ?_ α
  · exact Set.finite_empty.subset fun P hP => hP (P.zero_base_valuation_arithmetic_laurent_series 0)
  · intro a b ha hb
    refine (Set.Finite.union ha hb).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.add_apply] at hP ⊢
    by_contra h
    push Not at h
    exact hP (hA k F P 0 _ _ h.1 h.2)
  · intro c a ha
    refine Set.Finite.subset ha fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Algebra.smul_def] at hP ⊢
    intro h
    exact hP (by simpa using P.field_valuation_mul hM (P.zero_algebraMap hC c) h)

private theorem membership_via_valuation_bound (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (E : divisor_data k F)
    (α : valuation_subring_data_reduced_basis_valuation k F → F) : α ∈ bounded_by_divisor_span E ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(E P)) (α P) := by
  unfold bounded_by_divisor_span
  refine span_eq_self_of_submodule_set _ ?_ ?_ ?_ α
  · simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    exact fun P => P.zero_base_valuation_arithmetic_laurent_series _
  · intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact fun P => hA k F P _ _ _ (ha P) (hb P)
  · intro c a ha
    simp only [Set.mem_ofPred_eq, Algebra.smul_def] at ha ⊢
    exact fun P => by simpa using P.field_valuation_mul hM (P.zero_algebraMap hC c) (ha P)

private theorem valuation_bound_implies_membership_reduced_basis_valuation_2 (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (D : divisor_data k F)
    {α : valuation_subring_data_reduced_basis_valuation k F → F} (h : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(D P)) (α P)) : α ∈ finite_support_valuations_span k F := by
  rw [membership_finite_exceptional_loci hM hA hC]
  refine D.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hD
  exact hP (by simpa [hD] using h P)

private theorem scalar_mul_preserves_bounded (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (D : divisor_data k F)
    {q : F} (hq : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(D P)) q) {α : valuation_subring_data_reduced_basis_valuation k F → F} (hα : α ∈ finite_support_valuations_span k F) :
    (fun P => q * α P) ∈ finite_support_valuations_span k F := by
  rw [membership_finite_exceptional_loci hM hA hC] at hα ⊢
  refine (Set.Finite.union hα D.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
  by_contra h
  push Not at h
  exact hP (by simpa [h.2] using P.field_valuation_mul hM (hq P) h.1)

private theorem ring_hom_preserves_one_discriminant_height_main (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) : P.val (1 : F) = 1 := by
  have h : ∃ c : k, P.upper_tail_sup 1 (1 - algebraMap k F c) := ⟨1, Or.inl (by simp)⟩
  unfold valuation_subring_data_reduced_basis_valuation.val
  split_ifs
  have hc := Classical.choose_spec h
  generalize Classical.choose h = c at hc ⊢
  rw [← map_one (algebraMap k F), ← map_sub] at hc
  exact (sub_eq_zero.mp (P.valuation_algebra_map_one_iff_zero hC hc)).symm

private theorem nonvanishing_on_support_reduced_basis_valuation (hK : frame_K_formula) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (Φ : Frame k F)
    (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) : Φ.D z ≠ 0 := by
  intro hDz
  have hx : Φ.x ≠ 0 := by
    intro h
    have h1 := Φ.hD
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have norm_nonneg_z : z ≠ 0 := by
    intro h
    rw [h, P.valuation_alt_zero_maps_to_zero] at hz
    exact absurd hz (by norm_num)
  obtain ⟨N, hN2, h_descent_approx⟩ : ∃ N : ℕ, 2 ≤ N ∧ 2 ≤ (N : ℤ) + P.to_fin_conversion Φ.x :=
    ⟨(2 - P.to_fin_conversion Φ.x).toNat + 2, by omega, by omega⟩
  have exists_lift_with_decomposition : 2 ≤ P.to_fin_conversion (z ^ N * Φ.x) := by
    rw [hM k F P _ _ (pow_ne_zero _ norm_nonneg_z) hx, P.valuation_nat_pow_scales hM norm_nonneg_z, hz]
    omega
  have h_z_plus_nonzero : z + z ^ N * Φ.x ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, P.valuation_neg_symmetry hM] at hz
    omega
  have hzw : P.to_fin_conversion (z + z ^ N * Φ.x) = 1 := by
    have h1 : P.upper_tail_sup 1 (z + z ^ N * Φ.x) :=
      hA k F P 1 _ _ (Or.inr hz.ge) (Or.inr (by omega))
    have h_coeff_eq_15 := (P.iff_le_valuation h_z_plus_nonzero).mp h1
    by_contra kernel_nonzero
    have h2 : P.upper_tail_sup 2 (z + z ^ N * Φ.x - z ^ N * Φ.x) :=
      P.val_sub_valuation_algebraic_properties_3 hM hA (Or.inr (by omega)) (Or.inr exists_lift_with_decomposition)
    rw [add_sub_cancel_right, P.iff_le_valuation norm_nonneg_z] at h2
    omega
  have hD : Φ.D (z + z ^ N * Φ.x) = z ^ N := by
    rw [map_add, hDz, zero_add, Derivation.leibniz, Derivation.leibniz_pow, hDz, Φ.hD]
    simp
  have e1 := hK k F Φ P z hz
  have e2 := hK k F Φ P _ hzw
  rw [hDz, P.valuation_alt_zero_maps_to_zero] at e1
  rw [hD, P.valuation_nat_pow_scales hM norm_nonneg_z, hz] at e2
  omega

private theorem primes_nonempty (hI : valuation_ring_membership_char) (h_val_bound_23 : valuation_ring_finite_dimensional) : Nonempty (valuation_subring_data_reduced_basis_valuation k F) := by
  by_contra kernel_nonzero
  rw [not_nonempty_iff] at kernel_nonzero
  have htop : bounded_element_submodule k (0 : divisor_data k F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [hI k F]
    intro P
    exact kernel_nonzero.elim P
  have hfin : FiniteDimensional k (⊤ : Submodule k F) := htop ▸ h_val_bound_23 k F 0
  have : FiniteDimensional k F := Module.Finite.equiv Submodule.topEquiv
  obtain ⟨x, hx, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := k) (F := F)
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

private theorem dimension_formula_frame (h_dual_deriv_3 : valuation_implication_chain) (h_uniform_finrank : uniform_finrank_degree_relation) (h_intro_var_34 : frame_linear_form_existence) (hI : valuation_ring_membership_char)
    (h_val_bound_23 : valuation_ring_finite_dimensional) (hRS : frame_evaluation_formula) (hK : frame_K_formula) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hP : valuation_surjective_reduced_basis_valuation) (Φ : Frame k F) (E : divisor_data k F) :
    principal_divisor_class_rank k E = Module.finrank k (bounded_element_submodule k (Φ.K - E)) := by
  obtain ⟨γ, hγ⟩ := h_uniform_finrank k F
  have : FiniteDimensional k (principal_divisor_class_type k E) := (hγ E).1
  have : FiniteDimensional k (bounded_element_submodule k (Φ.K - E)) := h_val_bound_23 k F _
  obtain ⟨lam, is_homogeneous_2, hdiag⟩ := h_intro_var_34 k F Φ
  have hL : ∀ q : F, q ∈ bounded_element_submodule k (Φ.K - E) → ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-((Φ.K - E) P)) q :=
    fun q hq => (hI k F _ q).mp hq
  have cone_height_bound : ∀ q : F, q ∈ bounded_element_submodule k (Φ.K - E) → ∀ a : valuation_subring_data_reduced_basis_valuation k F → F, ∀ P : valuation_subring_data_reduced_basis_valuation k F,
      P.upper_tail_sup (-(E P)) (a P) → P.upper_tail_sup (-(Φ.K P)) (q * a P) := by
    intro q hq a P ha
    have h := P.field_valuation_mul hM (hL q hq P) ha
    rwa [Finsupp.sub_apply, show -(Φ.K P - E P) + -(E P) = -(Φ.K P) by ring] at h
  let C : bounded_element_submodule k (Φ.K - E) →ₗ[k] finite_support_valuations_span k F →ₗ[k] k :=
    LinearMap.mk₂ k (fun q α => lam (fun P => (q : F) * (α : valuation_subring_data_reduced_basis_valuation k F → F) P))
      (fun q₁ q₂ α => by rw [← map_add]; congr 1; ext P; simp [add_mul])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_assoc])
      (fun q α₁ α₂ => by rw [← map_add]; congr 1; ext P; simp [mul_add])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_left_comm])
  have h_cq_alpha_eq_lam : ∀ q α, C q α = lam (fun P => (q : F) * (α : valuation_subring_data_reduced_basis_valuation k F → F) P) := fun _ _ => rfl
  have existence_of_differentiable_determinant_function : Submodule.comap (finite_support_valuations_span k F).subtype (bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F) ≤ LinearMap.ker C.flip := by
    intro α hα
    rw [LinearMap.mem_ker]
    ext q
    rw [LinearMap.flip_apply, h_cq_alpha_eq_lam, LinearMap.zero_apply]
    rw [Submodule.mem_comap, Submodule.mem_sup] at hα
    obtain ⟨y, hy, d, hd, h_directed⟩ := hα
    have hsplit : (fun P => (q : F) * (α : valuation_subring_data_reduced_basis_valuation k F → F) P) =
        (fun P => (q : F) * y P) + (fun P => (q : F) * d P) := by
      rw [Submodule.subtype_apply] at h_directed
      ext P
      rw [← h_directed]
      simp [mul_add]
    rw [hsplit, map_add]
    have hy' := (membership_via_valuation_bound hM hA hC E y).mp hy
    have h1 : lam (fun P => (q : F) * y P) = 0 := by
      rw [is_homogeneous_2 _ (valuation_bound_implies_membership_reduced_basis_valuation_2 hM hA hC Φ.K fun P => cone_height_bound q q.2 y P (hy' P)) ∅
        (fun P _ => cone_height_bound q q.2 y P (hy' P)), Finset.sum_empty]
    have h2 : lam (fun P => (q : F) * d P) = 0 := by
      apply hdiag
      obtain ⟨f, rfl⟩ := hd
      exact ⟨(q : F) * f, by ext P; simp⟩
    rw [h1, h2, add_zero]
  have additive_surjective_kernel_lattice : LinearMap.ker C.flip ≤ Submodule.comap (finite_support_valuations_span k F).subtype (bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F) := by
    intro α hα
    rw [LinearMap.mem_ker] at hα
    have hα0 : ∀ q : bounded_element_submodule k (Φ.K - E), lam (fun P => (q : F) * (α : valuation_subring_data_reduced_basis_valuation k F → F) P) = 0 :=
      fun q => by rw [← h_cq_alpha_eq_lam, ← LinearMap.flip_apply, hα, LinearMap.zero_apply]
    set a : valuation_subring_data_reduced_basis_valuation k F → F := (α : valuation_subring_data_reduced_basis_valuation k F → F) with a_norm_sq
    have ha : a ∈ finite_support_valuations_span k F := α.2
    have hT : {P : valuation_subring_data_reduced_basis_valuation k F | ¬ P.upper_tail_sup (-(E P)) (a P)}.Finite := by
      refine (Set.Finite.union ((membership_finite_exceptional_loci hM hA hC a).mp ha) E.support.finite_toSet).subset
        fun P hP => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
      by_contra h
      push Not at h
      exact hP (by simpa [h.2] using h.1)
    have hout : ∀ P ∉ hT.toFinset, P.upper_tail_sup (-(E P)) (a P) := by
      intro P hP
      by_contra h
      exact hP ((Set.Finite.mem_toFinset hT).mpr h)
    have hRE : Φ.R 1 (-E) = bounded_element_submodule k (Φ.K - E) := by
      unfold Frame.R
      rw [one_smul, sub_eq_add_neg]
    obtain ⟨f, bilinear_form_action_on_f_i, h_f_bound_2⟩ := (h_dual_deriv_3 k F Φ E hT.toFinset a).mpr (by
      intro q hq
      rw [hRE] at hq
      have h := is_homogeneous_2 _ (scalar_mul_preserves_bounded hM hA hC _ (hL q hq) ha) hT.toFinset
        (fun P hP => cone_height_bound q hq a P (hout P hP))
      rw [hα0 ⟨q, hq⟩] at h
      rw [h]
      exact Finset.sum_congr rfl fun P _ => by rw [mul_comm])
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup]
    refine ⟨a - fun _ => f, (membership_via_valuation_bound hM hA hC E _).mpr fun P => ?_, fun _ => f, ⟨f, rfl⟩,
      sub_add_cancel _ _⟩
    rw [Pi.sub_apply]
    by_cases hP : P ∈ hT.toFinset
    · have h := P.val_neg_valuation_algebraic_properties_3 hM (bilinear_form_action_on_f_i P hP)
      rwa [neg_sub] at h
    · exact P.val_sub_valuation_algebraic_properties_3 hM hA (hout P hP) (h_f_bound_2 P hP)
  let Ψ := (Submodule.comap (finite_support_valuations_span k F).subtype (bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F)).liftQ C.flip existence_of_differentiable_determinant_function
  have h_quotient_eq_3 : ∀ α q, Ψ (Submodule.Quotient.mk α) q = C q α := fun _ _ => rfl
  have hΨ : Function.Injective Ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ additive_surjective_kernel_lattice)
  have hB : Function.Injective Ψ.flip := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra zero_character_bounded_denominator
    have h_res_eq_zero : (q : F) ≠ 0 := fun h => zero_character_bounded_denominator (Subtype.ext h)
    obtain ⟨P⟩ := primes_nonempty (k := k) (F := F) hI h_val_bound_23
    have hz := P.valuation_uniformizer_val hP
    have norm_nonneg_z : P.frame_K_of_other_place ≠ 0 := P.valuation_uniformizer_is_nonzero hP
    have hDz := nonvanishing_on_support_reduced_basis_valuation hK hM hA Φ P hz
    let α₀ : valuation_subring_data_reduced_basis_valuation k F → F := fun Q => if Q = P then Φ.D P.frame_K_of_other_place / (P.frame_K_of_other_place * q) else 0
    have hα₀ : α₀ ∈ finite_support_valuations_span k F := by
      rw [membership_finite_exceptional_loci hM hA hC]
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      by_contra kernel_nonzero
      have hne' : Q ≠ P := Set.mem_singleton_iff.not.mp kernel_nonzero
      simp only [Set.mem_ofPred_eq, α₀, hne', ↓reduceIte] at hQ
      exact hQ (Q.zero_base_valuation_arithmetic_laurent_series 0)
    have complex_sign_to_zmod2 := LinearMap.congr_fun hq (Submodule.Quotient.mk ⟨α₀, hα₀⟩)
    rw [LinearMap.flip_apply, h_quotient_eq_3, h_cq_alpha_eq_lam, LinearMap.zero_apply] at complex_sign_to_zmod2
    have hsum := is_homogeneous_2 _ (scalar_mul_preserves_bounded hM hA hC _ (hL q q.2) hα₀) {P} (fun Q hQ => by
      rw [Finset.mem_singleton] at hQ
      simp only [α₀, hQ, ↓reduceIte, mul_zero]
      exact Q.zero_base_valuation_arithmetic_laurent_series _)
    rw [Finset.sum_singleton] at hsum
    have hqa : (q : F) * α₀ P = Φ.D P.frame_K_of_other_place / P.frame_K_of_other_place := by
      simp only [α₀, ↓reduceIte]
      field_simp
    have independent_on_Z : P.upper_tail_sup (-(Φ.K P) - 1) (Φ.D P.frame_K_of_other_place / P.frame_K_of_other_place) := by
      right
      rw [P.valuation_div_subtracts hM hDz norm_nonneg_z, hz, hK k F Φ P _ hz]
      omega
    have house_one_le_one_house_function_and_theta_polynomials : Φ.D P.frame_K_of_other_place / P.frame_K_of_other_place * P.frame_K_of_other_place / Φ.D P.frame_K_of_other_place = 1 := by
      field_simp
    rw [hqa, hRS k F Φ P _ _ hz independent_on_Z, house_one_le_one_house_function_and_theta_polynomials, ring_hom_preserves_one_discriminant_height_main hC P] at hsum
    exact one_ne_zero (hsum.symm.trans complex_sign_to_zmod2)
  have h1 := LinearMap.finrank_le_finrank_of_injective hΨ
  have h2 := LinearMap.finrank_le_finrank_of_injective hB
  have e1 : Module.finrank k (bounded_element_submodule k (Φ.K - E) →ₗ[k] k) = Module.finrank k (bounded_element_submodule k (Φ.K - E)) :=
    Subspace.dual_finrank_eq
  have e2 : Module.finrank k (principal_divisor_class_type k E →ₗ[k] k) = Module.finrank k (principal_divisor_class_type k E) :=
    Subspace.dual_finrank_eq
  unfold principal_divisor_class_rank
  exact le_antisymm (h1.trans e1.le) (h2.trans e2.le)

theorem implies_conj_prop_g : conj_prop_f := by
  intro h_dual_deriv_3 h_uniform_finrank h_intro_var_34 hI h_val_bound_23 h_extra_hyp h_extra_36 hRS hK h_extra_9 hM hA hC h_admissible_2 hP k F _ _ _ _ Φ E
  exact dimension_formula_frame h_dual_deriv_3 h_uniform_finrank h_intro_var_34 hI h_val_bound_23 hRS hK hM hA hC hP Φ E

end bounded_height_framework.reduced_basis_valuation
