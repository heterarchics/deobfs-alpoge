import Proofs.fiberwise_factorization_shift

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
open integral_covering_and_lifting (step_function_structure_matrix_step_filtration_foundations leading_term_at_k)
open discriminant_fiber_algebra (quadratic_extension_data shift)

private theorem eval_neg_smul (p : ℕ → ℂ) (c : ℂ) (y : ℂ⸨X⸩) : gen_element_of_index_schanuel_main_existence p (c • y) = c * gen_element_of_index_schanuel_main_existence p y := by
  simp only [gen_element_of_index_schanuel_main_existence, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, mul_finsum]

private theorem transformed_poly_degree {k d : ℕ} (hk : 0 < k) (v : integral_data k d) (T : ℂ) : (v.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : configuration_type_transcendence_size_parameter_2 k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree < k := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.2)
  have hF : v.F T = X ^ k + (-C (T ^ (k + 1)) + ∑ p : configuration_type_transcendence_size_parameter_2 k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    simp only [integral_data.F]
    ring
  rw [hF, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private theorem transformed_poly_scale_roots {k d : ℕ} (κ : ℂ) (v : integral_data k d) (T : ℂ) (hk : 0 < k) :
    (v.loc_scale κ).F (κ ^ k * T) = (v.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, transformed_poly_degree hk]
  simp only [integral_data.F, integral_data.loc_scale, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', coroot_commutes_with_other_e⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have exp_nilpotent_intertiner : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, exp_nilpotent_intertiner]
    ring
  · simp

private theorem scale_roots_separable_iff_root_continuity_and_factorization {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) :
    (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem scaled_pair_mem_iff {k d : ℕ} {κ : ℂ} (hκ : κ ≠ 0) (hk : 0 < k) (v : integral_data k d) (z : ℂ × ℂ) :
    (κ ^ k * z.1, κ ^ (k + 1) * z.2) ∈ (v.loc_scale κ).def_X univ ↔ z ∈ v.def_X univ := by
  have hk₂ := pow_ne_zero (k + 1) hκ
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [mem_univ, true_and]
  rw [transformed_poly_scale_roots κ v _ hk, scale_roots_separable_iff_root_continuity_and_factorization hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
    mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]

private theorem subalgebra_smul_coe_hahn_series {A : Subalgebra ℂ ℂ⸨X⸩} (c : ℂ) (y : A) : ((c • y : A) : ℂ⸨X⸩) = c • (y : ℂ⸨X⸩) := by
  have h : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, HahnSeries.C_mul_eq_smul]

private def equiv_of_related_curves {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.matroid_isomorphism C' μ Φ) :
    C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

private theorem equiv_of_equivalence_coeq_apply {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.matroid_isomorphism C' μ Φ)
    (y : C.ring) : (equiv_of_related_curves h y : ℂ⸨X⸩) = Φ y := rfl

theorem alg_equiv_adjoin_integrality : xi_implies_property := by
  intro e k d n κ u hk
  have hκ : (κ : ℂ) ≠ 0 := κ.ne_zero
  have eval2_homogeneous_scaling_compatible_embedding_lifting := e.graded_unit_scaling_alg_hom k d κ u.1 hκ hk
  have gaussian_embedding_property : Function.Injective fun x : ℂ => (κ : ℂ) ^ k * x := mul_right_injective₀ (pow_ne_zero k hκ)
  have h_gauss_emb : Function.Injective fun x : ℂ => (κ : ℂ) ^ (k + 1) * x :=
    mul_right_injective₀ (pow_ne_zero (k + 1) hκ)
  have homogeneous_scaling_identity : (u.loc_scale κ).2 = Prod.map (fun x : ℂ => (κ : ℂ) ^ k * x) (fun x : ℂ => (κ : ℂ) ^ (k + 1) * x) ∘ u.2 :=
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u.1.loc_scale κ).sub_equiv_mapped_inductive ∧ _ ↔ u.1.sub_equiv_mapped_inductive ∧ _
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting.2.1, homogeneous_scaling_identity, (Function.Injective.prodMap gaussian_embedding_property h_gauss_emb).of_comp_iff]
  · change (u.1.loc_scale κ).good_function_structure_probabilistic_independence_bounds ∧ _ ↔ u.1.good_function_structure_probabilistic_independence_bounds ∧ _
    exact and_congr (and_congr eval2_homogeneous_scaling_compatible_embedding_lifting.2.1 eval2_homogeneous_scaling_compatible_embedding_lifting.1)
      (and_congr (forall_congr' fun i => scaled_pair_mem_iff hκ hk u.1 (u.2 i)) (gaussian_embedding_property.of_comp_iff fun i => (u.2 i).1))
  · intro g M M' Φ a a' b b' hg hM hM' hiso
    have hg' : 2 * g ≤ k + 1 := hg.trans k.le_succ
    have h_towertower := e.lattice_reduction_axioms g ℂ M.tostep_function_structure_matrix_step_filtration_foundations hM.1
    have e_g_complex := e.lattice_reduction_axioms g ℂ M'.tostep_function_structure_matrix_step_filtration_foundations hM'.1
    have h_cone_admissibility := fun i => ((e.points ℂ g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 M'.tostep_function_structure_matrix_step_filtration_foundations _ Φ hM'.1 hiso.1
    have huniq : ∀ i p', is_cone_point M'.tostep_function_structure_matrix_step_filtration_foundations p' → (∀ j, M.val i j = gen_element_of_index_schanuel_main_existence p' (Φ (M.f j))) → p' = M'.val i :=
      fun i p' hp' h => (h_cone_admissibility i).1.unique ⟨hp', h⟩ ⟨hM'.2 i, hiso.2 i⟩
    have complex_sign_to_zmod2 : ∀ i, ∀ y ∈ M.ring, gen_element_of_index_schanuel_main_existence (M.val i) y = gen_element_of_index_schanuel_main_existence (M'.val i) (Φ y) :=
      fun i => (h_cone_admissibility i).2 _ (hM'.2 i) (hiso.2 i)
    have E := (equiv_of_related_curves hiso.1).toRingEquiv
    refine ⟨⟨fun h => ⟨?_, fun i j hij => h.2 (funext fun l => by rw [hiso.2 i l, hiso.2 j l, hij])⟩,
      fun h => ⟨?_, fun i j hij => h.2 (huniq i (M'.val j) (hM'.2 j) fun l => by rw [hij]; exact hiso.2 j l).symm⟩⟩,
      fun phi_cont_diff h_param_9 hu => ⟨fun φ f hφ hf => ?_, fun i => ?_⟩⟩
    · have := h.1
      exact .of_equiv E
    · have := h.1
      exact .of_equiv E.symm
    · have h_max_ideal_prop : leading_term_at_k k φ.1 := ((h_towertower.2.2.2.1 k hg φ.1).2 ⟨a, hφ⟩).2
      have hfm : leading_term_at_k (k + 1) f.1 := ((h_towertower.2.2.2.1 (k + 1) hg' f.1).2 ⟨a', hf⟩).2
      have hb := ((e_g_complex.2.2.2.1 k hg _).2 ⟨b, rfl⟩).1
      have hb' := ((e_g_complex.2.2.2.1 (k + 1) hg' _).2 ⟨b', rfl⟩).1
      refine eval2_homogeneous_scaling_compatible_embedding_lifting.2.2 _ _ (equiv_of_related_curves hiso.1) φ f ⟨_, hb⟩ ⟨_, hb'⟩ h_max_ideal_prop hfm (Subtype.ext ?_) (Subtype.ext ?_)
        (hu.1 _ _ rfl rfl)
      · rw [equiv_of_equivalence_coeq_apply, hφ, phi_cont_diff, subalgebra_smul_coe_hahn_series]
      · rw [equiv_of_equivalence_coeq_apply, hf, h_param_9, subalgebra_smul_coe_hahn_series]
    · have ha := ((h_towertower.2.2.2.1 k hg _).2 ⟨a, rfl⟩).1
      have ha' := ((h_towertower.2.2.2.1 (k + 1) hg' _).2 ⟨a', rfl⟩).1
      change ((κ : ℂ) ^ k * (u.2 i).1, (κ : ℂ) ^ (k + 1) * (u.2 i).2) = _
      rw [complex_sign_to_zmod2 i _ ha, complex_sign_to_zmod2 i _ ha', phi_cont_diff, h_param_9, eval_neg_smul, eval_neg_smul, hu.2 i]

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
