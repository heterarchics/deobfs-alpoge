import Proofs.witt_vector_filtration_7

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem weight_shift_additive (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : grid_index_type dep) :
    field_extension_degree p (fun l => τ l + δ) a = field_extension_degree p τ a + δ * field_extension_degree p 1 a := by
  simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

private theorem ev_witt_truncation_invariant {p : ℕ} {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    {z z' : witt_vector_family p ι S} (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' :=
  MvPolynomial.algHom_ext fun v => by simpa [ev] using h v.1.1 v.1.2 v.2

private theorem ev_commutes_with_algebra_map_number_field_height_witt {p : ℕ} [Fact p.Prime] {K ι S S' : Type} [Field K] [CommRing S]
    [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ) (ψ : S →ₐ[K] S') (z : witt_vector_family p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) =
      ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) :=
  MvPolynomial.algHom_ext fun v => by simp [ev]

private theorem frobenius_preserves_filtered_ideal (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (κ : Type)
    (d n k : ℕ) (e : Fin d → Fin d → WittVector p K) {P : computable_with_exp_bound K (fun _ : κ × Fin d => n)}
    (hP : P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ × Fin d => n) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ × Fin d => n) K 1 k) :
    witt_vector_endomorphism p K κ d n e P ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ × Fin d => n) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ × Fin d => n) K 1 k := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hP
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd := monomial_filtration_bound_number_field_height_witt p K κ d n e (fun _ => 1) a
  rw [weight_eq_submodule, mem_restrictSupport_iff] at hd
  have total_coeff_degree : ∀ b ∈ (witt_vector_endomorphism p K κ d n e (monomial a 1)).support,
      field_extension_degree p (1 : κ × Fin d → ℝ) b = field_extension_degree p 1 a := fun b hb => hd hb
  refine Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · change 1 ≤ field_extension_degree p 1 b
    exact (total_coeff_degree b hb).ge.trans' (h1 ha)
  · change field_extension_degree p 1 b ≤ k
    exact (total_coeff_degree b hb).le.trans (h2 ha)

theorem null_ideal_monotone_map (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ κ' φ : Type}
    {n k k' s : ℕ} {ψ : computable_with_exp_bound K (fun _ : ν => n) →ₐ[K] computable_with_exp_bound K (fun _ : ν => n)}
    {r : witt_vector_family p κ (computable_with_exp_bound K fun _ : ν => n)} {r' : witt_vector_family p κ' (computable_with_exp_bound K fun _ : ν => n)} {τ τ' : ν → ℝ}
    {γ γ' : ℕ → ℝ} {U U' : ℕ → φ → computable_with_exp_bound K fun _ : ν => n}
    (hD : (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k')
    (hB : ∀ j < s, (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K τ (γ j)).map
      ψ.toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k' ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K τ' (γ' j))
    (h0 : (bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r).map ψ.toLinearMap ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k' r')
    (hU : ∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) :
    (bounded_height_framework.null p K n k r τ γ U s).map ψ.toLinearMap ≤ bounded_height_framework.null p K n k' r' τ' γ' U' s := by
  suffices ∀ j ≤ s,
      (bounded_height_framework.null p K n k r τ γ U j).map ψ.toLinearMap ≤ bounded_height_framework.null p K n k' r' τ' γ' U' j
      from
    this s le_rfl
  intro j hj
  induction j with
  | zero => simp [bounded_height_framework.null]
  | succ j ih =>
    have ih := ih (Nat.le_of_succ_le hj)
    rw [bounded_height_framework.null, bounded_height_framework.null, Submodule.map_sup]
    refine sup_le_sup ih ((Submodule.map_inf_le _).trans (inf_le_inf (hB j hj) ?_))
    refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
    rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
    have h_deformation : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact hU j hj f
    exact mul_le_mul' (sup_le_sup (sup_le_sup h_deformation h0) ih) hD

theorem shifted_filtration_ideal_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ)
    (τ : ν → ℝ) {δ : ℝ} (γ : ℝ) (hδ : 0 ≤ δ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K τ γ ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k) := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hQ
  rw [mem_closed_sublevel_iff] at h1 h2 ⊢
  intro a ha
  rw [weight_shift_additive]
  linarith [mul_le_mul_of_nonneg_left (h1 a ha) hδ, h2 a ha]

theorem coefficient_relation_ideal_containment (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ : Type}
    {d n : ℕ} (k : ℕ) (ψ : computable_with_exp_bound K (fun _ : ν => n) →ₐ[K] computable_with_exp_bound K (fun _ : ν => n))
    (e : Fin d → Fin d → WittVector p K) (r r' : witt_vector_family p (κ × Fin d) (computable_with_exp_bound K fun _ : ν => n))
    (h : ∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) :
    (bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r).map ψ.toLinearMap ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r' := by
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨witt_vector_endomorphism p K κ d n e P, frobenius_preserves_filtered_ideal p κ d n k e hP, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, endomorphism_composition_formula, ← AlgHom.comp_apply, ev_commutes_with_algebra_map_number_field_height_witt]
  refine DFunLike.congr_fun (ev_witt_truncation_invariant n fun l j hj => ?_) P
  rw [MvPolynomial.algebraMap_eq]
  exact (h l.1 l.2 j hj).symm

end multivariate_polynomial_homogeneous.number_field_height_witt
