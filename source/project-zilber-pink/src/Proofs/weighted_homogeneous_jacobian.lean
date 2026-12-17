module
public import Proofs.formally_unramified_jacobian
public import Proofs.taylor_etale_localization
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

open MvPolynomial

namespace derivation_lift_etale_smooth

variable {A V : Type*} [CommRing A] [Fintype V] [DecidableEq V]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

omit [Fintype V] [DecidableEq V] in
private lemma finsupp_weight_nat_to_int (wt : V → ℕ) (e : V →₀ ℕ) :
    Finsupp.weight (fun v ↦ (wt v : ℤ)) e = (Finsupp.weight wt e : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  push_cast
  rfl

omit [Fintype V] [DecidableEq V] in
private lemma weighted_homogeneous_nat_to_int {wt : V → ℕ} {φ : MvPolynomial V A} {m : ℕ}
    (h : φ.IsWeightedHomogeneous wt m) :
    φ.IsWeightedHomogeneous (fun v ↦ (wt v : ℤ)) (m : ℤ) := by
  intro d hd
  rw [finsupp_weight_nat_to_int, h hd]

omit [Fintype V] in
private lemma weighted_homogeneous_int_to_nat {wt : V → ℕ} {φ : MvPolynomial V A} {D : ℤ}
    (h : φ.IsWeightedHomogeneous (fun v ↦ (wt v : ℤ)) D) :
    ∃ m, φ.IsWeightedHomogeneous wt m := by
  by_cases hφ : φ = 0
  · exact ⟨0, hφ ▸ isWeightedHomogeneous_zero _ _ _⟩
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hφ
  refine ⟨Finsupp.weight wt d, fun d' hd' ↦ ?_⟩
  have := (h hd').trans (h hd).symm
  rw [finsupp_weight_nat_to_int, finsupp_weight_nat_to_int] at this
  exact_mod_cast this

omit [Fintype V] in
private lemma jacobian_determinant_weighted_homogeneous (wt : V → ℕ) {b : Finset V}
    (eqn : b → MvPolynomial V A) (h_separation_6 : ∀ i, ∃ m, (eqn i).IsWeightedHomogeneous wt m) :
    ∃ m, (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det.IsWeightedHomogeneous wt m := by
  choose m hm using h_separation_6
  refine weighted_homogeneous_int_to_nat (D := ∑ i, (m i : ℤ) - ∑ i : b, (wt i : ℤ)) ?_
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have H_product_rule : (∏ i : b, pderiv (i : V) (eqn (σ i))).IsWeightedHomogeneous (fun v ↦ (wt v : ℤ))
      (∑ i, ((m (σ i) : ℤ) - wt i)) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ ↦
      IsWeightedHomogeneous.pderiv (weighted_homogeneous_nat_to_int (hm (σ i))) (sub_add_cancel _ _)
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i ↦ (m i : ℤ))] at H_product_rule
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact H_product_rule
  · rw [Units.neg_smul, one_smul]; exact H_product_rule.neg

omit [Fintype V] [DecidableEq V] in
private lemma weighted_component_mul_homogeneous (wt : V → ℕ) {G : MvPolynomial V A} {k : ℕ}
    (hG : G.IsWeightedHomogeneous wt k) (u : MvPolynomial V A) (m : ℕ) :
    weightedHomogeneousComponent wt (m + k) (u * G) = weightedHomogeneousComponent wt m u * G := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := weightedHomogeneousSubmodule A wt)
    (a := u) (n := m + k) hG (Nat.le_add_left k m)
  have e : ∀ (x : MvPolynomial V A) (n : ℕ),
      (DirectSum.decompose (weightedHomogeneousSubmodule A wt) x n : MvPolynomial V A) =
        weightedHomogeneousComponent wt n x :=
    fun x n ↦ weightedDecomposition.decompose'_apply A wt x n
  rwa [e, e, Nat.add_sub_cancel] at this

theorem weighted_jacobian_tale_criterion [IsNoetherianRing A] (wt : V → ℕ)
    (I : Ideal (MvPolynomial V A))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent wt m G ∈ I) (b : Finset V)
    (t : MvPolynomial V A) {d : ℕ} (ht : t.IsWeightedHomogeneous wt d)
    (h : (aeval (fun v : {v // v ∉ b} ↦
      algebraMap (MvPolynomial V A ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))
        (Ideal.Quotient.mk I (X v))) :
      MvPolynomial {v // v ∉ b} A →ₐ[A] Localization.Away (Ideal.Quotient.mk I t)).toRingHom.Etale) :
    ∃ (n : ℕ) (eqn : Fin n → b → MvPolynomial V A) (Δ : Fin n → MvPolynomial V A),
      (∀ α i, eqn α i ∈ I) ∧ (∀ α, ∃ m, (Δ α).IsWeightedHomogeneous wt m) ∧
      (∀ α, (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, t ∣ Δ α) ∧ t ∈ (I ⊔ Ideal.span (Set.range Δ)).radical := by
  classical
  let s : Set (MvPolynomial V A) := {G | G ∈ I ∧ ∃ m, G.IsWeightedHomogeneous wt m}
  have hs : Ideal.span s = I := by
    refine le_antisymm (Ideal.span_le.2 fun G hG ↦ hG.1) fun G hG ↦ ?_
    have hsum := sum_weightedHomogeneousComponent wt G
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G)] at hsum
    rw [← hsum]
    exact Ideal.sum_mem _ fun m _ ↦ Ideal.subset_span
      ⟨hI G hG m, m, weightedHomogeneousComponent_isWeightedHomogeneous m G⟩
  let S : Set (MvPolynomial V A) := {Δ | ∃ eqn : b → MvPolynomial V A, (∀ i, eqn i ∈ I) ∧
      (∃ m, Δ.IsWeightedHomogeneous wt m) ∧
      (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det ∣ Δ ∧
      (∀ G ∈ I, Δ * G ∈ Ideal.span (Set.range eqn)) ∧ t ∣ Δ}
  have hlocal : ∀ q : Ideal (MvPolynomial V A), q.IsPrime → I ≤ q → t ∉ q → ∃ Δ ∈ S, Δ ∉ q := by
    intro q hq hIq specialization_condition_convergence
    obtain ⟨eqn, heqs, differentiability_of_matrix_determinant⟩ :=
      jacobian_determinant_nonzero_mod_prime I s hs b t h.formallyUnramified q hIq specialization_condition_convergence
    have h_eqn_in_ideal : ∀ i, eqn i ∈ I := fun i ↦ (heqs i).1
    obtain ⟨u, h_exists_u_2, hu⟩ :=
      noetherian_etale_localization_existence I b t h q hIq specialization_condition_convergence eqn h_eqn_in_ideal differentiability_of_matrix_determinant
    have left_kernel_of_one_minus_eps : (Ideal.span (Set.range eqn)).IsHomogeneous (weightedHomogeneousSubmodule A wt) :=
      Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact (heqs i).2)
    obtain ⟨m, integrality_iff_real_cast⟩ : ∃ m, weightedHomogeneousComponent wt m u ∉ q := by
      by_contra! cubic_diophantine_bound_for_helper_fn
      apply h_exists_u_2
      have hsum := sum_weightedHomogeneousComponent wt u
      rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp u)] at hsum
      rw [← hsum]
      exact Ideal.sum_mem _ fun m _ ↦ cubic_diophantine_bound_for_helper_fn m
    have hum : ∀ G ∈ I, weightedHomogeneousComponent wt m u * G ∈ Ideal.span (Set.range eqn) := by
      intro G hG
      rw [← hs] at hG
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hG
      · rintro G ⟨h_g_in_i, k, hk⟩
        rw [← weighted_component_mul_homogeneous wt hk]
        exact weightedHomogeneousComponent_mem_of_mem A wt left_kernel_of_one_minus_eps (hu G h_g_in_i) _
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]
        exact add_mem hx hy
      · intro a x _ hx
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ _ hx
    obtain ⟨d0, moller_character_formula⟩ := jacobian_determinant_weighted_homogeneous wt eqn fun i ↦ (heqs i).2
    refine ⟨(Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det *
      weightedHomogeneousComponent wt m u * t, ⟨eqn, h_eqn_in_ideal,
        ⟨_, (moller_character_formula.mul (weightedHomogeneousComponent_isWeightedHomogeneous m u)).mul ht⟩,
        dvd_mul_of_dvd_left (dvd_mul_right _ _) _, fun G hG ↦ ?_, dvd_mul_left _ _⟩, ?_⟩
    · have := Ideal.mul_mem_left _ (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det
        (hum (t * G) (I.mul_mem_left t hG))
      convert this using 1
      ring
    · intro hmem
      rcases hq.mem_or_mem hmem with h1 | h1
      · rcases hq.mem_or_mem h1 with h2 | h2
        · exact differentiability_of_matrix_determinant h2
        · exact integrality_iff_real_cast h2
      · exact specialization_condition_convergence h1
  have delta_bound_hypothesis : t ∈ (I ⊔ Ideal.span S).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro q ⟨h_rho_cond_2, hq⟩
    by_contra specialization_condition_convergence
    obtain ⟨Δ, hΔ, h_local_obtain⟩ := hlocal q hq (le_sup_left.trans h_rho_cond_2) specialization_condition_convergence
    exact h_local_obtain (h_rho_cond_2 (Ideal.mem_sup_right (Ideal.subset_span hΔ)))
  obtain ⟨k, hk⟩ := delta_bound_hypothesis
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hk
  obtain ⟨T, hTS, h_case⟩ := Submodule.mem_span_finite_of_mem_span hc
  have cone_satisfaction : ∀ α : Fin T.card, (T.equivFin.symm α : MvPolynomial V A) ∈ S :=
    fun α ↦ hTS (T.equivFin.symm α).2
  choose eqn h_separation_6 hhom differentiability_of_matrix_determinant h_deformation h_det_bound_8 using cone_satisfaction
  refine ⟨T.card, eqn, fun α ↦ T.equivFin.symm α, h_separation_6, hhom, differentiability_of_matrix_determinant, h_deformation, h_det_bound_8, k, ?_⟩
  rw [← hac]
  refine Submodule.add_mem_sup ha (Submodule.span_mono ?_ h_case)
  intro x hx
  exact ⟨T.equivFin ⟨x, hx⟩, by simp⟩

end derivation_lift_etale_smooth
