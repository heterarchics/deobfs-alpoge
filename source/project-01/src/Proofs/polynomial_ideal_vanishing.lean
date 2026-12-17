module
public import Proofs.ideal_containment_conjecture
public import Proofs.gaussian_theta_homogeneous

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.polynomial_ideal_vanishing

open MvPolynomial

variable {g M : ℕ}

private theorem eval2_hom_comp {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P z =
      eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P :=
  MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P

private theorem ideal_membership_iff_vanishing_gaussian_theta_transformations_6 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    P ∈ extended_vanishing_ideal L i τ M ↔ ∀ z, eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0 := by
  rw [extended_vanishing_ideal, RingHom.mem_ker, funext_iff]
  simp only [eval2_hom_comp, Pi.zero_apply]

private theorem eval2_differentiable {ι L E : Type} [Field L] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : L →+* ℂ) {r : ι → E → ℂ} (hr : ∀ c, Differentiable ℂ (r c)) (Q : MvPolynomial ι L) :
    Differentiable ℂ fun t => eval₂ i (fun c => r c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact differentiable_const (i a)
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hr c)

private theorem homogeneous_eval2_scaling {ι L : Type} [Field L] (i : L →+* ℂ)
    {Q : MvPolynomial ι L} {e : ℕ} (hQ : Q.IsHomogeneous e) (a : ℂ) (x : ι → ℂ) :
    eval₂ i (fun c => a * x c) Q = a ^ e * eval₂ i x Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : ∑ c ∈ m.support, m c = e := by
    have := hQ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl fun c _ => mul_pow a (x c) (m c), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem polynomial_linear_indep_decomposition {ι L : Type} [Field L] [Algebra L ℂ] (P : MvPolynomial ι ℂ) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (Q : Fin m → MvPolynomial ι L), LinearIndependent L w ∧
      (∀ k α, (Q k).coeff α ≠ 0 → P.coeff α ≠ 0) ∧ P = ∑ k, C (w k) * map (algebraMap L ℂ) (Q k) := by
  classical
  set W : Submodule L ℂ := Submodule.span L ((fun α => P.coeff α) '' (↑P.support : Set (ι →₀ ℕ)))
  have : FiniteDimensional L W :=
    FiniteDimensional.span_of_finite L (P.support.finite_toSet.image _)
  have hmem : ∀ α, P.coeff α ∈ W := by
    intro α
    by_cases h : P.coeff α = 0
    · rw [h]; exact W.zero_mem
    · exact Submodule.subset_span ⟨α, by simpa [mem_support_iff] using h, rfl⟩
  set c := Module.finBasis L W
  set κ : (ι →₀ ℕ) → Fin (Module.finrank L W) → L := fun α => c.repr ⟨P.coeff α, hmem α⟩
  have hκ : ∀ α k, κ α k ≠ 0 → P.coeff α ≠ 0 := by
    intro α k h hc
    apply h
    have h0 : (⟨P.coeff α, hmem α⟩ : W) = 0 := Subtype.ext hc
    simp [κ, h0]
  set Q : Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun k => ∑ α ∈ P.support, monomial α (κ α k)
  have hQ : ∀ k β, (Q k).coeff β = κ β k := by
    intro k β
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hκ β k (Ne.symm h'))
  refine ⟨Module.finrank L W, fun k => c k, Q, ?_, ?_, ?_⟩
  · exact c.linearIndependent.map' W.subtype W.ker_subtype
  · intro k α h
    rw [hQ] at h
    exact hκ α k h
  · ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map]
    have hs := congrArg Subtype.val (c.sum_repr ⟨P.coeff α, hmem α⟩)
    rw [Submodule.coe_sum] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Submodule.coe_smul, Algebra.smul_def, mul_comm, hQ]

variable [Algebra dual_algebraic_closure_Q ℂ]

private theorem homogeneous_ideal_map_membership {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : is_admissible_theta τ) (hM : 0 < M)
    (hθ : ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z ≠ 0) (h_second_component_20 : DenseRange (affine_transform τ))
    (hdiff : ∀ c, Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)
    {H : MvPolynomial (derivation_rank_kernel_structure g M) ℂ} {d : ℕ} (hH : H.IsHomogeneous d)
    (hrel : H ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M) :
    H ∈ Ideal.map (MvPolynomial.map (algebraMap dual_algebraic_closure_Q ℂ)) (extended_vanishing_ideal dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q ℂ) τ M) := by
  obtain ⟨m, w, Q, hw, hsupp, kernel_ball_eq⟩ := polynomial_linear_indep_decomposition (L := dual_algebraic_closure_Q) H
  have log_height_bound_5 : ∀ k, (Q k).IsHomogeneous d := fun k _ hα => hH (hsupp k _ hα)
  have h_homogeneous_in_set : ∀ k (q : Fin g ⊕ Fin g → ℚ),
      eval₂ (algebraMap dual_algebraic_closure_Q ℂ) (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ (affine_transform τ q) c) (Q k) = 0 := by
    intro k q
    obtain ⟨y, κ, hy⟩ := hτ.2 M q hM
    have hκ : κ ≠ 0 := by
      rintro rfl
      exact hθ (affine_transform τ q) (by rw [hy, zero_smul])
    have hk : ∀ k, eval₂ (algebraMap dual_algebraic_closure_Q ℂ) (fun c => κ * algebraMap dual_algebraic_closure_Q ℂ (y c)) (Q k) =
        κ ^ d * algebraMap dual_algebraic_closure_Q ℂ (eval₂ (RingHom.id dual_algebraic_closure_Q) y (Q k)) := by
      intro k
      have h1 := homogeneous_eval2_scaling (algebraMap dual_algebraic_closure_Q ℂ) (log_height_bound_5 k) κ (algebraMap dual_algebraic_closure_Q ℂ ∘ y)
      have h2 := eval₂_comp_left (algebraMap dual_algebraic_closure_Q ℂ) (RingHom.id dual_algebraic_closure_Q) y (Q k)
      rw [RingHom.comp_id] at h2
      simp only [Function.comp_apply] at h1
      rw [h1, h2]
    have h0 := (ideal_membership_iff_vanishing_gaussian_theta_transformations_6 (RingHom.id ℂ) τ H).1 hrel (affine_transform τ q)
    rw [hy, kernel_ball_eq, eval₂_sum] at h0
    simp only [eval₂_mul, eval₂_C, eval₂_map, RingHom.id_comp, RingHom.id_apply, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, hk] at h0
    have h3 : κ ^ d * ∑ k, eval₂ (RingHom.id dual_algebraic_closure_Q) y (Q k) • w k =
        ∑ k, w k * (κ ^ d * algebraMap dual_algebraic_closure_Q ℂ (eval₂ (RingHom.id dual_algebraic_closure_Q) y (Q k))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def]
      ring
    rw [h0] at h3
    have hsum := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hκ)
    have hak := Fintype.linearIndependent_iff.1 hw _ hsum k
    rw [hy]
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hk, hak, map_zero, mul_zero]
  have h_in_vanishing_ideal : ∀ k, Q k ∈ extended_vanishing_ideal dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q ℂ) τ M := by
    intro k
    rw [ideal_membership_iff_vanishing_gaussian_theta_transformations_6]
    have hcont : Continuous fun z => eval₂ (algebraMap dual_algebraic_closure_Q ℂ) (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (Q k) :=
      (eval2_differentiable _ hdiff (Q k)).continuous
    have heq := h_second_component_20.equalizer hcont continuous_const (by funext q; exact h_homogeneous_in_set k q)
    exact fun z => congrFun heq z
  rw [kernel_ball_eq]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h_in_vanishing_ideal k))

public theorem main_dual_theorem : ideal_containment_conjecture := by
  intro _ g M τ hg hM hτ hθ h_second_component_20 hdiff P hP
  rw [← sum_homogeneousComponent P]
  exact Ideal.sum_mem _ fun d _ => homogeneous_ideal_map_membership hτ hM hθ h_second_component_20 hdiff
    (homogeneousComponent_isHomogeneous d P)
    (homogeneous_component_in_ideal_gaussian_theta_transformations_3 g M hg ℂ (RingHom.id ℂ) τ hτ.1 P hP d)

end bounded_height_framework_2.gaussian_theta_transformations.Dual.polynomial_ideal_vanishing
