import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace homogeneous_polynomial_extension

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem homogeneous_aeval_scaling_polynomial_evaluation_smoothness {σ A : Type} [CommRing A] [Algebra L A] {φ : MvPolynomial σ L} {n : ℕ}
    (h : φ.IsHomogeneous n) (c : A) (v : σ → A) :
    aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = n := (h.degree_eq_sum_deg_support hd).symm
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

def hom {N : ℕ} (P : MvPolynomial (Fin (N + 1)) L) (e : ℕ) : MvPolynomial (Fin (N + 1)) L :=
  ∑ k ∈ Finset.range (e + 1), homogeneousComponent k P * X 0 ^ (e - k)

theorem dehomogenized_is_homogeneous {N : ℕ} (P : MvPolynomial (Fin (N + 1)) L) (e : ℕ) :
    (hom P e).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk : k ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have := (homogeneousComponent_isHomogeneous k P).mul
    (isHomogeneous_X_pow (0 : Fin (N + 1)) (e - k))
  rwa [Nat.add_sub_cancel' hk] at this

theorem hom_aeval_eq_aeval {N : ℕ} (P : MvPolynomial (Fin (N + 1)) L) {e : ℕ} (he : P.totalDegree ≤ e)
    (v : Fin (N + 1) → K) (frame_derivative_formula : v 0 = 1) : aeval v (hom P e) = aeval v P := by
  have hsum : ∑ k ∈ Finset.range (e + 1), homogeneousComponent k P = P := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ he)) fun k _ hk =>
      homogeneousComponent_eq_zero k P (by simp at hk; omega)]
    exact sum_homogeneousComponent P
  conv_rhs => rw [← hsum]
  simp [hom, map_sum, frame_derivative_formula]

theorem dual_basis_of_independent (X : auxiliary_polynomial_system_height_bound_transcendence L K) (E : IntermediateField L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E) :
    ∃ (e : ℕ) (q : Fin (Y.M + 1) → MvPolynomial (Fin (X.M + 1)) L) (c : K), c ≠ 0 ∧
      ∀ i, (q i).IsHomogeneous e ∧ aeval X.x (q i) = c * (Y.x i : K) := by
  classical
  have key : ∀ z ∈ X.local_deriv_bound 0, ∃ A : MvPolynomial (Fin (X.M + 1)) L, aeval X.x A = z := by
    intro z hz
    have hx : (fun i => X.x i / X.x 0) = X.x := funext fun i => by simp [X.x_zero]
    have hc : X.local_deriv_bound 0 = (aeval X.x).range := by
      simp only [auxiliary_polynomial_system_height_bound_transcendence.local_deriv_bound, hx]
      exact Algebra.adjoin_range_eq_range_aeval L X.x
    rw [hc] at hz
    exact (AlgHom.mem_range _).1 hz
  choose a s ha hs hs0 hxy using fun i => elements_are_fractions X 0 (Y.x i : K)
  have hc0 : ∏ i, s i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hs0 i
  have hmem : ∀ i, (∏ j, s j) * (Y.x i : K) ∈ X.local_deriv_bound 0 := by
    intro i
    have : (∏ j, s j) * (Y.x i : K) = a i * ∏ j ∈ Finset.univ.erase i, s j := by
      rw [hxy i, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i)]
      field_simp [hs0 i]
    rw [this]
    exact mul_mem (ha i) (prod_mem fun j _ => hs j)
  choose A hA using fun i => key _ (hmem i)
  refine ⟨Finset.univ.sup fun i => (A i).totalDegree, fun i => hom (A i) _, ∏ j, s j, hc0,
    fun i => ⟨dehomogenized_is_homogeneous _ _, ?_⟩⟩
  rw [hom_aeval_eq_aeval _ (Finset.le_sup (f := fun i => (A i).totalDegree) (Finset.mem_univ i)) _ X.x_zero,
    hA i]

theorem exists_generator_not_in_base (E : IntermediateField L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E) {p : ℕ} (hp : 0 < p)
    (ht : has_transcendence_basis L E p) : ∃ i, Y.x i ∉ Set.range (algebraMap L E) := by
  by_contra h
  push Not at h
  obtain ⟨s, hs⟩ := ht
  have hle : IntermediateField.adjoin L (Set.range Y.x) ≤ ⊥ :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.mem_bot.2 (h i))
  rw [Y.adjoin_eq_top_4] at hle
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (hle (IntermediateField.mem_top (x := s ⟨0, hp⟩)))
  exact hs.1.transcendental ⟨0, hp⟩ (ha ▸ isAlgebraic_algebraMap a)

end homogeneous_polynomial_extension

theorem homogeneous_polynomial_extension : no_principal_generator := by
  classical
  intro L K _ _ _ X E Y p g G F _ _ P hp ht hG scaled_denominator_result hfin h_second_component_17
  unfold finite_nonvanishing_specializations at hfin
  unfold IsDense at h_second_component_17
  obtain ⟨i₀, hi₀⟩ := homogeneous_polynomial_extension.exists_generator_not_in_base E Y hp ht
  obtain ⟨e, q, c, hc, hq⟩ := homogeneous_polynomial_extension.dual_basis_of_independent X E Y
  set T := hfin.toFinset.filter (fun Q => Q.rep 0 ≠ 0) with hT
  set H : MvPolynomial (Fin (X.M + 1)) L := q 0 * MvPolynomial.aeval q G *
    ∏ Q ∈ T, (MvPolynomial.C (Q.rep 0) * q i₀ - MvPolynomial.C (Q.rep i₀) * q 0) with hH
  have h_homogeneous_in_ideal_2 : H.IsHomogeneous (e + e * g + ∑ _Q ∈ T, e) :=
    ((hq 0).1.mul (hG.aeval q fun i => (hq i).1)).mul
      (MvPolynomial.IsHomogeneous.prod _ _ _ fun Q _ => ((hq i₀).1.C_mul _).sub ((hq 0).1.C_mul _))
  have hcomp : ∀ (A : Type) [CommRing A] [Algebra L A] (v : Fin (X.M + 1) → A),
      MvPolynomial.aeval v (MvPolynomial.aeval q G) =
        MvPolynomial.aeval (fun i => MvPolynomial.aeval v (q i)) G := by
    intro A _ _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have kernel_nonzero : MvPolynomial.aeval X.x H ≠ 0 := by
    intro h0
    have hx0 : ((Y.x 0 : E) : K) = 1 := by simp [Y.x_zero]
    have hGE : MvPolynomial.aeval (fun i => ((Y.x i : E) : K)) G =
        ((MvPolynomial.aeval Y.x G : E) : K) :=
      MvPolynomial.aeval_algebraMap_apply K Y.x G
    have aeval_ne_zero_4 : ((MvPolynomial.aeval Y.x G : E) : K) ≠ 0 := by exact_mod_cast scaled_denominator_result
    simp only [hH, map_mul, map_prod, map_sub, MvPolynomial.aeval_C, hcomp, (hq _).2, hx0,
      homogeneous_polynomial_extension.homogeneous_aeval_scaling_polynomial_evaluation_smoothness hG, hGE] at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact hc (by simpa using h2)
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · exact hc (pow_eq_zero_iff'.1 h3).1
        · exact aeval_ne_zero_4 h3
    · obtain ⟨Q, hQ, h_log_height_nonneg_2⟩ := Finset.prod_eq_zero_iff.1 h1
      have r_nonneg : Q.rep 0 ≠ 0 := (Finset.mem_filter.1 hQ).2
      apply hi₀
      refine ⟨Q.rep i₀ / Q.rep 0, Subtype.ext ?_⟩
      have h5 : algebraMap L K (Q.rep 0) * (Y.x i₀ : K) = algebraMap L K (Q.rep i₀) := by
        have : c * (algebraMap L K (Q.rep 0) * (Y.x i₀ : K) - algebraMap L K (Q.rep i₀)) = 0 := by
          rw [← h_log_height_nonneg_2]; ring
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc)
      have reduction_coordinate_height_dichotomy : algebraMap L K (Q.rep 0) ≠ 0 := (map_ne_zero _).2 r_nonneg
      change algebraMap L K (Q.rep i₀ / Q.rep 0) = (Y.x i₀ : K)
      rw [map_div₀, ← h5]
      field_simp
  refine kernel_nonzero (h_second_component_17 H _ h_homogeneous_in_ideal_2 fun y hy => ?_)
  set v := algebraMap F L ∘ y
  simp only [hH, map_mul, map_prod]
  by_cases h0 : MvPolynomial.aeval v (q 0) = 0
  · simp only [h0, zero_mul]
  by_cases h1 : MvPolynomial.aeval v (MvPolynomial.aeval q G) = 0
  · simp only [h1, mul_zero, zero_mul]
  set w : Fin (Y.M + 1) → L := fun i => MvPolynomial.aeval v (q i) with hw
  have hw0 : w ≠ 0 := fun h => h0 (congrFun h 0)
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep L w hw0
  set Q := Projectivization.mk L w hw0
  have hrep : ∀ i, Q.rep i = (a : L) * w i := fun i => by
    rw [← ha]; rfl
  have hQ : Q ∈ T := by
    rw [hT, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨⟨?_, y, hy, e, fun i => MvPolynomial.C (a : L) * q i, algebraMap L K a * c,
      fun i => ⟨(hq i).1.C_mul _, ?_, ?_⟩⟩, ?_⟩
    · have : Q.rep = fun i => (a : L) * w i := funext hrep
      rw [this, homogeneous_polynomial_extension.homogeneous_aeval_scaling_polynomial_evaluation_smoothness hG]
      rw [hcomp] at h1
      exact mul_ne_zero (pow_ne_zero _ a.ne_zero) h1
    · simp [(hq i).2, mul_assoc]
    · rw [map_mul, MvPolynomial.aeval_C, hrep]; rfl
    · rw [hrep]; exact mul_ne_zero a.ne_zero h0
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hQ ?_)
  simp only [map_sub, map_mul, MvPolynomial.aeval_C, hrep, Algebra.algebraMap_self,
    RingHom.id_apply]
  simp only [hw]
  ring

end bounded_height_framework.height_valuation_transfer
