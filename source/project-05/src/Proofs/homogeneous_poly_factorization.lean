module
public import Proofs.covering_data_structure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem finite_generation_of_mv_poly_family (ρ : ι → MvPolynomial (Fin (r + 1)) k) :
    ∃ (n₀ : ℕ) (eqn : Fin n₀ → ι), ∀ j, ρ j ∈ Ideal.span (Set.range fun i => ρ (eqn i)) := by
  classical
  have hfg : (Submodule.span (MvPolynomial (Fin (r + 1)) k) (Set.range ρ)).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  have hpre : ∀ q : s, ∃ j, ρ j = q := fun q => hs q.2
  choose f hf using hpre
  refine ⟨s.card, fun i => f (s.equivFin.symm i), fun j => ?_⟩
  have hle : (s : Set (MvPolynomial (Fin (r + 1)) k)) ⊆ Set.range fun i => ρ (f (s.equivFin.symm i)) :=
    fun q hq => ⟨s.equivFin ⟨q, hq⟩, by simp [hf]⟩
  have hj : ρ j ∈ Ideal.span (s : Set (MvPolynomial (Fin (r + 1)) k)) := by
    rw [Ideal.span, ← heq]
    exact Submodule.subset_span ⟨j, rfl⟩
  exact Ideal.span_mono hle hj

private theorem homogeneous_correction_modulo_ideal (hρ : aeval_scaling_coefficients ρ) (b : Fin (r + 1)) {n : ℕ}
    (g a H : Fin n → MvPolynomial (Fin (r + 1)) k)
    (hga : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
      ∑ i, aeval x (a i) * aeval x (g i) = 1)
    {N : ℕ} (hH : ∀ i, (H i).IsHomogeneous N)
    (h_prod_nonneg : ∀ i (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 →
      aeval x (H i) = aeval x (g i)) :
    ∃ M, N ≤ M ∧ ∃ B : Fin n → MvPolynomial (Fin (r + 1)) k, (∀ i, (B i).IsHomogeneous (M - N)) ∧
      X b ^ M - ∑ i, B i * H i ∈ Ideal.span (Set.range ρ) := by
  classical
  set J := Ideal.span (Set.range ρ)
  set K := ∑ i, (a i).totalDegree
  have hA : ∀ i, ∃ A : MvPolynomial (Fin (r + 1)) k, A.IsHomogeneous K ∧ ∀ (R : Type) [CommRing R] [Algebra k R]
      (x : Fin (r + 1) → R), x b = 1 → aeval x A = aeval x (a i) := fun i =>
    exists_homogeneous_component_matching_at_coordinate (a i) b K
      (Finset.single_le_sum (f := fun i => (a i).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  choose A h_remaining_6 hAa using hA
  let s : MvPolynomial (Fin (r + 1)) k ⧸ J := Ideal.Quotient.mk J (X b)
  let φ : MvPolynomial (Fin (r + 1)) k →ₐ[k] Localization.Away s :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) (Localization.Away s)).comp (Ideal.Quotient.mkₐ k J)
  let u : Localization.Away s := IsLocalization.Away.invSelf s
  let x : Fin (r + 1) → Localization.Away s := u • fun l => φ (X l)
  have hφ : ∀ p, aeval (fun l => φ (X l)) p = φ p := fun p => by
    conv_rhs => rw [aeval_unique φ]
    rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ}, p.IsHomogeneous e → aeval x p = u ^ e * φ p :=
    fun hp => by rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hp, hφ]
  have hu : φ (X b) * u = 1 := IsLocalization.Away.mul_invSelf s
  have hxb : x b = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact hu
  have h_delta_bound_4 : ∀ j, aeval x (ρ j) = 0 := fun j => by
    obtain ⟨e, he⟩ := hρ j
    have h0 : φ (ρ j) = 0 := by
      change algebraMap _ (Localization.Away s) (Ideal.Quotient.mk J (ρ j)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self j)), map_zero]
    rw [homogeneous_form_eval_diophantine_approximation_main_2 he, h0, mul_zero]
  have h1 := hga _ x hxb h_delta_bound_4
  have hsum : ∑ i, aeval x (a i) * aeval x (g i) = u ^ (K + N) * φ (∑ i, A i * H i) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hAa i _ x hxb, ← h_prod_nonneg i _ x hxb, homogeneous_form_eval_diophantine_approximation_main_2 (h_remaining_6 i), homogeneous_form_eval_diophantine_approximation_main_2 (hH i), map_mul]
    ring
  rw [hsum] at h1
  have hz : φ (X b ^ (K + N) - ∑ i, A i * H i) = 0 := by
    rw [map_sub, map_pow]
    calc φ (X b) ^ (K + N) - φ (∑ i, A i * H i)
        = φ (X b) ^ (K + N) * (u ^ (K + N) * φ (∑ i, A i * H i)) - φ (∑ i, A i * H i) := by rw [h1, mul_one]
      _ = (φ (X b) * u) ^ (K + N) * φ (∑ i, A i * H i) - φ (∑ i, A i * H i) := by ring
      _ = 0 := by rw [hu, one_pow, one_mul, sub_self]
  obtain ⟨⟨_, n', rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) (Localization.Away s)
    (Ideal.Quotient.mk J (X b ^ (K + N) - ∑ i, A i * H i))).1 hz
  have hmem : X b ^ n' * (X b ^ (K + N) - ∑ i, A i * H i) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact hn
  refine ⟨n' + (K + N), by omega, fun i => X b ^ n' * A i, fun i => ?_, ?_⟩
  · have := ((isHomogeneous_X k b).pow n').mul (h_remaining_6 i)
    convert this using 1
    omega
  · convert hmem using 1
    rw [pow_add, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem existence_of_factorization_via_choice (hρ : aeval_scaling_coefficients ρ) {m : Fin (r + 1) → ℕ}
    (g a : ∀ b, Fin (m b) → MvPolynomial (Fin (r + 1)) k)
    (hga : ∀ b (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
      ∑ i, aeval x (a b i) * aeval x (g b i) = 1)
    (kernel_nonzero : Nonempty (Σ b, Fin (m b))) :
    ∃ F : covering_data_structure_derivation_height_main ρ, ∀ d, ∃ i : Fin (m (F.base_change_index d)), ∀ (R : Type) [CommRing R] [Algebra k R]
      (x : Fin (r + 1) → R), x (F.base_change_index d) = 1 → ∃ h, aeval x (F.Φ d) = aeval x (g (F.base_change_index d) i) * h := by
  classical
  obtain ⟨n₀, eqn, h_separation_5⟩ := finite_generation_of_mv_poly_family ρ
  set N := (∑ b, ∑ i, (g b i).totalDegree) + 1 with hN
  have hG : ∀ b i, ∃ G : MvPolynomial (Fin (r + 1)) k, G.IsHomogeneous (N - 1) ∧ ∀ (R : Type) [CommRing R]
      [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → aeval x G = aeval x (g b i) := fun b i =>
    exists_homogeneous_component_matching_at_coordinate (g b i) b (N - 1) (by
      rw [hN, Nat.add_sub_cancel]
      exact (Finset.single_le_sum (f := fun i => (g b i).totalDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun b => ∑ i, (g b i).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)))
  choose G h_extra_prop_2 h_thousand_le using hG
  have hrel : ∀ b, ∃ M, N ≤ M ∧ ∃ B : Fin (m b) → MvPolynomial (Fin (r + 1)) k,
      (∀ i, (B i).IsHomogeneous (M - N)) ∧ X b ^ M - ∑ i, B i * (X b * G b i) ∈ Ideal.span (Set.range ρ) :=
    fun b => homogeneous_correction_modulo_ideal hρ b (g b) (a b) (fun i => X b * G b i) (hga b)
      (fun i => by
        have := (isHomogeneous_X k b).mul (h_extra_prop_2 b i)
        rwa [show 1 + (N - 1) = N by omega] at this)
      (fun i R _ _ x hx => by rw [map_mul, aeval_X, hx, one_mul, h_thousand_le b i R x hx])
  choose M hNM B h_m_bound h_loc_result using hrel
  set N' := (∑ b, M b) + 1 with hN'
  let T := Σ b : Fin (r + 1), Fin (m b) × (Finset.finsuppAntidiag (Finset.univ : Finset (Fin (r + 1))) N')
  have sieve_exists : ∀ b, Finsupp.single b N' ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin (r + 1))) N' :=
    fun b => by
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by simp [Finsupp.single_apply], Finset.subset_univ _⟩
  have hT : 0 < Fintype.card T := by
    obtain ⟨b, i⟩ := kernel_nonzero
    exact Fintype.card_pos_iff.2 ⟨⟨b, i, ⟨_, sieve_exists b⟩⟩⟩
  let e : T ≃ Fin (Fintype.card T - 1 + 1) := (Fintype.equivFin T).trans (finCongr (by omega))
  let cof : T → MvPolynomial (Fin (r + 1)) k := fun t => G t.1 t.2.1 * monomial (t.2.2 : Fin (r + 1) →₀ ℕ) 1
  have total_coeff_degree : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin (r + 1))) N', μ.degree = N' :=
    fun μ hμ => by
      rw [Finset.mem_finsuppAntidiag] at hμ
      rw [Finsupp.degree_eq_sum]
      exact hμ.1
  have h_product_bound : ∀ t : T, (cof t).IsHomogeneous (N + N' - 1) := fun t => by
    have := (h_extra_prop_2 t.1 t.2.1).mul (isHomogeneous_monomial (1 : k) (total_coeff_degree _ t.2.2.2))
    convert this using 1
    omega
  have exp_nilpotent_intertiner : ∀ q : MvPolynomial (Fin (r + 1)) k, q.IsHomogeneous N' →
      q = ∑ μ : Finset.finsuppAntidiag (Finset.univ : Finset (Fin (r + 1))) N',
        C (q.coeff (μ : Fin (r + 1) →₀ ℕ)) * monomial (μ : Fin (r + 1) →₀ ℕ) 1 := fun q hq => by
    simp only [C_mul_monomial, mul_one]
    rw [Finset.sum_coe_sort (Finset.finsuppAntidiag _ _) (fun μ => monomial μ (q.coeff μ))]
    conv_lhs => rw [q.as_sum]
    refine Finset.sum_subset (fun μ hμ => ?_) (fun μ _ hμ => ?_)
    · rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hq (mem_support_iff.mp hμ)
    · rw [notMem_support_iff.mp hμ, monomial_zero]
  refine ⟨
    { r₁ := Fintype.card T - 1, D := N + N', Φ := fun d => X (e.symm d).1 * cof (e.symm d)
      base_change_index := fun d => (e.symm d).1, quotient_by_class := fun d => cof (e.symm d), n₀ := n₀, eqn := eqn
      pos := by omega
      homogeneous_degree := fun d => h_product_bound _
      eq_mul := fun d => rfl
      y_bound_implies_integral := ?_
      mem_span := h_separation_5
      cover := ?_ }, ?_⟩
  · intro ν hν
    obtain ⟨b, hb⟩ : ∃ b, M b ≤ ν b := by
      by_contra! h
      have : ν.degree < ∑ b, M b := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => h b
      omega
    obtain ⟨nu_prime, rfl⟩ : ∃ nu_prime, ν = Finsupp.single b (M b) + nu_prime := by
      refine ⟨ν - Finsupp.single b (M b), ?_⟩
      ext l
      by_cases h : b = l
      · subst h
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_apply, h]
    have h_degree_eq_3 : nu_prime.degree = N + N' - M b := by
      rw [map_add, Finsupp.degree_single] at hν
      omega
    have hQ : ∀ i, (B b i * monomial nu_prime 1).IsHomogeneous N' := fun i => by
      have := (h_m_bound b i).mul (isHomogeneous_monomial (1 : k) h_degree_eq_3)
      convert this using 1
      have := hNM b
      have : M b ≤ ∑ b, M b := Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      omega
    refine ⟨∑ i, ∑ μ : Finset.finsuppAntidiag (Finset.univ : Finset (Fin (r + 1))) N',
      C ((B b i * monomial nu_prime 1).coeff (μ : Fin (r + 1) →₀ ℕ)) * X (e ⟨b, i, μ⟩), ?_, ?_⟩
    · exact IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun μ _ => isHomogeneous_C_mul_X _ _
    · have hΦ : aeval (fun d => X (e.symm d).1 * cof (e.symm d)) (∑ i, ∑ μ : Finset.finsuppAntidiag
          (Finset.univ : Finset (Fin (r + 1))) N', C ((B b i * monomial nu_prime 1).coeff (μ : Fin (r + 1) →₀ ℕ)) *
            X (e ⟨b, i, μ⟩)) = ∑ i, X b * G b i * (B b i * monomial nu_prime 1) := by
        simp only [map_sum, map_mul, aeval_C, aeval_X, Equiv.symm_apply_apply, cof, algebraMap_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [exp_nilpotent_intertiner _ (hQ i)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [e.symm_apply_apply]
        ring
      have key : ∑ i, X b * G b i * (B b i * monomial nu_prime 1) =
          (∑ i, B b i * (X b * G b i)) * monomial nu_prime 1 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hΦ, monomial_single_add, key, ← neg_sub, ← sub_mul]
      exact neg_mem (Ideal.mul_mem_right _ _ (h_loc_result b))
  · intro L _ _ b x hxb hx
    have h1 := hga b L x hxb hx
    obtain ⟨i, hi⟩ : ∃ i, aeval x (g b i) ≠ 0 := by
      by_contra! h
      simp [h] at h1
    refine ⟨e ⟨b, i, ⟨_, sieve_exists b⟩⟩, by simp, ?_⟩
    simp only [Equiv.symm_apply_apply, cof, map_mul, aeval_X, hxb, one_mul, aeval_monomial, h_thousand_le b i L x hxb]
    simpa [Finsupp.prod_single_index, hxb] using hi
  · intro d
    refine ⟨(e.symm d).2.1, ?_⟩
    intro R _ _ x hx
    refine ⟨aeval x (monomial ((e.symm d).2.2 : Fin (r + 1) →₀ ℕ) (1 : k)), ?_⟩
    change x (e.symm d).1 = 1 at hx
    change aeval x (X (e.symm d).1 * (G (e.symm d).1 (e.symm d).2.1 *
      monomial ((e.symm d).2.2 : Fin (r + 1) →₀ ℕ) 1)) = _
    rw [map_mul, map_mul, aeval_X, hx, one_mul]
    exact congrArg (· * aeval x (monomial ((e.symm d).2.2 : Fin (r + 1) →₀ ℕ) (1 : k))) (h_thousand_le _ (e.symm d).2.1 R x hx)

end valuation_height_bounds_4.derivation_height_main
