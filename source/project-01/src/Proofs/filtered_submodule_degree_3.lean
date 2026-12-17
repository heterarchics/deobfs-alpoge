module
public import Proofs.graded_component_bounds
public import Proofs.positive_m_gaussian_property
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private def filtered_submodule_span (g M N : ℕ) : Submodule ℂ (localized_ring_gaussian_theta_transformations g) :=
  Submodule.span ℂ {F | F ∈ generated_subalgebra_closure g M ∧ ∃ e < N, is_polynomial_of_degree e F}

private theorem submodule_monotone_in_index {M A B : ℕ} (h : A ≤ B) : filtered_submodule_span g M A ≤ filtered_submodule_span g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem generator_in_submodule {M N e : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ generated_subalgebra_closure g M)
    (hd : is_polynomial_of_degree e F) (he : e < N) : F ∈ filtered_submodule_span g M N :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem zero_index_submodule_trivial (g M : ℕ) : filtered_submodule_span g M 0 = ⊥ := by
  rw [filtered_submodule_span, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem successor_submodule_decomposition (g M N : ℕ) : filtered_submodule_span g M (N + 1) = filtered_submodule_span g M N ⊔ span_of_bounded_degree_elements g M N := by
  rw [filtered_submodule_span, filtered_submodule_span, span_of_bounded_degree_elements, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one N), hd⟩
    · exact ⟨hF, N, Nat.lt_add_one N, hd⟩

private theorem submodule_dimension_bound_gaussian_theta_transformations {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (span_of_bounded_degree_elements g M d) ∧
      Module.finrank ℂ (span_of_bounded_degree_elements g M d) ≤ C * (d + 1) ^ n) (N : ℕ) :
    FiniteDimensional ℂ (filtered_submodule_span g M N) ∧ Module.finrank ℂ (filtered_submodule_span g M N) ≤ N * (C * N ^ n) := by
  induction N with
  | zero =>
    rw [zero_index_submodule_trivial]
    exact ⟨inferInstance, by simp⟩
  | succ N ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨h_frobenius_2, hle'⟩ := hC N
    rw [successor_submodule_decomposition]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : N ^ n ≤ (N + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ N) n
    calc Module.finrank ℂ (filtered_submodule_span g M N) + Module.finrank ℂ (span_of_bounded_degree_elements g M N)
        ≤ N * (C * N ^ n) + C * (N + 1) ^ n := add_le_add hle hle'
      _ ≤ N * (C * (N + 1) ^ n) + C * (N + 1) ^ n := by gcongr
      _ = (N + 1) * (C * (N + 1) ^ n) := by ring

private theorem mul_in_degree_set {M A B : ℕ} {F G : localized_ring_gaussian_theta_transformations g} (hF : F ∈ filtered_submodule_span g M A)
    (hG : G ∈ filtered_submodule_span g M B) : F * G ∈ filtered_submodule_span g M (A + B) := by
  have h : filtered_submodule_span g M A * filtered_submodule_span g M B ≤ filtered_submodule_span g M (A + B) := by
    rw [filtered_submodule_span, filtered_submodule_span, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', coroot_commutes_with_other_e, hd'⟩, rfl⟩
    exact generator_in_submodule (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem one_in_degree_set (g M : ℕ) : (1 : localized_ring_gaussian_theta_transformations g) ∈ filtered_submodule_span g M 1 :=
  generator_in_submodule (one_mem _) (by simpa using degree_algebraMap_eq_zero (g := g) 1) Nat.zero_lt_one

private theorem finprod_in_degree_set {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → localized_ring_gaussian_theta_transformations g) (A : ι → ℕ)
    (h : ∀ i ∈ s, F i ∈ filtered_submodule_span g M (A i)) : ∏ i ∈ s, F i ∈ filtered_submodule_span g M (∑ i ∈ s, A i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_degree_set g M
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_assoc]
    exact mul_in_degree_set (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem pow_in_degree_set {M D : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ filtered_submodule_span g M D) (a : ℕ) :
    F ^ a ∈ filtered_submodule_span g M (D * a + 1) := by
  induction a with
  | zero => simpa using one_in_degree_set g M
  | succ a ih =>
    rw [pow_succ]
    have h := mul_in_degree_set ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem mem_implies_mem_degree_set_gaussian_theta_transformations_2 {M : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ generated_subalgebra_closure g M) :
    ∃ D, F ∈ filtered_submodule_span g M D := by
  obtain ⟨D, G, hG, rfl⟩ := existence_of_degree_bound_gaussian_theta_transformations g M F hF
  exact ⟨D, Submodule.sum_mem _ fun d hd => generator_in_submodule (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩

private theorem adjoin_is_finite_dimensional {M : ℕ} (hM : 0 < M) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ {root_of_unity_exponential M}) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ : IsPrimitiveRoot (root_of_unity_exponential M) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
    rw [root_of_unity_exponential]
    convert h using 3
    push_cast
    ring
  exact IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral (by positivity)).tower_top)

private theorem algebraic_independent_implies_linear_independent_monomials {M : ℕ} (hM : 0 < M) {m : ℕ} (k : ℕ) {x : Fin m → localized_ring_gaussian_theta_transformations g}
    (hx : AlgebraicIndependent ℚ x) :
    LinearIndependent (IntermediateField.adjoin ℚ {root_of_unity_exponential M})
      (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  set K := IntermediateField.adjoin ℚ {root_of_unity_exponential M}
  have := adjoin_is_finite_dimensional hM
  let φ : K →+* localized_ring_gaussian_theta_transformations g := (algebraMap ℂ (localized_ring_gaussian_theta_transformations g)).comp K.val.toRingHom
  let ψ : MvPolynomial (Fin m) K →+* localized_ring_gaussian_theta_transformations g := MvPolynomial.eval₂Hom φ x
  have hψ : Function.Injective ψ := by
    let _ := MvPolynomial.algebraMvPolynomial (σ := Fin m) (R := ℚ) (S := K)
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin m) ℚ) (MvPolynomial (Fin m) K)) =
        (MvPolynomial.aeval x : MvPolynomial (Fin m) ℚ →ₐ[ℚ] localized_ring_gaussian_theta_transformations g).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
      · simp [ψ, φ, IsScalarTower.algebraMap_apply ℚ ℂ (localized_ring_gaussian_theta_transformations g)]
      · simp [ψ]
    have hint : ∀ p : MvPolynomial (Fin m) K, IsIntegral (MvPolynomial (Fin m) ℚ) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have h := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map
          (IsScalarTower.toAlgHom ℚ K (MvPolynomial (Fin m) K))
        exact h.tower_top
      | add p q hp hq => exact hp.add hq
      | mul_X p i hp =>
        have hX : IsIntegral (MvPolynomial (Fin m) ℚ) (MvPolynomial.X i : MvPolynomial (Fin m) K) := by
          simpa using isIntegral_algebraMap (R := MvPolynomial (Fin m) ℚ)
            (A := MvPolynomial (Fin m) K) (x := MvPolynomial.X i)
        exact hp.mul hX
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply Ideal.under_ne_bot_of_integral_mem (I := RingHom.ker ψ) hp0 (RingHom.mem_ker.2 hp) (hint p)
    rw [Ideal.under, RingHom.comap_ker, hcomp]
    exact algebraicIndependent_iff_ker_eq_bot.1 hx
  rw [linearIndependent_iff']
  intro s c hc f hf
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  let p : MvPolynomial (Fin m) K := ∑ f ∈ s, MvPolynomial.monomial (e f) (c f)
  have hp : ψ p = 0 := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    change _ = (c f : ℂ) • ∏ i, x i ^ (f i : ℕ)
    rw [Algebra.smul_def]
    simp [e, φ]
  have hp0 : p = 0 := hψ (hp.trans ψ.map_zero.symm)
  have h := congrArg (fun q : MvPolynomial (Fin m) K => q.coeff (e f)) hp0
  simpa [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff, hf] using h

private theorem not_algebraically_independent_dim_bound {M C n : ℕ} (hM : 0 < M)
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (span_of_bounded_degree_elements g M d) ∧
      Module.finrank ℂ (span_of_bounded_degree_elements g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → localized_ring_gaussian_theta_transformations g) (hxR : ∀ i, x i ∈ generated_subalgebra_closure g M) :
    ¬ AlgebraicIndependent ℚ x := by
  intro hx
  choose D hD using fun i => mem_implies_mem_degree_set_gaussian_theta_transformations_2 (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → localized_ring_gaussian_theta_transformations g := fun f => ∏ i, x i ^ (f i : ℕ)
  have eval_eq_value : ∀ f, v f ∈ generated_subalgebra_closure g M := fun f => prod_mem fun i _ => pow_mem (hxR i) _
  have h_weight_cond_3 : ∀ f, v f ∈ filtered_submodule_span g M N := by
    intro f
    have d_is_integral : ∀ i, x i ∈ filtered_submodule_span g M D' := fun i =>
      submodule_monotone_in_index (hD'.symm ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)) (hD i)
    have h1 := finprod_in_degree_set Finset.univ (fun i => x i ^ (f i : ℕ)) (fun i => D' * (f i : ℕ) + 1)
      (fun i _ => pow_in_degree_set (d_is_integral i) _)
    refine submodule_monotone_in_index ?_ h1
    have hf : ∀ i, D' * (f i : ℕ) + 1 ≤ D' * k + 1 := fun i => by
      have := (f i).is_lt
      gcongr
      omega
    calc ∑ i, (D' * (f i : ℕ) + 1) + 1 ≤ ∑ _i : Fin (n + 2), (D' * k + 1) + 1 := 
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hf i) 1
      _ = N := by simp [hN]
  have hK := algebraic_independent_implies_linear_independent_monomials hM k hx
  have hc_quotient := positive_M_implies_property (g := g) hM _ v eval_eq_value hK
  obtain ⟨hfin, hle⟩ := submodule_dimension_bound_gaussian_theta_transformations hC N
  have hw : LinearIndependent ℂ (fun f => (⟨v f, h_weight_cond_3 f⟩ : filtered_submodule_span g M N)) :=
    LinearIndependent.of_comp (filtered_submodule_span g M N).subtype hc_quotient
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have h_norm_convergence : N ≤ A * (k + 1) := by
    rw [hN, hA]
    have : D' * k + 1 ≤ (D' + 1) * (k + 1) := by nlinarith
    nlinarith
  have h2 : N * (C * N ^ n) ≤ A * (k + 1) * (C * (A * (k + 1)) ^ n) := by gcongr
  have h3 : A * (k + 1) * (C * (A * (k + 1)) ^ n) = k * (k + 1) ^ (n + 1) := by
    calc A * (k + 1) * (C * (A * (k + 1)) ^ n) = C * A ^ (n + 1) * (k + 1) ^ (n + 1) := by
          rw [mul_pow]
          ring
      _ = k * (k + 1) ^ (n + 1) := by rw [← hk]
  have hP : 0 < (k + 1) ^ (n + 1) := by positivity
  have h4 : k * (k + 1) ^ (n + 1) < (k + 1) ^ (n + 2) := by
    rw [pow_succ (k + 1) (n + 1)]
    nlinarith
  omega

theorem transcendence_result {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    transcendence_degree_bound_gaussian_theta_transformations_4 g M := by
  obtain ⟨C, hC⟩ := graded_dimension_polynomial_bound hL
  unfold transcendence_degree_bound_gaussian_theta_transformations_4 Algebra.trdeg
  rw [Fintype.card_option]
  refine ciSup_le' fun s => ?_
  by_contra hs
  push Not at hs
  have hle : ((Fintype.card (upper_triangle_indices g) + 2 : ℕ) : Cardinal) ≤ Cardinal.mk s.1 := by
    have := Order.succ_le_of_lt hs
    rw [Cardinal.succ_natCast] at this
    exact_mod_cast this
  rw [← Cardinal.mk_fin, Cardinal.le_def] at hle
  obtain ⟨e⟩ := hle
  have hx : AlgebraicIndependent ℚ (fun i => ((e i : generated_subalgebra_closure g M) : localized_ring_gaussian_theta_transformations g)) :=
    (s.2.comp e e.injective).map' (f := (generated_subalgebra_closure g M).val) Subtype.val_injective
  exact not_algebraically_independent_dim_bound hL.to_nat_primrec hC _ (fun i => (e i : generated_subalgebra_closure g M).2) hx

theorem eventual_transcendence (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    transcendence_degree_bound_gaussian_theta_transformations_4 g M := by
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM omega1_relation h4 => transcendence_result (h_continuous_bound M hM omega1_relation h4)⟩

end bounded_height_framework_2.gaussian_theta_transformations
