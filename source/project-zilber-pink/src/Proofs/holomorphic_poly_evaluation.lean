import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section

namespace matrix_quadratic_form_bounds.group_action_height_bounds

open MvPolynomial

private theorem mv_poly_eval_differentiable_on_ball {ι : Type} (G : ℂ → ι → ℂ)
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) (p : MvPolynomial ι ℂ) :
    DifferentiableOn ℂ (fun t => MvPolynomial.eval (G t) p) (Metric.ball 0 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hG i)

private theorem holomorphic_zero_product_on_ball {h₁ h₂ : ℂ → ℂ}
    (d₁ : DifferentiableOn ℂ h₁ (Metric.ball 0 1)) (d₂ : DifferentiableOn ℂ h₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, h₁ t * h₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, h₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, h₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₀, ht₀, h_t0_bound⟩, ⟨t₁, ht₁, h_left_ne_zero⟩⟩ := hc
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have homogeneous_form_eval_diophantine_approximation_main_2 : h₂ =ᶠ[nhds t₀] 0 := by
    have hcont : ContinuousAt h₁ t₀ := (d₁.differentiableAt (hopen.mem_nhds ht₀)).continuousAt
    filter_upwards [hcont.eventually_ne h_t0_bound, hopen.mem_nhds ht₀] with t ht hb
    exact (mul_eq_zero.1 (h t hb)).resolve_left ht
  exact h_left_ne_zero ((d₂.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected ht₀ homogeneous_form_eval_diophantine_approximation_main_2 ht₁)

private theorem rank_preserved_under_sum_elim {κ κ' : Type} (r n : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ)
    (e : κ' ≃ Fin n) (hr : is_algebraically_dependent r s) : is_algebraically_dependent (r + n) fun t => Sum.elim (s t) (f t) := by
  classical
  intro j
  by_cases hj : Function.Injective j
  · have : Fintype κ' := Fintype.ofEquiv _ e.symm
    let S := Finset.univ.filter fun i => ∃ k, j i = Sum.inl k
    let T := Finset.univ.filter fun i => ¬ ∃ k, j i = Sum.inl k
    have hT : T.card ≤ n := by
      have hsub : T.image j ⊆ Finset.univ.map Function.Embedding.inr := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        have hi' := (Finset.mem_filter.1 hi).2
        rcases hji : j i with k | k
        · exact absurd ⟨k, hji⟩ hi'
        · simp
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hj, Finset.card_map, Finset.card_univ,
        Fintype.card_congr e, Fintype.card_fin] at this
    have hS : r + 1 ≤ S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin (r + n + 1) => ∃ k, j i = Sum.inl k)
      rw [Finset.card_univ, Fintype.card_fin] at h
      have hST : S.card + T.card = r + n + 1 := h
      omega
    obtain ⟨emb⟩ : Nonempty (Fin (r + 1) ↪ S) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hS)
    have hk : ∀ i, ∃ k, j (emb i) = Sum.inl k := fun i => (Finset.mem_filter.1 (emb i).2).2
    choose k hk using hk
    obtain ⟨P, hP0, hP⟩ := hr k
    have hinj : Function.Injective fun i => ((emb i : S) : Fin (r + n + 1)) :=
      Subtype.val_injective.comp emb.injective
    refine ⟨rename (fun i => ((emb i : S) : Fin (r + n + 1))) P,
      fun h => hP0 (rename_injective _ hinj (by rw [h, map_zero])), fun t ht => ?_⟩
    rw [eval_rename]
    convert hP t ht using 2
    congr 1
    funext i
    simp [hk]
  · simp only [Function.Injective, not_forall] at hj
    obtain ⟨a, b, hab, kernel_nonzero⟩ := hj
    refine ⟨X a - X b, ?_, fun t _ => by simp [hab]⟩
    rw [sub_ne_zero]
    exact fun h => kernel_nonzero (X_injective h)


section section_ctx_12

variable {ι : Type} (G : ℂ → ι → ℂ)

private def component_function (i : ι) : Metric.ball (0 : ℂ) 1 → ℂ := fun x => G x i

private abbrev generated_subalgebra_group_action_height_bounds : Subalgebra ℂ (Metric.ball (0 : ℂ) 1 → ℂ) :=
  (aeval (component_function G)).range

private def generator_in_subalgebra_group_action_height_bounds (i : ι) : generated_subalgebra_group_action_height_bounds G := (aeval (component_function G)).rangeRestrict (X i)

private def poly_eval_gaussian_theta_transformations (y : Metric.ball (0 : ℂ) 1) : generated_subalgebra_group_action_height_bounds G →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (generated_subalgebra_group_action_height_bounds G).val

private theorem eval_hom_matches_mv_eval (y : Metric.ball (0 : ℂ) 1) (p : MvPolynomial ι ℂ) :
    poly_eval_gaussian_theta_transformations G y ((aeval (component_function G)).rangeRestrict p) = MvPolynomial.eval (G y) p := by
  show (Pi.evalAlgHom ℂ (fun _ => ℂ) y) (aeval (component_function G) p) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem eval_hom_of_generator (y : Metric.ball (0 : ℂ) 1) (i : ι) :
    poly_eval_gaussian_theta_transformations G y (generator_in_subalgebra_group_action_height_bounds G i) = G y i := by
  simp [generator_in_subalgebra_group_action_height_bounds, eval_hom_matches_mv_eval]

private theorem eval_hom_respects_algebra_map {σ : Type} (y : Metric.ball (0 : ℂ) 1) (e : σ → generated_subalgebra_group_action_height_bounds G)
    (P : MvPolynomial σ ℂ) :
    poly_eval_gaussian_theta_transformations G y (aeval e P) = MvPolynomial.eval (fun i => poly_eval_gaussian_theta_transformations G y (e i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem subalgebra_element_zero_iff_vanishes (a : generated_subalgebra_group_action_height_bounds G) : a = 0 ↔ ∀ y, poly_eval_gaussian_theta_transformations G y a = 0 := by
  constructor
  · rintro rfl y
    exact map_zero _
  · intro h
    apply Subtype.ext
    funext y
    exact h y

private theorem generated_subalgebra_no_zero_divisors
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) :
    NoZeroDivisors (generated_subalgebra_group_action_height_bounds G) := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨p, rfl⟩ := (aeval (component_function G)).rangeRestrict_surjective a
  obtain ⟨q, rfl⟩ := (aeval (component_function G)).rangeRestrict_surjective b
  have hmul : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      MvPolynomial.eval (G t) p * MvPolynomial.eval (G t) q = 0 := by
    intro t ht
    have := congrArg (poly_eval_gaussian_theta_transformations G ⟨t, ht⟩) hab
    rwa [map_mul, map_zero, eval_hom_matches_mv_eval, eval_hom_matches_mv_eval] at this
  rcases holomorphic_zero_product_on_ball (mv_poly_eval_differentiable_on_ball G hG p)
    (mv_poly_eval_differentiable_on_ball G hG q) hmul with h | h
  · left
    rw [subalgebra_element_zero_iff_vanishes]
    intro y
    rw [eval_hom_matches_mv_eval]
    exact h y y.2
  · right
    rw [subalgebra_element_zero_iff_vanishes]
    intro y
    rw [eval_hom_matches_mv_eval]
    exact h y y.2

private theorem generated_subalgebra_nontrivial : Nontrivial (generated_subalgebra_group_action_height_bounds G) :=
  nontrivial_of_ne 1 0 fun h => by
    have := congrArg (poly_eval_gaussian_theta_transformations G ⟨0, Metric.mem_ball_self one_pos⟩) h
    simp at this

private theorem alg_indep_iff_vanishes_on_ball {σ : Type} (m : σ → ι) :
    AlgebraicIndependent ℂ (fun i => generator_in_subalgebra_group_action_height_bounds G (m i)) ↔
      ∀ P : MvPolynomial σ ℂ, (∀ t ∈ Metric.ball (0 : ℂ) 1,
        MvPolynomial.eval (fun i => G t (m i)) P = 0) → P = 0 := by
  rw [algebraicIndependent_iff]
  refine forall_congr' fun P => imp_congr_left ?_
  rw [subalgebra_element_zero_iff_vanishes]
  simp only [eval_hom_respects_algebra_map, eval_hom_of_generator]
  exact ⟨fun h t ht => h ⟨t, ht⟩, fun h y => h y y.2⟩

end section_ctx_12

private theorem transfers_algebraic_dependence_bound {κ κ' : Type} [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ)
    (f : ℂ → κ' → ℂ) (hs : smooth_decay_condition s) (hf : smooth_decay_condition f) (hr : is_algebraically_dependent r s)
    (halg : ∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (MvPolynomial.eval (s t)) ≠ 0) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (MvPolynomial.eval (s t))).eval (f t j) = 0) :
    is_algebraically_dependent r f := by
  classical
  set G : ℂ → κ ⊕ κ' → ℂ := fun t => Sum.elim (s t) (f t)
  have hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1) := by
    rintro (k | k)
    · exact hs k
    · exact hf k
  have := generated_subalgebra_no_zero_divisors G hG
  have := generated_subalgebra_nontrivial G
  have : FaithfulSMul ℂ (generated_subalgebra_group_action_height_bounds G) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr (algebraMap ℂ _).injective
  let T : Set (generated_subalgebra_group_action_height_bounds G) := Set.range fun k => generator_in_subalgebra_group_action_height_bounds G (Sum.inl k)
  let B := Algebra.adjoin ℂ T
  have hleft : ∀ k, IsAlgebraic B (generator_in_subalgebra_group_action_height_bounds G (Sum.inl k)) := fun k =>
    isAlgebraic_algebraMap (⟨generator_in_subalgebra_group_action_height_bounds G (Sum.inl k), Algebra.subset_adjoin ⟨k, rfl⟩⟩ : B)
  have hright : ∀ j, IsAlgebraic B (generator_in_subalgebra_group_action_height_bounds G (Sum.inr j)) := by
    intro j
    obtain ⟨P, ⟨t₀, ht₀, kernel_nonzero⟩, hP⟩ := halg j
    let θ : MvPolynomial κ ℂ →ₐ[ℂ] B :=
      aeval fun k => ⟨generator_in_subalgebra_group_action_height_bounds G (Sum.inl k), Algebra.subset_adjoin ⟨k, rfl⟩⟩
    have hθ : ∀ y c, poly_eval_gaussian_theta_transformations G y (θ c : generated_subalgebra_group_action_height_bounds G) = MvPolynomial.eval (s y) c := by
      intro y c
      have : (θ c : generated_subalgebra_group_action_height_bounds G) = aeval (fun k => generator_in_subalgebra_group_action_height_bounds G (Sum.inl k)) c := by
        show B.val (θ c) = _
        rw [← AlgHom.comp_apply, comp_aeval]
        rfl
      rw [this, eval_hom_respects_algebra_map]
      simp only [eval_hom_of_generator]
      rfl
    refine ⟨P.map (θ : MvPolynomial κ ℂ →+* B), fun h0 => kernel_nonzero ?_, ?_⟩
    · ext n : 1
      have := congrArg (fun Q => poly_eval_gaussian_theta_transformations G ⟨t₀, ht₀⟩ ((Q.coeff n : B) : generated_subalgebra_group_action_height_bounds G)) h0
      simpa [Polynomial.coeff_map, hθ] using this
    · rw [subalgebra_element_zero_iff_vanishes]
      intro y
      rw [Polynomial.aeval_def, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
        Polynomial.eval₂_map]
      have mv_poly_bounded : ((poly_eval_gaussian_theta_transformations G y : generated_subalgebra_group_action_height_bounds G →+* ℂ).comp
          (algebraMap B (generated_subalgebra_group_action_height_bounds G))).comp (θ : MvPolynomial κ ℂ →+* B) =
            MvPolynomial.eval (s y) := RingHom.ext fun c => hθ y c
      rw [mv_poly_bounded, AlgHom.coe_toRingHom, eval_hom_of_generator, ← Polynomial.eval_map]
      exact hP y y.2
  have : Algebra.IsAlgebraic B (generated_subalgebra_group_action_height_bounds G) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨p, rfl⟩ := (aeval (component_function G)).rangeRestrict_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : (aeval (component_function G)).rangeRestrict (C c) =
          algebraMap B (generated_subalgebra_group_action_height_bounds G) (algebraMap ℂ B c) := by
        rw [← IsScalarTower.algebraMap_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rw [this]
      exact isAlgebraic_algebraMap _
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with k | k
      · exact hleft k
      · exact hright k
  obtain ⟨u, hu_basis, hu⟩ := exists_isTranscendenceBasis_subset (R := ℂ) T
  have hcard : Cardinal.mk u ≤ r := by
    have hfin : u.Finite := (Set.finite_range _).subset hu_basis
    have := hfin.fintype
    rw [Cardinal.mk_fintype, Nat.cast_le]
    by_contra hlt
    push Not at hlt
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (r + 1)) (β := u)
      (by simpa using hlt)
    have hk : ∀ i, ∃ k, generator_in_subalgebra_group_action_height_bounds G (Sum.inl k) = ((emb i : u) : generated_subalgebra_group_action_height_bounds G) :=
      fun i => hu_basis (emb i).2
    choose k hk using hk
    obtain ⟨P, hP0, hP⟩ := hr k
    have hind : AlgebraicIndependent ℂ (fun i => generator_in_subalgebra_group_action_height_bounds G (Sum.inl (k i))) := by
      have := hu.1.comp emb emb.injective
      convert this using 1
      funext i
      exact hk i
    exact hP0 ((alg_indep_iff_vanishes_on_ball G _).1 hind P hP)
  intro j
  by_contra hno
  push Not at hno
  have hind : AlgebraicIndependent ℂ (fun i => generator_in_subalgebra_group_action_height_bounds G (Sum.inr (j i))) := by
    rw [alg_indep_iff_vanishes_on_ball]
    intro P hP
    by_contra hP0
    obtain ⟨t, ht, kernel_nonzero⟩ := hno P hP0
    exact kernel_nonzero (hP t ht)
  have h1 := hind.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin, ← hu.cardinalMk_eq_trdeg] at h1
  have h2 := h1.trans hcard
  norm_cast at h2
  omega

end matrix_quadratic_form_bounds.group_action_height_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_result_53 : matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds := by
  intro κ κ' _ r s f hs hf hr
  exact ⟨fun n e => matrix_quadratic_form_bounds.group_action_height_bounds.rank_preserved_under_sum_elim r n s f e hr, matrix_quadratic_form_bounds.group_action_height_bounds.transfers_algebraic_dependence_bound r s f hs hf hr⟩
