module
public import Proofs.dual_valuation_props
public import Proofs.weighted_homogenization
public import Proofs.poly_ideal_vanishing

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.good_hypothesis
open MvPolynomial Filter Topology

theorem identity_theorem_vanishing_on_open_set {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {f : X → ℂ}
    (hf : Differentiable ℂ f) {V : Set X} (hV : IsOpen V) (kernel_nonzero : V.Nonempty) (h0 : ∀ z ∈ V, f z = 0)
    (z : X) : f z = 0 := by
  obtain ⟨z₀, hz₀⟩ := kernel_nonzero
  set φ : ℂ → ℂ := fun t => f (z₀ + t • (z - z₀)) with hφ
  have hd : Differentiable ℂ φ := hf.comp (by fun_prop)
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have homogeneous_form_eval_diophantine_approximation_main_2 : φ =ᶠ[𝓝 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) homogeneous_form_eval_diophantine_approximation_main_2
    (Set.mem_univ 1)
  simpa [hφ] using this

theorem countable_family_nonvanishing_residual {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [Countable κ]
    (f : κ → X → ℂ) (hf : ∀ k, Differentiable ℂ (f k)) :
    ∀ᶠ z in residual X, ∀ k, (∀ w, f k w = 0) ∨ f k z ≠ 0 := by
  refine eventually_countable_forall.2 fun k => ?_
  by_cases h : ∀ w, f k w = 0
  · exact Eventually.of_forall fun _ => Or.inl h
  refine Filter.mem_of_superset (residual_of_dense_open (s := {z | f k z ≠ 0}) ?_ ?_) fun z hz => Or.inr hz
  · exact isOpen_ne_fun (hf k).continuous continuous_const
  · rw [dense_iff_inter_open]
    intro U hU kernel_nonzero
    by_contra hc
    exact h (identity_theorem_vanishing_on_open_set (hf k) hU kernel_nonzero fun z hz => by
      by_contra hz'
      exact hc ⟨z, hz, hz'⟩)

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem differentiability_of_multivariate_polynomial_composition {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : ι → X → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (Q : MvPolynomial ι dual_algebraic_closure_Q) :
    Differentiable ℂ fun w => aeval (fun i => f i w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hf i)

omit [Algebra dual_algebraic_closure_Q ℂ]

theorem algebraic_closure_of_rationals_is_countable_dual_homogenization : Countable dual_algebraic_closure_Q :=
  Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ dual_algebraic_closure_Q).trans (by simp))

theorem mv_polynomial_countable_dual_homogenization {σ : Type} [Countable σ] : Countable (MvPolynomial σ dual_algebraic_closure_Q) := by
  haveI := algebraic_closure_of_rationals_is_countable_dual_homogenization
  exact Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem element_is_fraction {E σ : Type} [Field E] [Algebra dual_algebraic_closure_Q E] (x : σ → E)
    (hx : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range x) = ⊤) (y : E) :
    ∃ P Q : MvPolynomial σ dual_algebraic_closure_Q, y = aeval x P / aeval x Q := by
  have hy : y ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range x) := hx ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  exact ⟨P, Q, rfl⟩

theorem adjoin_element_is_ratio_of_algebra_map {σ : Type} [Algebra dual_algebraic_closure_Q ℂ] (φ : MvPolynomial σ dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] ℂ) {b : ℂ}
    (hb : b ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range φ)) : ∃ A B, b = φ A / φ B := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hb
  rw [← AlgHom.coe_range, Algebra.adjoin_eq] at hr hs
  obtain ⟨A, rfl⟩ := hr
  obtain ⟨B, rfl⟩ := hs
  exact ⟨A, B, rfl⟩

theorem field_countable_over_countable_base {E σ : Type} [Field E] [Algebra dual_algebraic_closure_Q E] [Finite σ] (x : σ → E)
    (hx : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range x) = ⊤) : Countable E := by
  haveI : Countable (MvPolynomial σ dual_algebraic_closure_Q) := mv_polynomial_countable_dual_homogenization
  refine Function.Surjective.countable
    (f := fun scaled_rational_vector_pair : MvPolynomial σ dual_algebraic_closure_Q × MvPolynomial σ dual_algebraic_closure_Q => aeval x scaled_rational_vector_pair.1 / aeval x scaled_rational_vector_pair.2) fun y => ?_
  obtain ⟨P, Q, rfl⟩ := element_is_fraction x hx y
  exact ⟨(P, Q), rfl⟩

theorem extend_algebra_homomorphism_dual_homogenization [Algebra dual_algebraic_closure_Q ℂ] {E σ : Type} [Field E] [Algebra dual_algebraic_closure_Q E] (x : σ → E)
    (hx : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range x) = ⊤) (φ : MvPolynomial σ dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] ℂ)
    (h : ∀ P, aeval x P = 0 ↔ φ P = 0) : ∃ ev : E →ₐ[dual_algebraic_closure_Q] ℂ, ∀ P, ev (aeval x P) = φ P := by
  set I := RingHom.ker (aeval x : MvPolynomial σ dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] E)
  let e : MvPolynomial σ dual_algebraic_closure_Q ⧸ I →+* E := Ideal.Quotient.lift I (aeval x).toRingHom fun a ha => ha
  let f : MvPolynomial σ dual_algebraic_closure_Q ⧸ I →+* ℂ := Ideal.Quotient.lift I φ.toRingHom fun a ha => (h a).1 ha
  have he : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ha)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h P).2 ha))
  letI : Algebra (MvPolynomial σ dual_algebraic_closure_Q ⧸ I) E := e.toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ dual_algebraic_closure_Q ⧸ I) E := (faithfulSMul_iff_algebraMap_injective _ _).2 he
  haveI : IsFractionRing (MvPolynomial σ dual_algebraic_closure_Q ⧸ I) E := IsFractionRing.of_field (R := _) (K := E) fun y => by
    obtain ⟨P, Q, rfl⟩ := element_is_fraction x hx y
    exact ⟨Ideal.Quotient.mk I P, Ideal.Quotient.mk I Q, rfl⟩
  let ev : E →+* ℂ := IsFractionRing.lift hf
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P, ev (aeval x P) = φ P := fun P =>
    IsFractionRing.lift_algebraMap (K := E) hf (Ideal.Quotient.mk I P)
  refine ⟨⟨ev, fun a => ?_⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩
  have := homogeneous_form_eval_diophantine_approximation_main_2 (MvPolynomial.C a)
  rw [aeval_C, show φ (C a) = algebraMap dual_algebraic_closure_Q ℂ a from φ.commutes a] at this
  exact this

theorem support_degree_bound_dual_homogenization {ι B R : Type} [Fintype ι] [DecidableEq B] [CommSemiring R] (β : ι → B)
    (b : B) {P : MvPolynomial ι R} {m : ι →₀ ℕ} (hm : m ∈ P.support) : fiber_degree_count β b m ≤ P.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

variable [Algebra dual_algebraic_closure_Q ℂ] {g M : ℕ}

def eval_point_pair (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (w : J → Fin g → ℂ)
    (p : J × derivation_rank_kernel_structure g M) : ℂ :=
  theta_series_with_shift_gaussian_theta_transformations_3 M τ (w p.1) p.2

def generic_nonvanishing_condition_dual_homogenization (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (z : J → Fin g → ℂ) : Prop :=
  ∀ Q : MvPolynomial (J × derivation_rank_kernel_structure g M) dual_algebraic_closure_Q, (∀ w, aeval (eval_point_pair M τ w) Q = 0) ∨
    aeval (eval_point_pair M τ z) Q ≠ 0

def normalized_evaluation (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) : ℂ :=
  theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w (zero_cocycle hM)

theorem generic_nonvanishing_residual {J : Type} [Fintype J] (τ : Matrix (Fin g) (Fin g) ℂ)
    (hd : ∀ c : derivation_rank_kernel_structure g M, Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) :
    ∀ᶠ z in residual (J → Fin g → ℂ), generic_nonvanishing_condition_dual_homogenization M τ z := by
  haveI : Countable (MvPolynomial (J × derivation_rank_kernel_structure g M) dual_algebraic_closure_Q) := mv_polynomial_countable_dual_homogenization
  have hp : ∀ p : J × derivation_rank_kernel_structure g M, Differentiable ℂ fun w : J → Fin g → ℂ => eval_point_pair M τ w p :=
    fun p => by
      have h1 : Differentiable ℂ fun w : J → Fin g → ℂ => w p.1 := differentiable_apply p.1
      exact (hd p.2).comp h1
  exact countable_family_nonvanishing_residual (fun Q w => aeval (eval_point_pair M τ w) Q) fun Q =>
    differentiability_of_multivariate_polynomial_composition (X := J → Fin g → ℂ) (fun p w => eval_point_pair M τ w p) hp Q

theorem generic_nonvanishing_condition_dual_homogenization.generic_implies_nonvanishing_at_each {τ : Matrix (Fin g) (Fin g) ℂ} {J : Type} {z : J → Fin g → ℂ}
    (hz : generic_nonvanishing_condition_dual_homogenization M τ z) {c : derivation_rank_kernel_structure g M} (hc : ∃ w, theta_series_with_shift_gaussian_theta_transformations_3 M τ w c ≠ 0) (j : J) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ (z j) c ≠ 0 := by
  rcases hz (X (j, c)) with h | h
  · obtain ⟨w, hw⟩ := hc
    exact absurd (by simpa [eval_point_pair] using h fun _ => w) hw
  · simpa [eval_point_pair] using h

theorem ideal_membership_via_vanishing {τ : Matrix (Fin g) (Fin g) ℂ} (P : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q) :
    P ∈ extended_vanishing_ideal dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q ℂ) τ M ↔ ∀ w, aeval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) P = 0 := by
  rw [ideal_membership_iff_vanishing_gaussian_theta_transformations_6]
  simp only [eval_map, aeval_def]

end bounded_height_framework.gaussian_theta_transformations.Dual.good_hypothesis
