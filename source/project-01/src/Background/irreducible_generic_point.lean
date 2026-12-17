import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.variable_ideal_rees_algebra
import Background.ideal_sheaf_quotient_hom
import Background.smooth_subscheme_covering
import Background.ideal_sheaf_localization_4
import Background.affine_scheme_ideal_maps
import Background.ideal_sheaf_support_7
import Background.stalk_ideal_germ
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem max_irreducible_closed_is_closed {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : closure C = C :=
  hmax (closure C) hC.closure (hS.closure_subset_iff.mpr hCS) subset_closure

theorem max_irreducible_closed_is_irreducible_closed {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : IsClosed C := by
  have h1 : IsIrreducible (closure C) := hC.closure
  have h2 : closure C ⊆ S := hS.closure_subset_iff.mpr hCS
  have h3 : C ⊆ closure C := subset_closure
  have h : closure C = C := hmax (closure C) h1 h2 h3
  exact closure_eq_iff_isClosed.mp h

theorem max_irreducible_has_generic_point {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : ∃ ξ : X, closure ({ξ} : Set X) = C := by
  have h_max_is_closed : IsClosed C := max_irreducible_closed_is_irreducible_closed hC hCS hmax hS
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC h_max_is_closed
  exact ⟨ξ, hξ⟩

theorem generic_point_is_unique {X : Scheme.{u}} {C S : Set X}
    (_hC : IsIrreducible C) (h_c_subset_s : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) {ξ index_map_x : X} (hξ : closure ({ξ} : Set X) = C) (neg_varpi_le_xi : index_map_x ∈ S)
    (hspec : ξ ∈ closure ({index_map_x} : Set X)) : index_map_x = ξ := by
  have hirr : IsIrreducible (closure ({index_map_x} : Set X)) :=
    (isIrreducible_singleton (x := index_map_x)).closure
  have hsub : closure ({index_map_x} : Set X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr neg_varpi_le_xi)
  have h_c_subset_support : C ⊆ closure ({index_map_x} : Set X) := by
    rw [← hξ]
    exact closure_minimal (Set.singleton_subset_iff.mpr hspec) isClosed_closure
  have heq : closure ({index_map_x} : Set X) = C := hmax _ hirr hsub h_c_subset_support
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure ({index_map_x} : Set X) = closure ({ξ} : Set X) := by rw [heq, hξ]
  exact (inseparable_iff_closure_eq.mpr nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat).eq

def finsupp_total_degree_ideal_sheaf_smooth_resolution {T : Type*} (f : T →₀ ℕ) : ℕ := f.sum fun _ n => n

theorem finsupp_total_degree_zero {T : Type*} : finsupp_total_degree_ideal_sheaf_smooth_resolution (0 : T →₀ ℕ) = 0 := by
  simp [finsupp_total_degree_ideal_sheaf_smooth_resolution]

theorem finsupp_total_degree_additive {T : Type*} (f g : T →₀ ℕ) : finsupp_total_degree_ideal_sheaf_smooth_resolution (f + g) = finsupp_total_degree_ideal_sheaf_smooth_resolution f + finsupp_total_degree_ideal_sheaf_smooth_resolution g := by
  show (f + g).sum (fun _ n => n) = f.sum (fun _ n => n) + g.sum (fun _ n => n)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem finsupp_total_degree_single {T : Type*} [DecidableEq T] (t : T) (n : ℕ) :
    finsupp_total_degree_ideal_sheaf_smooth_resolution (Finsupp.single t n) = n := by
  show (Finsupp.single t n).sum (fun _ m => m) = n
  exact Finsupp.sum_single_index rfl

def monomial_evaluation_ideal_sheaf_smooth_resolution {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f : T →₀ ℕ) : A :=
  f.prod fun t n => x t ^ n

theorem monomial_evaluation_zero_exponent {A : Type*} [CommRing A] {T : Type*} (x : T → A) :
    monomial_evaluation_ideal_sheaf_smooth_resolution x (0 : T →₀ ℕ) = 1 := by
  simp [monomial_evaluation_ideal_sheaf_smooth_resolution]

theorem monomial_prod_add {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f g : T →₀ ℕ) :
    monomial_evaluation_ideal_sheaf_smooth_resolution x (f + g) = monomial_evaluation_ideal_sheaf_smooth_resolution x f * monomial_evaluation_ideal_sheaf_smooth_resolution x g := by
  show (f + g).prod (fun t n => x t ^ n)
      = f.prod (fun t n => x t ^ n) * g.prod (fun t n => x t ^ n)
  exact Finsupp.prod_add_index' (fun a => pow_zero (x a)) (fun a b₁ b₂ => pow_add (x a) b₁ b₂)

theorem monomial_single_eq_pow {A : Type*} [CommRing A] {T : Type*} [DecidableEq T] (x : T → A)
    (t : T) (n : ℕ) : monomial_evaluation_ideal_sheaf_smooth_resolution x (Finsupp.single t n) = x t ^ n := by
  show (Finsupp.single t n).prod (fun t m => x t ^ m) = x t ^ n
  exact Finsupp.prod_single_index (pow_zero (x t))

theorem monomial_map_ring_hom {A B : Type*} [CommRing A] [CommRing B] {T : Type*} (φ : A →+* B)
    (x : T → A) (f : T →₀ ℕ) : φ (monomial_evaluation_ideal_sheaf_smooth_resolution x f) = monomial_evaluation_ideal_sheaf_smooth_resolution (fun t => φ (x t)) f := by
  classical
  simp [monomial_evaluation_ideal_sheaf_smooth_resolution, Finsupp.prod, map_prod, map_pow]

private theorem prod_powers_in_ideal_pow {A : Type*} [CommRing A] {T : Type*}
    (x : T → A) (I : Ideal A) (hx : ∀ t : T, x t ∈ I) (g : T → ℕ) (s : Finset T) :
    (∏ t ∈ s, x t ^ g t) ∈ I ^ (∑ t ∈ s, g t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx a) (g a)) ih

theorem monomial_in_ideal_pow {A : Type*} [CommRing A] {T : Type*} (x : T → A) (I : Ideal A)
    (hx : ∀ t : T, x t ∈ I) (f : T →₀ ℕ) : monomial_evaluation_ideal_sheaf_smooth_resolution x f ∈ I ^ finsupp_total_degree_ideal_sheaf_smooth_resolution f := by
  have h1 : monomial_evaluation_ideal_sheaf_smooth_resolution x f = ∏ t ∈ f.support, x t ^ f t := rfl
  have h2 : finsupp_total_degree_ideal_sheaf_smooth_resolution f = ∑ t ∈ f.support, f t := rfl
  rw [h1, h2]
  exact prod_powers_in_ideal_pow x I hx (fun t => f t) f.support

def partial_monomial {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) : A :=
  x s ^ (c - finsupp_total_degree_ideal_sheaf_smooth_resolution f) * monomial_evaluation_ideal_sheaf_smooth_resolution (fun t : ↥(S.erase s) => x t.1) f

private theorem monomial_map_scaled {A B : Type*} [CommRing A] [CommRing B]
    {T : Type*} (φ : A →+* B) (u : T → A) (v : T → B) (b : B)
    (h : ∀ t : T, φ (u t) = v t * b) (f : T →₀ ℕ) :
    φ (monomial_evaluation_ideal_sheaf_smooth_resolution u f) = monomial_evaluation_ideal_sheaf_smooth_resolution v f * b ^ finsupp_total_degree_ideal_sheaf_smooth_resolution f := by
  classical
  refine Finsupp.induction_linear f ?_ ?_ ?_
  · simp only [monomial_evaluation_zero_exponent, finsupp_total_degree_zero, pow_zero, mul_one, map_one]
  · intro p q hp hq
    simp only [monomial_prod_add, finsupp_total_degree_additive, map_mul, hp, hq, pow_add]
    ring
  · intro t n
    simp only [monomial_single_eq_pow, finsupp_total_degree_single, map_pow, h, mul_pow]

theorem partial_monomial_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {m : ℕ}
    (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m)
    (phi_comp_i_eq_s : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : finsupp_total_degree_ideal_sheaf_smooth_resolution f ≤ c) :
    φ (partial_monomial x S s c f) =
      y s ^ c * monomial_evaluation_ideal_sheaf_smooth_resolution (fun t : ↥(S.erase s) => y t.1) f := by
  have h_sum_elim_eq : ∀ t : ↥(S.erase s), φ (x t.1) = y t.1 * y s := by
    intro t
    obtain ⟨height_one_spectrum_of_maximal, htS⟩ := Finset.mem_erase.mp t.2
    exact hφ t.1 htS height_one_spectrum_of_maximal
  have h_nat_degree_bound_3 : partial_monomial x S s c f
      = x s ^ (c - finsupp_total_degree_ideal_sheaf_smooth_resolution f) * monomial_evaluation_ideal_sheaf_smooth_resolution (fun t : ↥(S.erase s) => x t.1) f := rfl
  have key := monomial_map_scaled φ (fun t : ↥(S.erase s) => x t.1)
      (fun t : ↥(S.erase s) => y t.1) (y s) h_sum_elim_eq f
  rw [h_nat_degree_bound_3, map_mul, map_pow, phi_comp_i_eq_s, key]
  have hc : y s ^ c = y s ^ (c - finsupp_total_degree_ideal_sheaf_smooth_resolution f) * y s ^ finsupp_total_degree_ideal_sheaf_smooth_resolution f := by
    rw [← pow_add, Nat.sub_add_cancel hf]
  rw [hc]
  ring

def filtration_ideal {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) : Ideal A :=
  Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, finsupp_total_degree_ideal_sheaf_smooth_resolution f ≤ c ∧ a = partial_monomial x S s c f}

private theorem filtration_ideal_unfold {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) :
    filtration_ideal x S s c =
      Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, finsupp_total_degree_ideal_sheaf_smooth_resolution f ≤ c ∧
        a = partial_monomial x S s c f} := rfl

private theorem partial_monomial_mem_filtration {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ)
    (hf : finsupp_total_degree_ideal_sheaf_smooth_resolution f ≤ c) :
    partial_monomial x S s c f ∈ filtration_ideal x S s c := by
  rw [filtration_ideal_unfold x S s c]
  exact Ideal.subset_span ⟨f, hf, rfl⟩

private theorem partial_monomial_mul_xs_in_filtration {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : finsupp_total_degree_ideal_sheaf_smooth_resolution f ≤ c) :
    partial_monomial x S s c f * x s ∈ filtration_ideal x S s (c + 1) := by
  have h1 : c + 1 - finsupp_total_degree_ideal_sheaf_smooth_resolution f = (c - finsupp_total_degree_ideal_sheaf_smooth_resolution f) + 1 := by omega
  have h2 : partial_monomial x S s c f * x s = partial_monomial x S s (c + 1) f := by
    simp only [partial_monomial, h1, pow_succ]
    ring
  rw [h2]
  exact partial_monomial_mem_filtration x S s (c + 1) f (hf.trans (Nat.le_succ c))

private theorem partial_monomial_mul_xt_in_filtration {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : finsupp_total_degree_ideal_sheaf_smooth_resolution f ≤ c)
    (t : ↥(S.erase s)) :
    partial_monomial x S s c f * x t.1 ∈ filtration_ideal x S s (c + 1) := by
  have total_coeff_degree : finsupp_total_degree_ideal_sheaf_smooth_resolution (f + Finsupp.single t 1) = finsupp_total_degree_ideal_sheaf_smooth_resolution f + 1 := by
    rw [finsupp_total_degree_additive, finsupp_total_degree_single]
  have h3 : c + 1 - (finsupp_total_degree_ideal_sheaf_smooth_resolution f + 1) = c - finsupp_total_degree_ideal_sheaf_smooth_resolution f := by omega
  have h2 : partial_monomial x S s c f * x t.1
      = partial_monomial x S s (c + 1) (f + Finsupp.single t 1) := by
    simp only [partial_monomial, total_coeff_degree, h3, monomial_prod_add, monomial_single_eq_pow, pow_one]
    ring
  rw [h2]
  refine partial_monomial_mem_filtration x S s (c + 1) (f + Finsupp.single t 1) ?_
  rw [total_coeff_degree]
  omega

private theorem filtration_mul_var_in_next {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (i : Fin m) (hi : i ∈ S) (r : A)
    (hr : r ∈ filtration_ideal x S s c) :
    r * x i ∈ filtration_ideal x S s (c + 1) := by
  have key : filtration_ideal x S s c ≤
      Submodule.comap (LinearMap.mulRight A (x i)) (filtration_ideal x S s (c + 1)) := by
    rw [filtration_ideal_unfold x S s c]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨f, hf, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    by_cases his : i = s
    · have hx : partial_monomial x S s c f * x i = partial_monomial x S s c f * x s := by rw [his]
      rw [hx]
      exact partial_monomial_mul_xs_in_filtration x S s c f hf
    · exact partial_monomial_mul_xt_in_filtration x S s c f hf ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩
  have h := key hr
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  exact h

private theorem filtration_mul_span_in_next {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (r : A) (hr : r ∈ filtration_ideal x S s c)
    (y : A) (hy : y ∈ Ideal.span (x '' (S : Set (Fin m)))) :
    r * y ∈ filtration_ideal x S s (c + 1) := by
  have key : Ideal.span (x '' (S : Set (Fin m))) ≤
      Submodule.comap (LinearMap.mulRight A r) (filtration_ideal x S s (c + 1)) := by
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    rw [mul_comm (x i) r]
    exact filtration_mul_var_in_next x S s c i (Finset.mem_coe.mp hi) r hr
  have h := key hy
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  rw [mul_comm r y]
  exact h

theorem span_ideal_pow_le_filtration {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (_hs : s ∈ S) (c : ℕ) :
    Ideal.span (x '' (S : Set (Fin m))) ^ c ≤ filtration_ideal x S s c := by
  induction c with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      have h0 : (1 : A) = partial_monomial x S s 0 0 := by
        simp [partial_monomial, finsupp_total_degree_zero, monomial_evaluation_zero_exponent]
      rw [h0]
      exact partial_monomial_mem_filtration x S s 0 0 finsupp_total_degree_zero.le
  | succ c ih =>
      rw [pow_succ]
      refine Ideal.mul_le.mpr ?_
      intro r hr y hy
      exact filtration_mul_span_in_next x S s c r (ih hr) y hy

private theorem map_C_eq_ker_map_quotient {R : Type*} [CommRing R] (P : Ideal R)
    (σ : Type*) :
    Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P =
      RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) := by
  rw [MvPolynomial.ker_map, Ideal.mk_ker]

theorem prime_ideal_map_C_preserves_prime {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (σ : Type*) :
    (Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P).IsPrime := by
  have hdom : IsDomain (R ⧸ P) := inferInstance
  have poly_quotient_domain : IsDomain (MvPolynomial σ (R ⧸ P)) := inferInstance
  rw [map_C_eq_ker_map_quotient P σ]
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro hmem
    have h1 : (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) 1 = 0 := RingHom.mem_ker.mp hmem
    rw [map_one] at h1
    have h2 := congrArg (fun f : MvPolynomial σ (R ⧸ P) => MvPolynomial.constantCoeff f) h1
    simp only [map_one, map_zero] at h2
    exact one_ne_zero h2
  · intro x y hxy
    rw [RingHom.mem_ker, map_mul] at hxy
    rcases mul_eq_zero.mp hxy with h | h
    · exact Or.inl (RingHom.mem_ker.mpr h)
    · exact Or.inr (RingHom.mem_ker.mpr h)

private theorem coeff_in_minimal_prime {R : Type*} [CommRing R] {σ : Type*}
    (eigenvector_equation : Ideal (MvPolynomial σ R)) [eigenvector_equation.IsPrime]
    (exists_orthogonal_nilpotent_element : ∀ K : Ideal (MvPolynomial σ R), K.IsPrime → K ≤ eigenvector_equation → eigenvector_equation ≤ K)
    {p : MvPolynomial σ R} (hp : p ∈ eigenvector_equation) (d : σ →₀ ℕ) :
    MvPolynomial.C (p.coeff d) ∈ eigenvector_equation := by
  have hq : (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) eigenvector_equation).IsPrime :=
    Ideal.comap_isPrime (MvPolynomial.C : R →+* MvPolynomial σ R) eigenvector_equation
  have hle : Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R)
      (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) eigenvector_equation) ≤ eigenvector_equation :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have independent_on_Z := exists_orthogonal_nilpotent_element _
    (prime_ideal_map_C_preserves_prime (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) eigenvector_equation) σ) hle
  exact Ideal.mem_comap.mp ((MvPolynomial.mem_map_C_iff.mp (independent_on_Z hp)) d)

private theorem C_mul_X_pow_eq_monomial_2 {R : Type*} [CommRing R] {σ : Type*}
    (f : σ →₀ ℕ) (r : R) :
    MvPolynomial.C r * monomial_evaluation_ideal_sheaf_smooth_resolution (fun t : σ => (MvPolynomial.X t : MvPolynomial σ R)) f
      = MvPolynomial.monomial f r :=
  MvPolynomial.monomial_eq.symm

theorem valuation_inequality_with_comap {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {m : ℕ} (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S)
    (phi_comp_i_eq_s : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (hy : y s ∈ nonZeroDivisors B)
    (e : (B ⧸ Ideal.span {y s}) ≃+*
      MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
    (heC : ∀ a : A, e (Ideal.Quotient.mk (Ideal.span {y s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a))
    (heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {y s}) (y t.1)) = MvPolynomial.X t)
    (P : Ideal B) [P.IsPrime] (h_y_exists_8 : y s ∈ P)
    (h_min_prime : ∀ Q : Ideal B, Q.IsPrime → Q ≤ P → y s ∈ Q → P ≤ Q)
    (c : ℕ) (J : Ideal A) (left_kernel_of_one_minus_eps : J ≤ Ideal.span (x '' (S : Set (Fin m))) ^ c)
    (J' : Ideal B) (h_j'_le_p : J' ≤ P)
    (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Ideal.map φ J ≤ Ideal.span {y s ^ c} * J') :
    J ≤ Ideal.comap φ P ^ (c + 1) := by
  classical
  obtain ⟨Ψ, h_psi_3, hΨ⟩ :
      ∃ Ψ : B →+* MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))),
        Function.Surjective Ψ ∧
          ∀ b : B, Ψ b = e (Ideal.Quotient.mk (Ideal.span {y s}) b) := by
    refine ⟨e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {y s})), ?_, ?_⟩
    · intro q
      obtain ⟨z, hz⟩ := e.surjective q
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨b, ?_⟩
      show e (Ideal.Quotient.mk (Ideal.span {y s}) b) = q
      rw [hb, hz]
    · intro b
      simp
  have has_fderiv_at : Ψ (y s) = 0 := by
    rw [hΨ, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (y s)), map_zero]
  have h_filter_map : ∀ a : A, Ψ (φ a)
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a) := by
    intro a
    rw [hΨ]
    exact heC a
  have psi_x_eq_phi : ∀ t : ↥(S.erase s), Ψ (y t.1) = MvPolynomial.X t := by
    intro t
    rw [hΨ]
    exact heX t
  have h_sum_elim_eq : (fun t : ↥(S.erase s) => Ψ (y t.1))
      = fun t : ↥(S.erase s) => (MvPolynomial.X t :
        MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m))))) := funext psi_x_eq_phi
  have forall_mv_poly : RingHom.ker Ψ ≤ P := by
    intro b hb
    have corollary_Q : Ψ b = 0 := RingHom.mem_ker.mp hb
    rw [hΨ] at corollary_Q
    have hb1 : (Ideal.Quotient.mk (Ideal.span {y s})) b = 0 := by
      apply e.injective
      rw [corollary_Q, map_zero]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h_y_exists_8)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb1)
  have term_hgtsqi : Ideal.comap Ψ (Ideal.map Ψ P) ≤ P := by
    intro b hb
    obtain ⟨p0, p0_in_filtered_set, h_result_19⟩ :=
      (Ideal.mem_map_iff_of_surjective Ψ h_psi_3).mp (Ideal.mem_comap.mp hb)
    have diophantine_approximation_property_holds_integral_extension_auto : b - p0 ∈ RingHom.ker Ψ := by
      rw [RingHom.mem_ker, map_sub, h_result_19, sub_self]
    have h_sum_eq_2 : (b - p0) + p0 ∈ P := P.add_mem (forall_mv_poly diophantine_approximation_property_holds_integral_extension_auto) p0_in_filtered_set
    simpa using h_sum_eq_2
  have hPprime : (Ideal.map Ψ P).IsPrime := by
    constructor
    · intro htop
      have h1 : (1 : MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
          ∈ Ideal.map Ψ P := by
        rw [htop]
        exact Submodule.mem_top
      have h2 : (1 : B) ∈ Ideal.comap Ψ (Ideal.map Ψ P) := by
        rw [Ideal.mem_comap, map_one]
        exact h1
      have p_ne_top : P = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        exact term_hgtsqi h2
      exact Ideal.IsPrime.ne_top ‹P.IsPrime› p_ne_top
    · intro p q hpq
      obtain ⟨b, rfl⟩ := h_psi_3 p
      obtain ⟨b', rfl⟩ := h_psi_3 q
      have hb : b * b' ∈ P := by
        apply term_hgtsqi
        rw [Ideal.mem_comap, map_mul]
        exact hpq
      rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hb with h | h
      · exact Or.inl (Ideal.mem_map_of_mem Ψ h)
      · exact Or.inr (Ideal.mem_map_of_mem Ψ h)
  have exists_orthogonal_nilpotent_element : ∀ K : Ideal (MvPolynomial ↥(S.erase s)
      (A ⧸ Ideal.span (x '' (S : Set (Fin m))))),
      K.IsPrime → K ≤ Ideal.map Ψ P → Ideal.map Ψ P ≤ K := by
    intro K hK hle
    have := hK
    have h2 : Ideal.comap Ψ K ≤ P := le_trans (Ideal.comap_mono hle) term_hgtsqi
    have h3 : y s ∈ Ideal.comap Ψ K := by
      rw [Ideal.mem_comap, has_fderiv_at]
      exact K.zero_mem
    have h4 := h_min_prime (Ideal.comap Ψ K) (Ideal.comap_isPrime Ψ K) h2 h3
    exact le_trans (Ideal.map_mono h4) (Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hxQ : ∀ i ∈ S, x i ∈ Ideal.comap φ P := by
    intro i hi
    rw [Ideal.mem_comap]
    by_cases h : i = s
    · rw [h, phi_comp_i_eq_s]
      exact h_y_exists_8
    · rw [hφ i hi h]
      exact Ideal.mul_mem_left _ _ h_y_exists_8
  have root_product_monic : ∀ f : ↥(S.erase s) →₀ ℕ, finsupp_total_degree_ideal_sheaf_smooth_resolution f ≤ c →
      partial_monomial x S s c f ∈ Ideal.comap φ P ^ c := by
    intro f hf
    have h1 : x s ^ (c - finsupp_total_degree_ideal_sheaf_smooth_resolution f) ∈ Ideal.comap φ P ^ (c - finsupp_total_degree_ideal_sheaf_smooth_resolution f) :=
      Ideal.pow_mem_pow (hxQ s hs) _
    have h2 : monomial_evaluation_ideal_sheaf_smooth_resolution (fun t : ↥(S.erase s) => x t.1) f ∈ Ideal.comap φ P ^ finsupp_total_degree_ideal_sheaf_smooth_resolution f :=
      monomial_in_ideal_pow (fun t : ↥(S.erase s) => x t.1) (Ideal.comap φ P)
        (fun t => hxQ t.1 (Finset.mem_of_mem_erase t.2)) f
    have h3 := Ideal.mul_mem_mul h1 h2
    rw [← pow_add, Nat.sub_add_cancel hf] at h3
    exact h3
  intro a ha
  have haM : a ∈ filtration_ideal x S s c :=
    span_ideal_pow_le_filtration x S s hs c (left_kernel_of_one_minus_eps ha)
  have a_in_span : a ∈ Submodule.span A
      {b : A | ∃ f : ↥(S.erase s) →₀ ℕ, finsupp_total_degree_ideal_sheaf_smooth_resolution f ≤ c ∧ b = partial_monomial x S s c f} := haM
  obtain ⟨cf, h_mem_span_4, h_mem_span_9⟩ := Submodule.mem_span_set.mp a_in_span
  have hex : ∀ g ∈ cf.support, ∃ f : ↥(S.erase s) →₀ ℕ,
      finsupp_total_degree_ideal_sheaf_smooth_resolution f ≤ c ∧ g = partial_monomial x S s c f := by
    intro g hg
    exact h_mem_span_4 (Finset.mem_coe.mpr hg)
  choose! h_choice_8 h_eq_aeval hfeq using hex
  have hinj : ∀ g ∈ cf.support, ∀ g' ∈ cf.support, h_choice_8 g = h_choice_8 g' → g = g' := by
    intro g hg g' hg' hgg
    have e1 := hfeq g hg
    rw [hgg] at e1
    exact e1.trans (hfeq g' hg').symm
  have hsum : a = ∑ i ∈ cf.support, cf i * i := by
    rw [← h_mem_span_9]
    simp [Finsupp.sum, smul_eq_mul]
  have ha' : a = ∑ i ∈ cf.support, cf i * partial_monomial x S s c (h_choice_8 i) := by
    rw [hsum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← hfeq i hi]
  have hφa : φ a = y s ^ c *
      ∑ i ∈ cf.support, φ (cf i) * monomial_evaluation_ideal_sheaf_smooth_resolution (fun t : ↥(S.erase s) => y t.1) (h_choice_8 i) := by
    rw [ha', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [map_mul, partial_monomial_map φ x y S s phi_comp_i_eq_s hφ c (h_choice_8 i) (h_eq_aeval i hi)]
    ring
  have mem_span_image_2 : φ a ∈ Ideal.span {y s ^ c} * J' := map_commutes_homogeneous_component_linear_forms_and_integrality_conditions (Ideal.mem_map_of_mem φ ha)
  obtain ⟨j, h_mem_span_mul, h_witt_eval_idiom⟩ := Ideal.mem_span_singleton_mul.mp mem_span_image_2
  have sum_expression : (∑ i ∈ cf.support, φ (cf i) *
      monomial_evaluation_ideal_sheaf_smooth_resolution (fun t : ↥(S.erase s) => y t.1) (h_choice_8 i)) = j := by
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hy c)).mp ?_
    rw [← hφa]
    exact h_witt_eval_idiom.symm
  have key_witness_u : (∑ i ∈ cf.support, φ (cf i) *
      monomial_evaluation_ideal_sheaf_smooth_resolution (fun t : ↥(S.erase s) => y t.1) (h_choice_8 i)) ∈ P := by
    rw [sum_expression]
    exact h_j'_le_p h_mem_span_mul
  have h_k_scalar_zero : Ψ (∑ i ∈ cf.support, φ (cf i) *
        monomial_evaluation_ideal_sheaf_smooth_resolution (fun t : ↥(S.erase s) => y t.1) (h_choice_8 i))
      = ∑ i ∈ cf.support, MvPolynomial.monomial (h_choice_8 i)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_mul, h_filter_map, monomial_map_ring_hom, h_sum_elim_eq]
    exact C_mul_X_pow_eq_monomial_2 (h_choice_8 i) _
  have hcoeff : ∀ g₀ ∈ cf.support,
      (∑ i ∈ cf.support, MvPolynomial.monomial (h_choice_8 i)
            (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i))).coeff (h_choice_8 g₀)
        = Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g₀) := by
    intro g₀ hg₀
    have reduce_polynomial_identity_to_S : ∀ g ∈ cf.support, g ≠ g₀ →
        (MvPolynomial.monomial (h_choice_8 g)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g))).coeff (h_choice_8 g₀) = 0 := by
      intro g hg kernel_nonzero
      have hne' : h_choice_8 g ≠ h_choice_8 g₀ := fun hh => kernel_nonzero (hinj g hg g₀ hg₀ hh)
      rw [MvPolynomial.coeff_monomial, if_neg hne']
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem g₀ hg₀ reduce_polynomial_identity_to_S,
      MvPolynomial.coeff_monomial]
    simp
  have h_support_in_comap : ∀ g ∈ cf.support, cf g ∈ Ideal.comap φ P := by
    intro g hg
    have h1 : Ψ (∑ i ∈ cf.support, φ (cf i) *
        monomial_evaluation_ideal_sheaf_smooth_resolution (fun t : ↥(S.erase s) => y t.1) (h_choice_8 i)) ∈ Ideal.map Ψ P :=
      Ideal.mem_map_of_mem Ψ key_witness_u
    rw [h_k_scalar_zero] at h1
    have h2 := coeff_in_minimal_prime (Ideal.map Ψ P) exists_orthogonal_nilpotent_element h1 (h_choice_8 g)
    rw [hcoeff g hg] at h2
    have h3 : Ψ (φ (cf g)) ∈ Ideal.map Ψ P := by
      rw [h_filter_map]
      exact h2
    exact Ideal.mem_comap.mpr (term_hgtsqi (Ideal.mem_comap.mpr h3))
  rw [ha']
  refine Ideal.sum_mem _ ?_
  intro i hi
  have h3 : (Ideal.comap φ P) ^ (c + 1)
      = (Ideal.comap φ P) * (Ideal.comap φ P) ^ c := by
    rw [pow_succ, mul_comm]
  rw [h3]
  exact Ideal.mul_mem_mul (h_support_in_comap i hi) (root_product_monic (h_choice_8 i) (h_eq_aeval i hi))

private theorem germ_map_le_maximal_ideal {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) :
    Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (hU.primeIdealOf x).asIdeal
      ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) := by
  have := hU.isLocalization_stalk x
  refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  rw [Ideal.mem_comap]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (hU.primeIdealOf x).asIdeal a).mpr ha

private theorem mem_support_iff_ideal_le_prime_ideal_sheaf {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) (x : ↥U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  constructor
  · intro hx
    exact ideal_sheaf_support_ideal_containment I hU x.2 hx
  · intro hx
    rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_eq_germ_image I (x : X) ⟨U, hU⟩ x.2]
    exact le_trans (Ideal.map_mono hx) (germ_map_le_maximal_ideal hU x)

private theorem ideal_power_le_order {X : Scheme.{u}} (J : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) (n : ℕ)
    (h : J.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal ^ n) :
    ((n : ℕ) : ℕ∞) ≤ ideal_sheaf_order J (x : X) := by
  rw [le_ideal_sheaf_order_iff_pow_le_stalk, stalk_ideal_eq_germ_image J (x : X) ⟨U, hU⟩ x.2]
  calc Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (J.ideal ⟨U, hU⟩)
      ≤ Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          ((hU.primeIdealOf x).asIdeal ^ n) := Ideal.map_mono h
    _ = (Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          (hU.primeIdealOf x).asIdeal) ^ n := Ideal.map_pow _ _ _
    _ ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) ^ n :=
        Ideal.pow_right_mono (germ_map_le_maximal_ideal hU x) n

private theorem prime_spectrum_surjective_onto_affine_open {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (q : PrimeSpectrum Γ(X, U)) :
    ∃ y : ↥U, hU.primeIdealOf y = q := by
  refine ⟨hU.isoSpec.inv.base q, ?_⟩
  have h0 := congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) => f.base q) hU.isoSpec.inv_hom_id
  exact h0

theorem minimal_support_not_contained {k : Type u} [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [IsLocallyNoetherian X] [IsLocallyNoetherian X₁]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hE : locally_generated_by_chart p Z E)
    (π : X₁ ⟶ X) (hπ : normalized_blowup π Z)
    (J : X.IdealSheafData) (c : ℕ)
    (add_order_eq_n_2 : ∀ x : X, x ∈ Z.support → ideal_sheaf_order J x = (c : ℕ∞))
    (J' : X₁.IdealSheafData)
    (pred_trace : ideal_sheaf_data_comap π Z ^ c * J' = J.comap π)
    (C : Set X₁)
    (irreducible_map : IsIrreducible C)
    (h_c_subset_support : C ⊆ ((ideal_sheaf_data_comap π Z).support : Set X₁))
    (weight_bound_3 : ∀ T : Set X₁, IsIrreducible T →
      T ⊆ ((ideal_sheaf_data_comap π Z).support : Set X₁) → C ⊆ T → T = C) :
    ¬ (C ⊆ (J'.support : Set X₁)) := by
  classical
  intro h_intro_18
  have h_extra_14 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smooth_subscheme_of Z E hE
  have hclosed : IsClosed ((ideal_sheaf_data_comap π Z).support : Set X₁) :=
    (ideal_sheaf_data_comap π Z).support.2
  obtain ⟨ξ, hξ⟩ := max_irreducible_has_generic_point irreducible_map h_c_subset_support weight_bound_3 hclosed
  have h_mem_closure_2 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure rfl
  have h_in_subalgebra : ξ ∈ (ideal_sheaf_data_comap π Z).support := h_c_subset_support h_mem_closure_2
  have h_dim_eq_rank : ξ ∈ J'.support := h_intro_18 h_mem_closure_2
  have h_z_eq : π.base ξ ∈ Z.support := by
    have h1 : ξ ∈ (Z.comap π).support := by
      rw [← ideal_sheaf_data_comap_eq π Z]; exact h_in_subalgebra
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    exact h1
  obtain ⟨U, hU, m, cc, S, h_mem_u, h_deformation⟩ :=
    smooth_ideal_sheaf_local_coord_chart p Z (π.base ξ) h_z_eq
  have hZU : ideal_sheaf_data_restrict Z U = cc.pullback_ideal S :=
    ideal_sheaf_data_from_span hU cc Z S h_deformation
  have h_mem_closed_ball : ξ ∈ (TopologicalSpace.Opens.map π.base).obj U := h_mem_u
  obtain ⟨s, hs, h_intro_var_38⟩ := chosen_lifted_charts_cover π cc S hπ hZU ξ h_mem_closed_ball
  set B := choose_lifted_chart π cc S hπ hZU s hs with b_def
  have hV : IsAffineOpen B.domain := blowup_chart_domain_is_affine_open hU hπ hZU hs
  set φ := (π.appLE U B.domain B.domain_le_preimage).hom with phi_def
  set P : Ideal Γ(X₁, B.domain) := (hV.primeIdealOf ⟨ξ, h_intro_var_38⟩).asIdeal with h_p_def_4
  have hPprime : P.IsPrime := (hV.primeIdealOf ⟨ξ, h_intro_var_38⟩).isPrime
  have h_ideal_mem_4 : (ideal_sheaf_data_comap π Z).ideal ⟨B.domain, hV⟩
      = Ideal.span {B.fin2_decompose.coeff_in_W_of_sum_mem s} :=
    ideal_eq_span_single_gen hU hπ hZU hs
  have h_y_exists_8 : B.fin2_decompose.coeff_in_W_of_sum_mem s ∈ P := by
    have h := (mem_support_iff_ideal_le_prime_ideal_sheaf (ideal_sheaf_data_comap π Z) hV ⟨ξ, h_intro_var_38⟩).mp h_in_subalgebra
    rw [h_ideal_mem_4] at h
    exact h (Ideal.mem_span_singleton_self _)
  have h_j'_le_p : J'.ideal ⟨B.domain, hV⟩ ≤ P :=
    (mem_support_iff_ideal_le_prime_ideal_sheaf J' hV ⟨ξ, h_intro_var_38⟩).mp h_dim_eq_rank
  have phi_comp_i_eq_s : φ (cc.coeff_in_W_of_sum_mem s) = B.fin2_decompose.coeff_in_W_of_sum_mem s := B.eval_pi_map_at_s
  have hφ : ∀ i ∈ S, i ≠ s → φ (cc.coeff_in_W_of_sum_mem i) = B.fin2_decompose.coeff_in_W_of_sum_mem i * B.fin2_decompose.coeff_in_W_of_sum_mem s := by
    intro i hi his
    exact B.eval_pi_map_in_S_not_s i hi his
  have hy : B.fin2_decompose.coeff_in_W_of_sum_mem s ∈ nonZeroDivisors Γ(X₁, B.domain) :=
    covering_nonzero_divisors hV B.fin2_decompose s
  set e0 := blowup_chart_ring_equiv hU hπ hZU hs with he0
  set e : (Γ(X₁, B.domain) ⧸ Ideal.span {B.fin2_decompose.coeff_in_W_of_sum_mem s}) ≃+*
      MvPolynomial ↥(S.erase s)
        (Γ(X, U) ⧸ Ideal.span (cc.coeff_in_W_of_sum_mem '' (S : Set (Fin m)))) :=
    e0.trans (MvPolynomial.mapEquiv (↥(S.erase s)) (Ideal.quotEquivOfEq h_deformation)) with euler_eval_def
  have heC : ∀ a : Γ(X, U), e (Ideal.Quotient.mk (Ideal.span {B.fin2_decompose.coeff_in_W_of_sum_mem s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.coeff_in_W_of_sum_mem '' (S : Set (Fin m)))) a) := by
    intro a
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.fin2_decompose.coeff_in_W_of_sum_mem s}) (φ a))
        = MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
      blowup_chart_equiv_on_constants hU hπ hZU hs a
    show MvPolynomial.map (Ideal.quotEquivOfEq h_deformation).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.fin2_decompose.coeff_in_W_of_sum_mem s}) (φ a)))
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.coeff_in_W_of_sum_mem '' (S : Set (Fin m)))) a)
    rw [h1, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (Ideal.quotEquivOfEq_mk h_deformation a)
  have heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {B.fin2_decompose.coeff_in_W_of_sum_mem s}) (B.fin2_decompose.coeff_in_W_of_sum_mem t.1))
        = MvPolynomial.X t := by
    intro t
    obtain ⟨height_one_spectrum_of_maximal, htS⟩ := Finset.mem_erase.mp t.2
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.fin2_decompose.coeff_in_W_of_sum_mem s}) (B.fin2_decompose.coeff_in_W_of_sum_mem t.1))
        = MvPolynomial.X ⟨t.1, Finset.mem_erase.mpr ⟨height_one_spectrum_of_maximal, htS⟩⟩ :=
      map_i_in_S_neq_s_is_X hU hπ hZU hs t.1 htS height_one_spectrum_of_maximal
    show MvPolynomial.map (Ideal.quotEquivOfEq h_deformation).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.fin2_decompose.coeff_in_W_of_sum_mem s}) (B.fin2_decompose.coeff_in_W_of_sum_mem t.1)))
      = MvPolynomial.X t
    rw [h1]
    exact MvPolynomial.map_X _ _
  have h_min_prime : ∀ Q : Ideal Γ(X₁, B.domain), Q.IsPrime → Q ≤ P → B.fin2_decompose.coeff_in_W_of_sum_mem s ∈ Q → P ≤ Q := by
    intro Q hQ hQP ih_witness
    have := hQ
    obtain ⟨pt, existence_special_eigenvector⟩ := prime_spectrum_surjective_onto_affine_open hV ⟨Q, hQ⟩
    have h_in_support_6 : (pt : X₁) ∈ (ideal_sheaf_data_comap π Z).support := by
      rw [mem_support_iff_ideal_le_prime_ideal_sheaf (ideal_sheaf_data_comap π Z) hV pt, existence_special_eigenvector, h_ideal_mem_4]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ih_witness)
    have hcont : Continuous (hV.fromSpec.base) := hV.fromSpec.base.hom.continuous
    have h_prime_le_2 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ≤ hV.primeIdealOf ⟨ξ, h_intro_var_38⟩ := hQP
    have hmem : hV.primeIdealOf ⟨ξ, h_intro_var_38⟩ ∈
        closure ({(⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))} :
          Set (PrimeSpectrum Γ(X₁, B.domain))) :=
      (PrimeSpectrum.le_iff_mem_closure _ _).mp h_prime_le_2
    have h_x_eq_xi : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, h_intro_var_38⟩) = ξ :=
      hV.fromSpec_primeIdealOf ⟨ξ, h_intro_var_38⟩
    have lin_indep : hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) = (pt : X₁) := by
      rw [← existence_special_eigenvector]
      exact hV.fromSpec_primeIdealOf pt
    have hpre : IsClosed (hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁))) :=
      IsClosed.preimage hcont isClosed_closure
    have h_in_mem : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ∈
        hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁)) := by
      show hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))
        ∈ closure ({(pt : X₁)} : Set X₁)
      rw [lin_indep]
      exact subset_closure rfl
    have pair_in_set := closure_minimal (Set.singleton_subset_iff.mpr h_in_mem) hpre hmem
    have h2 : ξ ∈ closure ({(pt : X₁)} : Set X₁) := by
      have h3 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, h_intro_var_38⟩)
          ∈ closure ({(pt : X₁)} : Set X₁) := pair_in_set
      rwa [h_x_eq_xi] at h3
    have hxx := generic_point_is_unique irreducible_map h_c_subset_support weight_bound_3 hclosed
      hξ h_in_support_6 h2
    have pt_eq_subtype : pt = (⟨ξ, h_intro_var_38⟩ : ↥(B.domain)) := Subtype.ext hxx
    rw [pt_eq_subtype] at existence_special_eigenvector
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal existence_special_eigenvector)
  have h_vanishing_on_support : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ ideal_sheaf_vanishing_set J c := by
    intro x hx _
    rw [ideal_sheaf_vanishing_set_mem]
    exact le_of_eq (add_order_eq_n_2 x hx).symm
  have h_pow_le_j_2 : J.ideal ⟨U, hU⟩ ≤ Ideal.span (cc.coeff_in_W_of_sum_mem '' (S : Set (Fin m))) ^ c := by
    have h := smooth_ideal_power_inclusion_local p hU cc Z S hZU c J h_vanishing_on_support
    rw [h_deformation] at h
    exact h
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Ideal.map φ (J.ideal ⟨U, hU⟩)
      ≤ Ideal.span {B.fin2_decompose.coeff_in_W_of_sum_mem s ^ c} * J'.ideal ⟨B.domain, hV⟩ := by
    have h1 : (J.comap π).ideal ⟨B.domain, hV⟩ = Ideal.map φ (J.ideal ⟨U, hU⟩) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J π ⟨U, hU⟩
        ⟨B.domain, hV⟩ B.domain_le_preimage
    have h2 : ((ideal_sheaf_data_comap π Z) ^ c * J').ideal ⟨B.domain, hV⟩
        = ((ideal_sheaf_data_comap π Z).ideal ⟨B.domain, hV⟩) ^ c * J'.ideal ⟨B.domain, hV⟩ := by
      rw [show ((ideal_sheaf_data_comap π Z) ^ c * J').ideal ⟨B.domain, hV⟩
          = ((ideal_sheaf_data_comap π Z) ^ c).ideal ⟨B.domain, hV⟩ * J'.ideal ⟨B.domain, hV⟩ from rfl,
        AlgebraicGeometry.Scheme.IdealSheafData.ideal_pow]
      rfl
    rw [← h1, ← pred_trace, h2, h_ideal_mem_4, ← Ideal.span_singleton_pow]
  have h_aux_9 := valuation_inequality_with_comap φ cc.coeff_in_W_of_sum_mem B.fin2_decompose.coeff_in_W_of_sum_mem S s hs phi_comp_i_eq_s hφ hy
    e heC heX P h_y_exists_8 h_min_prime c (J.ideal ⟨U, hU⟩) h_pow_le_j_2 (J'.ideal ⟨B.domain, hV⟩) h_j'_le_p map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  have h_comap_prime : (Ideal.comap φ P).IsPrime := Ideal.comap_isPrime φ P
  obtain ⟨nonvanishing_specialization_derivation_wronskian_galois_invarian, h_wronskian_result⟩ :=
    prime_spectrum_surjective_onto_affine_open hU ⟨Ideal.comap φ P, h_comap_prime⟩
  have z_definable : (nonvanishing_specialization_derivation_wronskian_galois_invarian : X) ∈ Z.support := by
    rw [mem_support_iff_ideal_le_prime_ideal_sheaf Z hU nonvanishing_specialization_derivation_wronskian_galois_invarian, h_wronskian_result, h_deformation]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hi
    show cc.coeff_in_W_of_sum_mem i ∈ Ideal.comap φ P
    rw [Ideal.mem_comap]
    by_cases his : i = s
    · subst his
      rw [phi_comp_i_eq_s]
      exact h_y_exists_8
    · rw [hφ i hiS his]
      exact Ideal.mul_mem_left _ _ h_y_exists_8
  have horder : ((c + 1 : ℕ) : ℕ∞) ≤ ideal_sheaf_order J (nonvanishing_specialization_derivation_wronskian_galois_invarian : X) := by
    refine ideal_power_le_order J hU nonvanishing_specialization_derivation_wronskian_galois_invarian (c + 1) ?_
    rw [h_wronskian_result]
    exact h_aux_9
  rw [add_order_eq_n_2 _ z_definable] at horder
  have hcc : c + 1 ≤ c := by exact_mod_cast horder
  omega

end ideal_sheaf_smooth_resolution

end
