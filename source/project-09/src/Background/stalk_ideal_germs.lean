import Mathlib
import Background.etale_jacobian_quotient
import Background.etale_regular_localization
import Background.affine_space_evaluation
import Background.ideal_sheaf_localization_4
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem germ_in_maximal_ideal_iff_prime_ideal {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    X.presheaf.germ U x hx s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      s ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let alg_inst_3 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_is_localization_2 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h := IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal s
  exact h

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem generating_set_from_maximal_ideal_germs (hU : IsAffineOpen U)
    (c : tale_chart_data p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (d : ℕ) (f : Fin d → Γ(X, U)),
      (∀ i, X.presheaf.germ U x hx (f i) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ∧
      (∀ j ∈ J₀, ∃ i, f i = c.mv_polynomial_var_image j) ∧
      Ideal.span (Set.range fun i => X.presheaf.germ U x hx (f i)) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      (d : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) := by
  let stalk_algebra_3 : Algebra (mv_polynomial_fin k m) Γ(X, U) := c.algebra
  have chart_etale_instance : Algebra.Etale (mv_polynomial_fin k m) Γ(X, U) := c.chart_algebra_etale_via_instance hU
  let alg_inst_3 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_is_localization_2 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have halg : ∀ t : Γ(X, U),
      algebraMap Γ(X, U) (X.presheaf.stalk x) t = X.presheaf.germ U x hx t := fun _ => rfl
  have hypothesis_name : ∀ j : Fin m, algebra_map_X_variable k m Γ(X, U) j = c.mv_polynomial_var_image j := by
    intro j
    show c.away_localization_ring_hom (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.mv_polynomial_var_image j
    exact c.eval_ring_hom_X_maps_to_coord j
  have hq : ∀ j ∈ J₀, algebra_map_X_variable k m Γ(X, U) j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    rw [hypothesis_name j]
    exact (germ_in_maximal_ideal_iff_prime_ideal hU x hx (c.mv_polynomial_var_image j)).mp (hJ₀ j hj)
  obtain ⟨d, f, hf1, hf2, degree_bound_result, h_transcendence⟩ :=
    lift_system_of_parameters_from_etale k m Γ(X, U)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal (X.presheaf.stalk x) J₀ hq
  refine ⟨d, f, ?_, ?_, ?_, h_transcendence⟩
  · intro i
    exact (germ_in_maximal_ideal_iff_prime_ideal hU x hx (f i)).mpr (hf1 i)
  · intro j hj
    obtain ⟨i, hi⟩ := hf2 j hj
    exact ⟨i, by rw [hi, hypothesis_name j]⟩
  · simpa only [halg] using degree_bound_result

theorem generating_set_from_prime_ideal_membership (hU : IsAffineOpen U)
    (c : tale_chart_data p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, c.mv_polynomial_var_image j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.mv_polynomial_var_image j) ∧
      is_minimal_primes_system (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨d, f, -, h2, h3, h4⟩ :=
    generating_set_from_maximal_ideal_germs hU c x hx J₀
      (fun j hj => (germ_in_maximal_ideal_iff_prime_ideal hU x hx (c.mv_polynomial_var_image j)).mpr (hJ₀ j hj))
  exact ⟨d, f, h2, h3, h4⟩

theorem generating_set_from_maximal_ideal_germs_v2
    (hU : IsAffineOpen U) (c : tale_chart_data p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.mv_polynomial_var_image j) ∧
      is_minimal_primes_system (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) :=
  generating_set_from_prime_ideal_membership hU c x hx J₀
    (fun j hj => (germ_in_maximal_ideal_iff_prime_ideal hU x hx (c.mv_polynomial_var_image j)).mp (hJ₀ j hj))

theorem stalk_property_exists_on_affine_open (hU : IsAffineOpen U)
    (c : tale_chart_data p U m) (x : X) (hx : x ∈ U) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      is_minimal_primes_system (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨n, f, -, hf⟩ :=
    generating_set_from_prime_ideal_membership hU c x hx ∅ (by simp)
  exact ⟨n, f, hf⟩

end ideal_sheaf_smooth_resolution
