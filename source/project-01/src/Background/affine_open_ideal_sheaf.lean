import Mathlib
import Background.stalk_ideal_germs
import Background.affine_space_evaluation
import Background.ideal_sheaf_localization_4
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

private theorem affine_open_ring_nontrivial (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    Nontrivial Γ(X, U) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  have := hs
  have h1 : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [Subsingleton.elim (1 : Γ(X, U)) 0]
    exact Ideal.zero_mem _
  exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private theorem ideal_le_prime_ideal_on_affine_open (I : X.IdealSheafData)
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (hxI : x ∈ I.support) :
    I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨U, hU⟩) hx).mp hxI
  rw [Scheme.mem_zeroLocus_iff] at h1
  intro f hf
  rw [← germ_in_maximal_ideal_iff_prime_ideal hU x hx f, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact h1 f hf ((X.mem_basicOpen f x hx).mpr hu)

private theorem cochain_map_injective (hU : IsAffineOpen U) (c : tale_chart_data p U m)
    (x : X) (hx : x ∈ U) : Function.Injective c.coeff_in_W_of_sum_mem := by
  let inst : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.chart_algebra_etale_via_instance hU
  have : Nontrivial Γ(X, U) := affine_open_ring_nontrivial hU x hx
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := inferInstance
  have := Module.Flat.isTorsionFree (R := MvPolynomial (ULift.{u} (Fin m)) k) (M := Γ(X, U))
  have algebra_map_injective : Function.Injective
      (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hinj : Function.Injective ⇑c.away_localization_ring_hom := algebra_map_injective
  intro a b hab
  have h1 : (MvPolynomial.X (ULift.up a) : MvPolynomial (ULift.{u} (Fin m)) k)
      = MvPolynomial.X (ULift.up b) := by
    apply hinj
    rw [tale_chart_data.eval_ring_hom_X_maps_to_coord, tale_chart_data.eval_ring_hom_X_maps_to_coord, hab]
  have h2 : (ULift.up a : ULift.{u} (Fin m)) = ULift.up b := MvPolynomial.X_injective h1
  exact congrArg ULift.down h2

theorem card_bound_by_krull_dim_via_prime_ideal (hU : IsAffineOpen U) (c : tale_chart_data p U m)
    (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (left_kernel_of_one_minus_eps : ∀ j ∈ J, c.coeff_in_W_of_sum_mem j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  classical
  obtain ⟨d, f, -, hf2, -, hd⟩ :=
    generating_set_from_maximal_ideal_germs hU c x hx J
      (fun j hj => (germ_in_maximal_ideal_iff_prime_ideal hU x hx (c.coeff_in_W_of_sum_mem j)).mpr (left_kernel_of_one_minus_eps j hj))
  rw [← hd]
  rcases Finset.eq_empty_or_nonempty J with rfl | j_nonzero
  · simp only [Finset.card_empty]
    exact_mod_cast Nat.zero_le d
  · obtain ⟨j₀, sieve_bound⟩ := j_nonzero
    obtain ⟨i₀, -⟩ := hf2 j₀ sieve_bound
    have hch : ∀ j : Fin m, ∃ i : Fin d, j ∈ J → f i = c.coeff_in_W_of_sum_mem j := by
      intro j
      by_cases hj : j ∈ J
      · obtain ⟨i, hi⟩ := hf2 j hj
        exact ⟨i, fun _ => hi⟩
      · exact ⟨i₀, fun h => absurd h hj⟩
    choose g hg using hch
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ a ∈ J, g a ∈ (Finset.univ : Finset (Fin d)) := fun a _ => Finset.mem_univ _
    have h_inj_on : Set.InjOn g (J : Set (Fin m)) := by
      intro a ha b hb hab
      have h1 : c.coeff_in_W_of_sum_mem a = c.coeff_in_W_of_sum_mem b := by
        rw [← hg a (Finset.mem_coe.mp ha), ← hg b (Finset.mem_coe.mp hb), hab]
      exact cochain_map_injective hU c x hx h1
    have hcard : J.card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_card_of_injOn g map_commutes_homogeneous_component_linear_forms_and_integrality_conditions h_inj_on
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact_mod_cast hcard

theorem card_bound_by_krull_dim_via_maximal_ideal (hU : IsAffineOpen U)
    (c : tale_chart_data p U m) (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (left_kernel_of_one_minus_eps : ∀ j ∈ J, X.presheaf.germ U x hx (c.coeff_in_W_of_sum_mem j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) :=
  card_bound_by_krull_dim_via_prime_ideal hU c x hx J
    (fun j hj => (germ_in_maximal_ideal_iff_prime_ideal hU x hx (c.coeff_in_W_of_sum_mem j)).mp (left_kernel_of_one_minus_eps j hj))

theorem cochain_element_in_prime_ideal_via_support
    (hU : IsAffineOpen U) (c : tale_chart_data p U m)
    (j : Fin m) (D : X.IdealSheafData) (hD : ideal_sheaf_data_restrict D U = c.pullback_ideal {j})
    (x : X) (hx : x ∈ U) (hxD : x ∈ D.support) :
    c.coeff_in_W_of_sum_mem j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : D.ideal ⟨U, hU⟩ = Ideal.span (c.coeff_in_W_of_sum_mem '' ((({j} : Finset (Fin m))) : Set (Fin m))) :=
    tale_chart_data.ideal_sheaf_data_span c hU D {j} hD
  have h2 : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    ideal_le_prime_ideal_on_affine_open D hU hx hxD
  refine h2 ?_
  rw [h1]
  exact Ideal.subset_span ⟨j, by simp, rfl⟩

end ideal_sheaf_smooth_resolution
