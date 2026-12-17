import Mathlib
import Background.etale_resolvent_cancellation
import Background.smooth_subscheme_covering
import Background.etale_regular_localization
import Background.affine_space_evaluation
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem affine_open_cover_spans_top {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(X, U))
    (hcov : ∀ x : X, x ∈ U → ∃ t ∈ s, x ∈ X.basicOpen t) :
    Ideal.span s = ⊤ := by
  have h_decomposition_4 : (⨆ f : s, X.basicOpen (f : Γ(X, U))) = U := by
    refine le_antisymm (iSup_le fun f => Scheme.basicOpen_le (X := X) (f : Γ(X, U)))
      (SetLike.le_def.mpr ?_)
    intro x hx
    obtain ⟨t, height_one_spectrum_of_maximal, hxt⟩ := hcov x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨t, height_one_spectrum_of_maximal⟩, hxt⟩
  exact (IsAffineOpen.iSup_basicOpen_eq_self_iff hU).mp h_decomposition_4

private theorem localization_element_in_ideal {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (M : Submonoid R) (hlocal : @IsLocalization R _ M S _ g.toAlgebra)
    (b : Ideal R) (f : R) (hf : g f ∈ Ideal.map g b) :
    ∃ t ∈ M, t * f ∈ b := by
  let _ : Algebra R S := g.toAlgebra
  have : IsLocalization M S := hlocal
  have hf' : algebraMap R S f ∈ Ideal.map (algebraMap R S) b := hf
  obtain ⟨⟨y, m⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)).mp hf'
  rw [← map_mul] at he
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp he
  refine ⟨(c : R) * (m : R), M.mul_mem c.2 m.2, ?_⟩
  have h3 : (c : R) * (m : R) * f = (c : R) * (y : R) := by rw [← hc]; ring
  rw [h3]
  exact b.mul_mem_left _ y.2

private theorem is_unit_of_mem_localization {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (M : Submonoid R) (hlocal : @IsLocalization R _ M S _ g.toAlgebra)
    (t : R) (ht : t ∈ M) : IsUnit (g t) := by
  let _ : Algebra R S := g.toAlgebra
  have : IsLocalization M S := hlocal
  have h1 : IsUnit (algebraMap R S t) := IsLocalization.map_units S (⟨t, ht⟩ : M)
  exact h1

private theorem annihilator_span_top_implies_mem {R : Type*} [CommRing R] (b : Ideal R)
    (f : R) (h : Ideal.span {t : R | t * f ∈ b} = ⊤) : f ∈ b := by
  have hC : ∀ g ∈ Ideal.span {t : R | t * f ∈ b}, g * f ∈ b := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => simp
    | add x y hx hy ihx ihy => simpa [add_mul] using b.add_mem ihx ihy
    | smul a x hx ih => simpa [smul_eq_mul, mul_assoc] using b.mul_mem_left a ih
  have h1 : (1 : R) ∈ Ideal.span {t : R | t * f ∈ b} := by
    rw [h]; exact Submodule.mem_top
  simpa using hC 1 h1

theorem ideal_sheaf_le_iff_pointwise {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I ≤ J ↔ ∀ x : X, stalk_ideal I x ≤ stalk_ideal J x := by
  refine ⟨fun h x => stalk_ideal_monotone h x, fun h => ?_⟩
  rw [Scheme.IdealSheafData.le_def]
  intro U f hf
  have hU : IsAffineOpen U.1 := U.2
  have hlocal : ∀ (x : X) (hx : x ∈ U.1),
      @IsLocalization ↥Γ(X, U.1) _
        (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) _ ((X.presheaf.germ U.1 x hx).hom.toAlgebra) := by
    intro x hx
    exact IsAffineOpen.isLocalization_stalk hU ⟨x, hx⟩
  have h_reg_2 : ∀ (x : X) (hx : x ∈ U.1) (t : Γ(X, U.1)),
      IsUnit ((X.presheaf.germ U.1 x hx).hom t) → x ∈ X.basicOpen t := by
    intro x hx t ht
    exact (Scheme.mem_basicOpen X t x hx).mpr ht
  have key : ∀ (x : X) (hx : x ∈ U.1),
      ∃ t : Γ(X, U.1), t * f ∈ J.ideal U ∧ x ∈ X.basicOpen t := by
    intro x hx
    have h_mem_iff_mul_eq_zero : (X.presheaf.germ U.1 x hx).hom f ∈ stalk_ideal I x := by
      rw [stalk_ideal_eq_germ_image I x U hx]
      exact Ideal.mem_map_of_mem _ hf
    have hmem : (X.presheaf.germ U.1 x hx).hom f ∈
        Ideal.map (X.presheaf.germ U.1 x hx).hom (J.ideal U) := by
      have hh := h x h_mem_iff_mul_eq_zero
      rwa [stalk_ideal_eq_germ_image J x U hx] at hh
    obtain ⟨t, h_tm_bound, htf⟩ := localization_element_in_ideal (X.presheaf.germ U.1 x hx).hom
      (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal.primeCompl (hlocal x hx) (J.ideal U) f hmem
    exact ⟨t, htf, h_reg_2 x hx t (is_unit_of_mem_localization
      (X.presheaf.germ U.1 x hx).hom _ (hlocal x hx) t h_tm_bound)⟩
  have h_deformation : Ideal.span {t : Γ(X, U.1) | t * f ∈ J.ideal U} = ⊤ := by
    refine affine_open_cover_spans_top hU {t : Γ(X, U.1) | t * f ∈ J.ideal U}
      (fun x hx => ?_)
    obtain ⟨t, htf, hxt⟩ := key x hx
    exact ⟨t, htf, hxt⟩
  exact annihilator_span_top_implies_mem (J.ideal U) f h_deformation

theorem support_avoid_open_with_trivial_ideal {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (h : ideal_sheaf_data_restrict Z U = ⊤) (x : X) (hx : x ∈ U) : x ∉ Z.support := by
  intro h_is_integral_17
  obtain ⟨y, hy⟩ : x ∈ Set.range (⇑U.ι) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  have h' : Z.comap U.ι = ⊤ := h
  have h2 := Scheme.IdealSheafData.support_comap Z U.ι
  have h3 : (⇑U.ι) y ∈ Z.support := by
    rw [hy]
    exact h_is_integral_17
  have h4 : y ∈ (Z.comap U.ι).support := by
    rw [h2]
    exact h3
  rw [h', Scheme.IdealSheafData.support_top] at h4
  exact h4

def ideal_sheaf_order_at_irreducible_set {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) : ℕ∞ :=
  ideal_sheaf_order I hC.genericPoint

theorem ideal_sheaf_order_at_irreducible_set_eq_generic {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) :
    ideal_sheaf_order_at_irreducible_set I hC = ideal_sheaf_order I hC.genericPoint := rfl

theorem maximal_irreducible_subset_support_is_closed {X : Scheme.{u}} (D : X.IdealSheafData)
    {C : Set X} (hC : IsIrreducible C) (h_c_subset_support : C ⊆ (D.support : Set X))
    (weight_bound_2 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C) :
    IsClosed C := by
  have hsupp : IsClosed ((D.support : Set X)) := D.support.2
  have hsub : closure C ⊆ (D.support : Set X) := closure_minimal h_c_subset_support hsupp
  have heq : closure C = C := weight_bound_2 (closure C) hC.closure subset_closure hsub
  rw [← heq]
  exact isClosed_closure

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

theorem stalk_ideal_from_affine_cover_generator {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : tale_chart_data p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal {j}) (y : X) (hy : y ∈ V) :
    stalk_ideal D y =
      Ideal.span ({(X.presheaf.germ V y hy).hom (c.mv_polynomial_var_image j)} : Set (X.presheaf.stalk y)) := by
  have h1 : stalk_ideal D y = Ideal.map (X.presheaf.germ V y hy).hom (D.ideal ⟨V, hV⟩) :=
    stalk_ideal_eq_germ_image D y ⟨V, hV⟩ hy
  have h2 : D.ideal ⟨V, hV⟩ = Ideal.span (c.mv_polynomial_var_image '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
    tale_chart_data.ideal_sheaf_data_span c hV D {j} hD
  rw [h1, h2, Ideal.map_span]
  simp

theorem cover_generator_in_prime_ideal_of_support_point {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : tale_chart_data p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal {j}) (y : X) (hy : y ∈ V) (unique_derivation_implies_homogeneous_irreducibility : y ∈ D.support) :
    c.mv_polynomial_var_image j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
  by_contra hcon
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk y)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal := hV.isLocalization_stalk ⟨y, hy⟩
  have hunit : IsUnit ((X.presheaf.germ V y hy).hom (c.mv_polynomial_var_image j)) :=
    IsLocalization.map_units (S := X.presheaf.stalk y)
      (M := (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) ⟨c.mv_polynomial_var_image j, hcon⟩
  refine (mem_support_iff_stalk_ne_top D y).mp unique_derivation_implies_homogeneous_irreducibility ?_
  rw [stalk_ideal_from_affine_cover_generator p hV c j D hD y hy]
  exact Ideal.span_singleton_eq_top.mpr hunit

private theorem is_unit_germ_iff_not_in_prime_ideal {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) (y : Y) (hy : y ∈ W) (f : Γ(Y, W)) :
    IsUnit ((Y.presheaf.germ W y hy).hom f) ↔ f ∉ (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  let _ : Algebra (Γ(Y, W)) (Y.presheaf.stalk y) := (Y.presheaf.germ W y hy).hom.toAlgebra
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) (hW.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hW.isLocalization_stalk ⟨y, hy⟩
  constructor
  · intro hu hmem
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (↥(Y.presheaf.stalk y))
      (hW.primeIdealOf ⟨y, hy⟩).asIdeal f).mp hu hmem
  · intro hmem
    exact IsLocalization.map_units (S := Y.presheaf.stalk y)
      (M := (hW.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) ⟨f, hmem⟩

private theorem specialization_increases_prime_ideal {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) (a b : Y) (ha : a ∈ W) (hb : b ∈ W) (h : a ⤳ b) :
    (hW.primeIdealOf ⟨a, ha⟩).asIdeal ≤ (hW.primeIdealOf ⟨b, hb⟩).asIdeal := by
  intro f hf
  by_contra hcon
  have hb' : b ∈ Y.basicOpen f :=
    (Scheme.mem_basicOpen Y f b hb).mpr ((is_unit_germ_iff_not_in_prime_ideal hW b hb f).mpr hcon)
  have ha' : a ∈ Y.basicOpen f := h.mem_open (Y.basicOpen f).isOpen hb'
  exact ((is_unit_germ_iff_not_in_prime_ideal hW a ha f).mp
    ((Scheme.mem_basicOpen Y f a ha).mp ha')) hf

private theorem stalk_ideal_is_prime_under_field_map {Y : Scheme.{u}} {K : Type u} [Field K]
    {pr : Y ⟶ Spec (CommRingCat.of K)} {W : Y.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (c : tale_chart_data pr W n) (j : Fin n) (y : Y) (hy : y ∈ W)
    (hypothesis_name : c.mv_polynomial_var_image j ∈ (hW.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (Ideal.span ({(Y.presheaf.germ W y hy).hom (c.mv_polynomial_var_image j)} :
      Set (Y.presheaf.stalk y))).IsPrime := by
  let w_algebra_inst : Algebra (MvPolynomial (ULift.{u} (Fin n)) K) (Γ(Y, W)) := c.algebra
  have chart_etale_instance : Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) K) (Γ(Y, W)) :=
    c.chart_algebra_etale_via_instance hW
  let stalk_algebra_3 : Algebra (Γ(Y, W)) (Y.presheaf.stalk y) :=
    (Y.presheaf.germ W y hy).hom.toAlgebra
  have prime_ideal : ((hW.primeIdealOf ⟨y, hy⟩).asIdeal).IsPrime :=
    (hW.primeIdealOf ⟨y, hy⟩).isPrime
  have h_is_localization_2 : IsLocalization.AtPrime (Y.presheaf.stalk y)
      (hW.primeIdealOf ⟨y, hy⟩).asIdeal := hW.isLocalization_stalk ⟨y, hy⟩
  have alg_map_x_var_eq : algebra_map_X_variable K n (Γ(Y, W)) j = c.mv_polynomial_var_image j := by
    rw [algebra_map_X_variable_unfold]
    exact tale_chart_data.eval_ring_hom_X_maps_to_coord c j
  have h := etale_localization_resolvent_prime_ideal K n (Γ(Y, W))
    ((hW.primeIdealOf ⟨y, hy⟩).asIdeal) (Y.presheaf.stalk y) j
    (by rw [alg_map_x_var_eq]; exact hypothesis_name)
  rw [alg_map_x_var_eq] at h
  exact h

theorem prime_ideal_eq_comap_stalk_ideal {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : tale_chart_data p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal {j}) (x η : X) (hx : x ∈ V) (hη : η ∈ V)
    (hspec : η ⤳ x) (h_theta_bound_10 : η ∈ D.support)
    (exists_orthogonal_nilpotent_element : ∀ P : Ideal Γ(X, V), P.IsPrime → c.mv_polynomial_var_image j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal) :
    (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V x hx).hom
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} :
          Set (X.presheaf.stalk x))) := by
  have tensor_lsmul_in_ideal : c.mv_polynomial_var_image j ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
    cover_generator_in_prime_ideal_of_support_point p hV c j D hD η hη h_theta_bound_10
  have h_prime_le_3 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    specialization_increases_prime_ideal hV η x hη hx hspec
  have homogeneous_submodule_as_span : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} :
      Set (X.presheaf.stalk x))).IsPrime :=
    stalk_ideal_is_prime_under_field_map hV c j x hx (h_prime_le_3 tensor_lsmul_in_ideal)
  have hPprime : (Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} :
        Set (X.presheaf.stalk x)))).IsPrime := inferInstance
  have htP : c.mv_polynomial_var_image j ∈ Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} :
        Set (X.presheaf.stalk x))) := by
    rw [Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _
  have h_ideal_map_6 : Ideal.map (X.presheaf.germ V x hx).hom
      (Ideal.span ({c.mv_polynomial_var_image j} : Set Γ(X, V)))
      = Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} :
        Set (X.presheaf.stalk x)) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hloc : @IsLocalization ↥Γ(X, V) _ (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      ↥(X.presheaf.stalk x) _ ((X.presheaf.germ V x hx).hom.toAlgebra) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have h_subset_span : Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} :
        Set (X.presheaf.stalk x)))
      ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro a ha
    rw [Ideal.mem_comap, ← h_ideal_map_6] at ha
    obtain ⟨s, hs, hsa⟩ := localization_element_in_ideal (X.presheaf.germ V x hx).hom
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl hloc
      (Ideal.span ({c.mv_polynomial_var_image j} : Set Γ(X, V))) a ha
    have hs' : s ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hs
    have hsq : s ∉ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := fun hcon => hs' (h_prime_le_3 hcon)
    have hle : Ideal.span ({c.mv_polynomial_var_image j} : Set Γ(X, V)) ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr tensor_lsmul_in_ideal
    exact ((hV.primeIdealOf ⟨η, hη⟩).isPrime.mem_or_mem (hle hsa)).resolve_left hsq
  exact (exists_orthogonal_nilpotent_element _ hPprime htP h_subset_span).symm

theorem stalk_ideal_eq_maximal_ideal {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : tale_chart_data p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal {j}) (x η : X) (_hx : x ∈ V) (hη : η ∈ V)
    (h_inductive_prop : η ⤳ x) (h_theta_bound_10 : η ∈ D.support)
    (exists_orthogonal_nilpotent_element : ∀ P : Ideal Γ(X, V), P.IsPrime → c.mv_polynomial_var_image j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal) :
    stalk_ideal D η = IsLocalRing.maximalIdeal (X.presheaf.stalk η) := by
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk η) :=
    (X.presheaf.germ V η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk η)
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal := hV.isLocalization_stalk ⟨η, hη⟩
  have halg : (algebraMap (Γ(X, V)) (X.presheaf.stalk η)) = (X.presheaf.germ V η hη).hom := rfl
  have homogeneous_submodule_as_span : stalk_ideal D η =
      Ideal.span ({(X.presheaf.germ V η hη).hom (c.mv_polynomial_var_image j)} : Set (X.presheaf.stalk η)) :=
    stalk_ideal_from_affine_cover_generator p hV c j D hD η hη
  have pair_eq_p : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V η hη).hom
        (Ideal.span ({(X.presheaf.germ V η hη).hom (c.mv_polynomial_var_image j)} :
          Set (X.presheaf.stalk η))) :=
    prime_ideal_eq_comap_stalk_ideal p hV c j D hD η η hη hη specializes_rfl h_theta_bound_10 exists_orthogonal_nilpotent_element
  have kernel_nonzero : stalk_ideal D η ≠ ⊤ := (mem_support_iff_stalk_ne_top D η).mp h_theta_bound_10
  have hsub : Ideal.comap (X.presheaf.germ V η hη).hom
      (IsLocalRing.maximalIdeal (X.presheaf.stalk η)) ≤
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro a ha
    by_contra hcon
    have hunit : IsUnit ((X.presheaf.germ V η hη).hom a) :=
      IsLocalization.map_units (S := X.presheaf.stalk η)
        (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl) ⟨a, hcon⟩
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    exact ha hunit
  have h1 : Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
      (Ideal.comap (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η)))
      = IsLocalRing.maximalIdeal (X.presheaf.stalk η) :=
    IsLocalization.map_under (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk η) _
  refine le_antisymm (IsLocalRing.le_maximalIdeal kernel_nonzero) ?_
  rw [homogeneous_submodule_as_span, ← h1, Ideal.map_le_iff_le_comap, halg]
  exact le_trans hsub (le_of_eq pair_eq_p)

private theorem prime_powers_divisibility {A : Type*} [CommRing A] (τ : A)
    (hprime : (Ideal.span ({τ} : Set A)).IsPrime) (hnzd : τ ∈ nonZeroDivisors A) (a : ℕ) :
    ∀ s f : A, s ∉ Ideal.span ({τ} : Set A) →
      s * f ∈ Ideal.span ({τ ^ a} : Set A) → f ∈ Ideal.span ({τ ^ a} : Set A) := by
  induction a with
  | zero =>
      intro s f _ _
      rw [pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
  | succ b ih =>
      intro s f hs approximation_bound_transfer
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp approximation_bound_transfer
      have mem_span_singleton_2 : s * f ∈ Ideal.span ({τ} : Set A) := by
        refine Ideal.mem_span_singleton.mpr ⟨τ ^ b * d, ?_⟩
        rw [hd]
        ring
      have hf1 : f ∈ Ideal.span ({τ} : Set A) := (hprime.mem_or_mem mem_span_singleton_2).resolve_left hs
      obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton.mp hf1
      have left_cancellation_x : (s * f' - τ ^ b * d) * τ = 0 := by
        have h2 : (s * f' - τ ^ b * d) * τ = s * (τ * f') - τ ^ (b + 1) * d := by ring
        rw [h2, hd, sub_self]
      have hsf' : s * f' = τ ^ b * d :=
        eq_of_sub_eq_zero ((mem_nonZeroDivisors_iff.mp hnzd).2 _ left_cancellation_x)
      have hf' : f' ∈ Ideal.span ({τ ^ b} : Set A) :=
        ih s f' hs (Ideal.mem_span_singleton.mpr ⟨d, hsf'⟩)
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hf'
      refine Ideal.mem_span_singleton.mpr ⟨e, ?_⟩
      rw [he]
      ring

theorem ideal_sheaf_order_bound_stalk_power {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : tale_chart_data p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal {j}) (x η : X) (hx : x ∈ V) (hη : η ∈ V)
    (hspec : η ⤳ x) (h_theta_bound_10 : η ∈ D.support)
    (exists_orthogonal_nilpotent_element : ∀ P : Ideal Γ(X, V), P.IsPrime → c.mv_polynomial_var_image j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal)
    (I : X.IdealSheafData) (a : ℕ) (ha : (a : ℕ∞) ≤ ideal_sheaf_order I η) :
    stalk_ideal I x ≤ stalk_ideal D x ^ a := by
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk η) := (X.presheaf.germ V η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk η) (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
    hV.isLocalization_stalk ⟨η, hη⟩
  have algebra_map_eq_germ : (algebraMap (Γ(X, V)) (X.presheaf.stalk η)) = (X.presheaf.germ V η hη).hom := rfl
  have h_prime_ideal_eq : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V x hx).hom
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} : Set (X.presheaf.stalk x))) :=
    prime_ideal_eq_comap_stalk_ideal p hV c j D hD x η hx hη hspec h_theta_bound_10 exists_orthogonal_nilpotent_element
  have h_prime_le_3 : ∀ z : Γ(X, V), (X.presheaf.germ V x hx).hom z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} : Set (X.presheaf.stalk x)) →
      z ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro z hz
    rw [h_prime_ideal_eq]
    exact hz
  have h_ideal_span : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} :
      Set (X.presheaf.stalk x))) ≠ ⊤ := by
    intro hcon
    have h1 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal = ⊤ := by
      rw [h_prime_ideal_eq, hcon, Ideal.comap_top]
    exact (hV.primeIdealOf ⟨η, hη⟩).isPrime.ne_top h1
  have hqp : (hV.primeIdealOf ⟨η, hη⟩).asIdeal ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro r hr
    by_contra hcon
    have hunit : IsUnit ((X.presheaf.germ V x hx).hom r) :=
      IsLocalization.map_units (S := X.presheaf.stalk x)
        (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) ⟨r, hcon⟩
    have h_germ_hom_mem : (X.presheaf.germ V x hx).hom r ∈
        Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} : Set (X.presheaf.stalk x)) := by
      rw [h_prime_ideal_eq] at hr
      exact hr
    exact h_ideal_span (Ideal.eq_top_of_isUnit_mem _ h_germ_hom_mem hunit)
  have hdisj : Disjoint ((hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl : Set (Γ(X, V)))
      ((hV.primeIdealOf ⟨η, hη⟩).asIdeal : Set (Γ(X, V))) := by
    rw [Set.disjoint_left]
    intro r hr hr'
    have hr1 : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hr
    exact hr1 (hqp hr')
  have prime_ideal_eq : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (algebraMap (Γ(X, V)) (X.presheaf.stalk x))
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} : Set (X.presheaf.stalk x))) :=
    h_prime_ideal_eq
  have h_map_maximal_ideal : Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk x))
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} : Set (X.presheaf.stalk x)) := by
    rw [prime_ideal_eq]
    exact IsLocalization.map_under (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x) _
  have hprime : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} :
      Set (X.presheaf.stalk x))).IsPrime := by
    rw [← h_map_maximal_ideal]
    exact IsLocalization.isPrime_of_isPrime_disjoint
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x)
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal (hV.primeIdealOf ⟨η, hη⟩).isPrime hdisj
  have hnzd : (X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j) ∈
      nonZeroDivisors (X.presheaf.stalk x) :=
    IsLocalization.nonZeroDivisors_le_comap (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) (covering_nonzero_divisors hV c j)
  have rep_zero_witness : stalk_ideal D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} : Set (X.presheaf.stalk x)) :=
    stalk_ideal_from_affine_cover_generator p hV c j D hD x hx
  have h_val_lt_one_17 : stalk_ideal D η =
      Ideal.span ({(X.presheaf.germ V η hη).hom (c.mv_polynomial_var_image j)} : Set (X.presheaf.stalk η)) :=
    stalk_ideal_from_affine_cover_generator p hV c j D hD η hη
  have stalk_ideal_eq_max : stalk_ideal D η = IsLocalRing.maximalIdeal (X.presheaf.stalk η) :=
    stalk_ideal_eq_maximal_ideal p hV c j D hD x η hx hη hspec h_theta_bound_10 exists_orthogonal_nilpotent_element
  have stalk_ideal_bound : stalk_ideal I η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a :=
    (le_ideal_sheaf_order_iff_pow_le_stalk I η a).mp ha
  have h_max_ideal_pow_eq : IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a =
      Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (Ideal.span ({c.mv_polynomial_var_image j ^ a} : Set (Γ(X, V)))) := by
    rw [← stalk_ideal_eq_max, h_val_lt_one_17, Ideal.span_singleton_pow, Ideal.map_span, algebra_map_eq_germ]
    simp [Set.image_singleton, map_pow]
  rw [rep_zero_witness, Ideal.span_singleton_pow, stalk_ideal_eq_germ_image I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  intro g hg
  rw [Ideal.mem_comap]
  have h_remainder_15 : (X.presheaf.germ V η hη).hom g ∈ stalk_ideal I η :=
    germ_of_section_in_stalk_ideal I η ⟨V, hV⟩ hη hg
  have reduce_polynomial_identity_to_S : (X.presheaf.germ V η hη).hom g ∈
      Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (Ideal.span ({c.mv_polynomial_var_image j ^ a} : Set (Γ(X, V)))) := by
    rw [← h_max_ideal_pow_eq]
    exact stalk_ideal_bound h_remainder_15
  obtain ⟨w, hw⟩ := (IsLocalization.mem_map_algebraMap_iff
    (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl) (S := X.presheaf.stalk η)).mp reduce_polynomial_identity_to_S
  have hw' : algebraMap (Γ(X, V)) (X.presheaf.stalk η) (g * (w.2 : Γ(X, V))) =
      algebraMap (Γ(X, V)) (X.presheaf.stalk η) ((w.1 : Γ(X, V))) := by
    rw [map_mul]
    exact hw
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists
    (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl)
    (S := X.presheaf.stalk η)).mp hw'
  have cc_mul_w2_in : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) ∈
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl := Submonoid.mul_mem _ cc.2 w.2.2
  have h_valuation_bounds : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) * g ∈
      Ideal.span ({c.mv_polynomial_var_image j ^ a} : Set (Γ(X, V))) := by
    have heq : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) * g = (cc : Γ(X, V)) * (w.1 : Γ(X, V)) := by
      rw [← hcc]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ w.1.2
  have finite_place_cond_2 : (X.presheaf.germ V x hx).hom ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) ∉
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j)} : Set (X.presheaf.stalk x)) := by
    intro hcon
    exact cc_mul_w2_in (h_prime_le_3 _ hcon)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp h_valuation_bounds
  have hA : (X.presheaf.germ V x hx).hom ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) *
      (X.presheaf.germ V x hx).hom g ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j) ^ a} : Set (X.presheaf.stalk x)) := by
    refine Ideal.mem_span_singleton.mpr ⟨(X.presheaf.germ V x hx).hom d, ?_⟩
    rw [← map_mul, hd, map_mul, map_pow]
  exact prime_powers_divisibility _ hprime hnzd a _ _ finite_place_cond_2 hA

private theorem specialization_from_ideal_inclusion {Y : Scheme.{u}} {V : Y.Opens}
    (hV : IsAffineOpen V) (a b : Y) (ha : a ∈ V) (hb : b ∈ V)
    (h : (hV.primeIdealOf ⟨a, ha⟩).asIdeal ≤ (hV.primeIdealOf ⟨b, hb⟩).asIdeal) : a ⤳ b := by
  rw [specializes_iff_mem_closure, mem_closure_iff]
  intro W h_witness_98 h_presheaf_map_2
  have b_in_opens : b ∈ (⟨W, h_witness_98⟩ : Y.Opens) := h_presheaf_map_2
  obtain ⟨f, h_orthogonal_6, hbf⟩ :=
    hV.exists_basicOpen_le (⟨b, b_in_opens⟩ : ↥(⟨W, h_witness_98⟩ : Y.Opens)) hb
  have hfb : f ∉ (hV.primeIdealOf ⟨b, hb⟩).asIdeal :=
    (is_unit_germ_iff_not_in_prime_ideal hV b hb f).mp ((Scheme.mem_basicOpen Y f b hb).mp hbf)
  have bilinear_form_add_left_pointwise_product_bilinear_shift : f ∉ (hV.primeIdealOf ⟨a, ha⟩).asIdeal := fun hcon => hfb (h hcon)
  have haf : a ∈ Y.basicOpen f :=
    (Scheme.mem_basicOpen Y f a ha).mpr ((is_unit_germ_iff_not_in_prime_ideal hV a ha f).mpr bilinear_form_add_left_pointwise_product_bilinear_shift)
  exact ⟨a, SetLike.le_def.mp h_orthogonal_6 haf, rfl⟩

private theorem prime_ideal_realized_by_point {Y : Scheme.{u}} {V : Y.Opens} (hV : IsAffineOpen V)
    (P : Ideal Γ(Y, V)) (hP : P.IsPrime) :
    ∃ (ξ : Y) (hξ : ξ ∈ V), (hV.primeIdealOf ⟨ξ, hξ⟩).asIdeal = P := by
  have hsub : Set.range hV.fromSpec.base ⊆ (V : Set Y) := hV.range_fromSpec.subset
  have hmem : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)) ∈ V :=
    hsub (Set.mem_range_self _)
  refine ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem, ?_⟩
  have h1 : hV.fromSpec.base (hV.primeIdealOf
      ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem⟩) =
      hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)) :=
    hV.fromSpec_primeIdealOf ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem⟩
  exact congrArg PrimeSpectrum.asIdeal (hV.fromSpec.isOpenEmbedding.injective h1)

theorem local_structure_at_generic_point (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
      ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ j : Fin n, ideal_sheaf_data_restrict D U = c.pullback_ideal {j})
    {C : Set X} (hC : IsIrreducible C) (h_c_subset_support : C ⊆ (D.support : Set X))
    (weight_bound_2 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (hη : hC.genericPoint ∈ V) (n : ℕ)
      (c : tale_chart_data p V n) (j : Fin n),
      ideal_sheaf_data_restrict D V = c.pullback_ideal {j} ∧ hC.genericPoint ⤳ x ∧
        hC.genericPoint ∈ D.support ∧
        ∀ P : Ideal Γ(X, V), P.IsPrime → c.mv_polynomial_var_image j ∈ P →
          P ≤ (hV.primeIdealOf ⟨hC.genericPoint, hη⟩).asIdeal →
          P = (hV.primeIdealOf ⟨hC.genericPoint, hη⟩).asIdeal := by
  have h_max_is_closed : IsClosed C := maximal_irreducible_subset_support_is_closed D hC h_c_subset_support weight_bound_2
  have h_c0 : closure ({hC.genericPoint} : Set X) = closure C :=
    (QuasiSober.sober hC.closure isClosed_closure).choose_spec
  have hgen : closure ({hC.genericPoint} : Set X) = C := by
    rw [h_c0]
    exact h_max_is_closed.closure_eq
  have generic_pt_in_c : hC.genericPoint ∈ C := by
    have h1 : hC.genericPoint ∈ closure ({hC.genericPoint} : Set X) := subset_closure rfl
    rwa [hgen] at h1
  have hspec : hC.genericPoint ⤳ x := by
    have h1 : x ∈ closure ({hC.genericPoint} : Set X) := by
      rw [hgen]
      exact hx
    exact specializes_iff_mem_closure.mpr h1
  obtain ⟨U, hxU, n, c, p_j_eq_two_false⟩ := hloc x
  have in_ideal_support : x ∈ D.support := h_c_subset_support hx
  have kernel_nonzero : ¬ (ideal_sheaf_data_restrict D U = ⊤) := fun htop =>
    support_avoid_open_with_trivial_ideal D U htop x hxU in_ideal_support
  obtain ⟨j, h_mul_le_12⟩ := p_j_eq_two_false.resolve_left kernel_nonzero
  obtain ⟨W, hxW, hW⟩ := Scheme.exists_affine_open_containing_point_basic x
  obtain ⟨f, hfU, hxf⟩ := hW.exists_basicOpen_le (⟨x, hxU⟩ : ↥U) hxW
  have h_affine_open_4 : IsAffineOpen (X.basicOpen f) := hW.basicOpen f
  have hVU : X.basicOpen f ≤ U := hfU
  have hxV : x ∈ X.basicOpen f := hxf
  have h_eta_in_v : hC.genericPoint ∈ X.basicOpen f := hspec.mem_open (X.basicOpen f).isOpen hxV
  have h_ideal_restrict_eq : ideal_sheaf_data_restrict D (X.basicOpen f) = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {j} :=
    section_restriction_compat hVU c D {j} h_mul_le_12
  refine ⟨X.basicOpen f, h_affine_open_4, hxV, h_eta_in_v, n, c.restrict_embedding_to_smaller_subalgebra hVU, j, h_ideal_restrict_eq, hspec, h_c_subset_support generic_pt_in_c, ?_⟩
  intro P hP hypothesis_name h_subset_span
  obtain ⟨ξ, h_intro_var_31, prime_ideal_point⟩ := prime_ideal_realized_by_point h_affine_open_4 P hP
  have h_in_support : ξ ∈ D.support := by
    rw [mem_support_iff_stalk_ne_top,
      stalk_ideal_from_affine_cover_generator p h_affine_open_4 (c.restrict_embedding_to_smaller_subalgebra hVU) j D h_ideal_restrict_eq ξ h_intro_var_31]
    intro htop
    have hu := Ideal.span_singleton_eq_top.mp htop
    have hnot :=
      (is_unit_germ_iff_not_in_prime_ideal h_affine_open_4 ξ h_intro_var_31 ((c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image j)).mp hu
    rw [prime_ideal_point] at hnot
    exact hnot hypothesis_name
  have tree_last_prop : ξ ⤳ hC.genericPoint :=
    specialization_from_ideal_inclusion h_affine_open_4 ξ hC.genericPoint h_intro_var_31 h_eta_in_v
      (by rw [prime_ideal_point]; exact h_subset_span)
  have h_closure_subset_support : closure ({ξ} : Set X) ⊆ (D.support : Set X) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_in_support) D.support.2
  have c_subset_closure_3 : C ⊆ closure ({ξ} : Set X) := by
    have h1 : closure ({hC.genericPoint} : Set X) ⊆ closure ({ξ} : Set X) :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp tree_last_prop))
        isClosed_closure
    rwa [hgen] at h1
  have q_exists : closure ({ξ} : Set X) = C :=
    weight_bound_2 _ isIrreducible_singleton.closure c_subset_closure_3 h_closure_subset_support
  have h_mem_closure_3 : ξ ∈ C := by
    have h1 : ξ ∈ closure ({ξ} : Set X) := subset_closure rfl
    rwa [q_exists] at h1
  have h_generic_point : hC.genericPoint ⤳ ξ := by
    have h1 : ξ ∈ closure ({hC.genericPoint} : Set X) := by
      rw [hgen]
      exact h_mem_closure_3
    exact specializes_iff_mem_closure.mpr h1
  have h_card_sum_2 : (h_affine_open_4.primeIdealOf ⟨hC.genericPoint, h_eta_in_v⟩).asIdeal ≤ P := by
    rw [← prime_ideal_point]
    exact specialization_increases_prime_ideal h_affine_open_4 hC.genericPoint ξ h_eta_in_v h_intro_var_31 h_generic_point
  exact le_antisymm h_subset_span h_card_sum_2

theorem ideal_sheaf_order_bound (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
      ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ j : Fin n, ideal_sheaf_data_restrict D U = c.pullback_ideal {j})
    {C : Set X} (hC : IsIrreducible C) (h_c_subset_support : C ⊆ (D.support : Set X))
    (weight_bound_2 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (I : X.IdealSheafData) (a : ℕ) (ha : (a : ℕ∞) ≤ ideal_sheaf_order I hC.genericPoint)
    (x : X) (hx : x ∈ C) :
    stalk_ideal I x ≤ stalk_ideal D x ^ a := by
  obtain ⟨V, hV, hxV, h_eta_in_v, n, c, j, hD, hspec, h_theta_bound_10, exists_orthogonal_nilpotent_element⟩ :=
    local_structure_at_generic_point p D hloc hC h_c_subset_support weight_bound_2 x hx
  exact ideal_sheaf_order_bound_stalk_power p hV c j D hD x hC.genericPoint hxV h_eta_in_v hspec
    h_theta_bound_10 exists_orthogonal_nilpotent_element I a ha

theorem order_at_generic_point_is_maximal_ideal (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
      ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ j : Fin n, ideal_sheaf_data_restrict D U = c.pullback_ideal {j})
    {C : Set X} (hC : IsIrreducible C) (h_c_subset_support : C ⊆ (D.support : Set X))
    (weight_bound_2 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C) :
    stalk_ideal D hC.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.genericPoint) := by
  obtain ⟨x, hx⟩ := hC.1
  obtain ⟨V, hV, hxV, h_eta_in_v, n, c, j, hD, hspec, h_theta_bound_10, exists_orthogonal_nilpotent_element⟩ :=
    local_structure_at_generic_point p D hloc hC h_c_subset_support weight_bound_2 x hx
  exact stalk_ideal_eq_maximal_ideal p hV c j D hD x hC.genericPoint hxV h_eta_in_v hspec
    h_theta_bound_10 exists_orthogonal_nilpotent_element

theorem order_not_bounded_by_power (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
      ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ j : Fin n, ideal_sheaf_data_restrict D U = c.pullback_ideal {j})
    {C : Set X} (hC : IsIrreducible C) (h_c_subset_support : C ⊆ (D.support : Set X))
    (weight_bound_2 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (I : X.IdealSheafData) (a : ℕ) (ha : ideal_sheaf_order I hC.genericPoint = (a : ℕ∞)) :
    ¬ stalk_ideal I hC.genericPoint ≤ stalk_ideal D hC.genericPoint ^ (a + 1) := by
  intro hcon
  rw [order_at_generic_point_is_maximal_ideal p D hloc hC h_c_subset_support weight_bound_2] at hcon
  have h : ((a + 1 : ℕ) : ℕ∞) ≤ ideal_sheaf_order I hC.genericPoint :=
    (le_ideal_sheaf_order_iff_pow_le_stalk I hC.genericPoint (a + 1)).mpr hcon
  rw [ha] at h
  have h2 : (a : ℕ∞) < ((a + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self a
  exact absurd h (not_le.mpr h2)

end ideal_sheaf_smooth_resolution
