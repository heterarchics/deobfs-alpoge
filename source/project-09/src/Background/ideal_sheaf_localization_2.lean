import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.etale_pullback_scheme
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.ideal_sheaf_localization_4
import Background.differential_ideal_closure
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.stalk_ideal_transform
import Background.ideal_sheaf_jacobian_2
import Background.truncated_taylor_sum
import Background.truncated_exp_approximation
import Background.ideal_sheaf_pullback
import Background.noetherian_affine_morphisms
import Background.ideal_sheaf_power_iteration

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem localization_ideal_containment_ideal_sheaf_smooth_resolution {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) (hM : IsLocalization M S) (A B : Ideal R)
    (hA : Submodule.FG A)
    (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B) :
    ∃ u : R, u ∈ M ∧ ∀ a ∈ A, u * a ∈ B := by
  classical
  have := hM
  obtain ⟨G, hG⟩ := hA
  have key : ∀ a : R, ∃ u : R, u ∈ M ∧ (a ∈ A → u * a ∈ B) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
        hAB (Ideal.mem_map_of_mem _ ha)
      rw [IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)] at h1
      obtain ⟨⟨b, s⟩, q_exists⟩ := h1
      rw [← map_mul] at q_exists
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp q_exists
      refine ⟨(c : R) * (s : R), M.mul_mem c.2 s.2, fun _ => ?_⟩
      have h_nondeg_jacobian_lift : (c : R) * (s : R) * a = (c : R) * (b : R) := by linear_combination hc
      rw [h_nondeg_jacobian_lift]
      exact Ideal.mul_mem_left B _ b.2
    · exact ⟨1, M.one_mem, fun hmem => absurd hmem ha⟩
  choose u h_u_in_m huB using key
  refine ⟨∏ g ∈ G, u g, (Submonoid.prod_mem M fun g _ => h_u_in_m g), ?_⟩
  intro a ha
  rw [← hG] at ha
  induction ha using Submodule.span_induction with
  | mem z hz =>
      have witness_exists_4 : z ∈ G := Finset.mem_coe.mp hz
      have h_z_in_analytic : z ∈ A := by rw [← hG]; exact Submodule.subset_span hz
      rw [← Finset.mul_prod_erase G u witness_exists_4]
      have hasFDeriv_re_of_hasDerivAt : u z * (∏ g ∈ G.erase z, u g) * z
          = (∏ g ∈ G.erase z, u g) * (u z * z) := by ring
      rw [hasFDeriv_re_of_hasDerivAt]
      exact Ideal.mul_mem_left B _ (huB z h_z_in_analytic)
  | zero => rw [mul_zero]; exact B.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact B.add_mem hy hz
  | smul c y _ hy =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left B c hy

private theorem unit_multiple_ideal_containment {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (w : R) (hw : IsUnit (φ w)) (A B : Ideal R)
    (hAB : ∀ a ∈ A, w * a ∈ B) :
    Ideal.map φ A ≤ Ideal.map φ B := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  obtain ⟨t, ht⟩ := hw.exists_right_inv
  have h1 : φ (w * a) ∈ Ideal.map φ B := Ideal.mem_map_of_mem φ (hAB a ha)
  have h4 : t * φ (w * a) ∈ Ideal.map φ B := Ideal.mul_mem_left _ _ h1
  rw [map_mul, ← mul_assoc, mul_comm t (φ w), ht, one_mul] at h4
  exact Ideal.mem_comap.mpr h4

theorem ideal_sheaf_local_agreement {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : stalk_ideal I x = stalk_ideal J x) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ y : X, y ∈ W → stalk_ideal I y = stalk_ideal J y := by
  obtain ⟨U, hxU, hU⟩ := Scheme.exists_affine_open_containing_point_basic x
  have h_affine_open_5 : IsAffineOpen U := hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let stalk_algebra_3 : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have halg : (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) = (X.presheaf.germ U x hxU).hom := rfl
  have hloc : IsLocalization (h_affine_open_5.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      ↑(X.presheaf.stalk x) := h_affine_open_5.isLocalization_stalk ⟨x, hxU⟩
  have ideal_map_stalk : Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (I.ideal ⟨U, hU⟩)
      = Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (J.ideal ⟨U, hU⟩) := by
    have h1 := stalk_ideal_eq_germ_image I x ⟨U, hU⟩ hxU
    have h2 := stalk_ideal_eq_germ_image J x ⟨U, hU⟩ hxU
    rw [h1, h2] at h
    rw [halg]
    exact h
  obtain ⟨u₁, h_u_mem_2, hu₁⟩ := localization_ideal_containment_ideal_sheaf_smooth_resolution _ hloc (I.ideal ⟨U, hU⟩)
    (J.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq ideal_map_stalk)
  obtain ⟨sum_problem_instance_parameters, h_containment_2, hu₂⟩ := localization_ideal_containment_ideal_sheaf_smooth_resolution _ hloc (J.ideal ⟨U, hU⟩)
    (I.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq ideal_map_stalk.symm)
  have hmb : ∀ (z : ↥X) (hz : z ∈ U),
      z ∈ X.basicOpen (u₁ * sum_problem_instance_parameters) ↔ IsUnit ((X.presheaf.germ U z hz).hom (u₁ * sum_problem_instance_parameters)) := by
    intro z hz
    exact X.mem_basicOpen (u₁ * sum_problem_instance_parameters) z hz
  have germ_hom_is_unit : IsUnit ((X.presheaf.germ U x hxU).hom (u₁ * sum_problem_instance_parameters)) := by
    have hmem : u₁ * sum_problem_instance_parameters ∈ (h_affine_open_5.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl :=
      Submonoid.mul_mem _ h_u_mem_2 h_containment_2
    have house_one_le_one_house_function_and_theta_polynomials := IsLocalization.map_units
      (M := (h_affine_open_5.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
      (S := ↑(X.presheaf.stalk x)) ⟨u₁ * sum_problem_instance_parameters, hmem⟩
    rw [halg] at house_one_le_one_house_function_and_theta_polynomials
    exact house_one_le_one_house_function_and_theta_polynomials
  refine ⟨X.basicOpen (u₁ * sum_problem_instance_parameters), (hmb x hxU).mpr germ_hom_is_unit, ?_⟩
  intro y hy
  have hyU : y ∈ U := X.basicOpen_le (u₁ * sum_problem_instance_parameters) hy
  have h_germ_is_unit : IsUnit ((X.presheaf.germ U y hyU).hom (u₁ * sum_problem_instance_parameters)) := (hmb y hyU).mp hy
  have hv1 : ∀ a ∈ I.ideal ⟨U, hU⟩, u₁ * sum_problem_instance_parameters * a ∈ J.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * sum_problem_instance_parameters * a = sum_problem_instance_parameters * (u₁ * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₁ a ha)
  have global_presentation_existence_conjecture_trivial : ∀ a ∈ J.ideal ⟨U, hU⟩, u₁ * sum_problem_instance_parameters * a ∈ I.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * sum_problem_instance_parameters * a = u₁ * (sum_problem_instance_parameters * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₂ a ha)
  rw [stalk_ideal_eq_germ_image I y ⟨U, hU⟩ hyU, stalk_ideal_eq_germ_image J y ⟨U, hU⟩ hyU]
  exact le_antisymm
    (unit_multiple_ideal_containment (X.presheaf.germ U y hyU).hom (u₁ * sum_problem_instance_parameters) h_germ_is_unit _ _ hv1)
    (unit_multiple_ideal_containment (X.presheaf.germ U y hyU).hom (u₁ * sum_problem_instance_parameters) h_germ_is_unit _ _ global_presentation_existence_conjecture_trivial)

private theorem prime_compl_excludes_prime {R : Type*} [CommRing R] {m : Ideal R} [m.IsPrime]
    {x : R} (hx : x ∈ m.primeCompl) : x ∉ m := hx

private theorem localization_ideal_element_wise {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] (m : Ideal R) [hmp : m.IsPrime] [IsLocalization m.primeCompl S]
    {A B : Ideal R} (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B)
    {a : R} (ha : a ∈ A) : ∃ t : R, t ∉ m ∧ t * a ∈ B := by
  have hmem : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
    hAB (Ideal.mem_map_of_mem _ ha)
  obtain ⟨⟨b, s⟩, hbs⟩ := (IsLocalization.mem_map_algebraMap_iff m.primeCompl S).mp hmem
  have h_bs_prop : algebraMap R S (a * (s : R)) = algebraMap R S (b : R) := by
    rw [map_mul]
    exact hbs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl S).mp h_bs_prop
  have norm_inv_two_complex_le_one : (c : R) ∉ m := prime_compl_excludes_prime c.2
  have pfaffian_as_determinant_of_submatrix : (s : R) ∉ m := prime_compl_excludes_prime s.2
  refine ⟨(c : R) * (s : R), ?_, ?_⟩
  · intro hcs
    rcases hmp.mem_or_mem hcs with h1 | h1
    · exact norm_inv_two_complex_le_one h1
    · exact pfaffian_as_determinant_of_submatrix h1
  · have q_exists : ((c : R) * (s : R)) * a = (c : R) * (b : R) := by
      rw [← hc]
      ring
    rw [q_exists]
    exact Ideal.mul_mem_left _ _ b.2

private theorem ideal_containment_via_maximal {R : Type*} [CommRing R] {A B : Ideal R}
    (h : ∀ m : Ideal R, m.IsMaximal → ∀ a ∈ A, ∃ t : R, t ∉ m ∧ t * a ∈ B) : A ≤ B := by
  intro a ha
  by_contra hab
  obtain ⟨C, h_image_in_r⟩ : ∃ C : Ideal R, ∀ r : R, r ∈ C ↔ r * a ∈ B := by
    refine ⟨{ carrier := {r : R | r * a ∈ B}
              add_mem' := ?_
              zero_mem' := ?_
              smul_mem' := ?_ }, fun r => Iff.rfl⟩
    · intro x y hx hy
      show (x + y) * a ∈ B
      rw [add_mul]
      exact B.add_mem hx hy
    · show (0 : R) * a ∈ B
      rw [zero_mul]
      exact B.zero_mem
    · intro c x hx
      show (c • x) * a ∈ B
      rw [smul_eq_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ hx
  have c_ne_top : C ≠ ⊤ := by
    intro h_c_ne_top
    have h1 : (1 : R) ∈ C := by
      rw [h_c_ne_top]
      exact Submodule.mem_top
    have h2 := (h_image_in_r 1).mp h1
    rw [one_mul] at h2
    exact hab h2
  obtain ⟨m, hm, index_membership⟩ := Ideal.exists_le_maximal C c_ne_top
  obtain ⟨t, htm, h_teichmuller_zero⟩ := h m hm a ha
  exact htm (index_membership ((h_image_in_r t).mpr h_teichmuller_zero))

private theorem ideal_sheaf_affine_local_containment {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → stalk_ideal A x ≤ stalk_ideal B x) :
    A.ideal W ≤ B.ideal W := by
  refine ideal_containment_via_maximal ?_
  intro m hm a ha
  have hmp : m.IsPrime := hm.isPrime
  set y : PrimeSpectrum Γ(Y, W.1) := ⟨m, hmp⟩ with h_y_def_2
  set x : ↥Y := W.2.fromSpec.base y with h_x_def
  have hy : x ∈ W.1 := by
    have hmem : x ∈ Set.range (W.2.fromSpec.base) := ⟨y, rfl⟩
    rw [W.2.range_fromSpec] at hmem
    exact hmem
  let coeff_divisible_by_prime : Algebra Γ(Y, W.1) ↑(Y.presheaf.stalk x) :=
    (Y.presheaf.germ W.1 x hy).hom.toAlgebra
  have hloc : IsLocalization m.primeCompl ↑(Y.presheaf.stalk x) :=
    W.2.isLocalization_stalk' y hy
  refine localization_ideal_element_wise (↑(Y.presheaf.stalk x)) m ?_ ha
  have halg : (algebraMap Γ(Y, W.1) ↑(Y.presheaf.stalk x))
      = (Y.presheaf.germ W.1 x hy).hom := rfl
  rw [halg, ← stalk_ideal_eq_germ_image A x W hy, ← stalk_ideal_eq_germ_image B x W hy]
  exact h x hy

private theorem ideal_sheaf_data_eq_of_stalk_eq_on_affine_open {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → stalk_ideal A x = stalk_ideal B x) :
    A.ideal W = B.ideal W :=
  le_antisymm (ideal_sheaf_affine_local_containment A B W fun x hx => le_of_eq (h x hx))
    (ideal_sheaf_affine_local_containment B A W fun x hx => le_of_eq (h x hx).symm)

theorem ideal_sheaf_data_eq_of_stalk_eq_on_open {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens)
    (h : ∀ y : X, y ∈ U → stalk_ideal I y = stalk_ideal J y) :
    ideal_sheaf_data_restrict I U = ideal_sheaf_data_restrict J U := by
  have key : ∀ V : U.toScheme.affineOpens,
      (ideal_sheaf_data_restrict I U).ideal V = (ideal_sheaf_data_restrict J U).ideal V := by
    intro V
    have affine_open_image : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
    have hWU : (U.ι ''ᵁ V.1) ≤ U := by
      intro z hz
      have hz' : z ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := hz
      obtain ⟨v, -, rfl⟩ := hz'
      exact v.2
    have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := by
      intro v boolean_component_weight
      have h2 : U.ι.base v ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := ⟨v, boolean_component_weight, rfl⟩
      exact h2
    have hIJ : I.ideal ⟨U.ι ''ᵁ V.1, affine_open_image⟩ = J.ideal ⟨U.ι ''ᵁ V.1, affine_open_image⟩ := by
      refine ideal_sheaf_data_eq_of_stalk_eq_on_affine_open I J ⟨U.ι ''ᵁ V.1, affine_open_image⟩ ?_
      intro z hz
      exact h z (hWU hz)
    show (I.comap U.ι).ideal V = (J.comap U.ι).ideal V
    rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I U.ι ⟨U.ι ''ᵁ V.1, affine_open_image⟩ V e,
      Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J U.ι ⟨U.ι ''ᵁ V.1, affine_open_image⟩ V e, hIJ]
  have h1 : ∀ V : U.toScheme.affineOpens,
      (ideal_sheaf_data_restrict I U).ideal V ≤ (ideal_sheaf_data_restrict J U).ideal V := fun V => le_of_eq (key V)
  have h2 : ∀ V : U.toScheme.affineOpens,
      (ideal_sheaf_data_restrict J U).ideal V ≤ (ideal_sheaf_data_restrict I U).ideal V := fun V => le_of_eq (key V).symm
  exact le_antisymm h1 h2

theorem stalk_eq_locally_extends_to_ideal_eq {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : stalk_ideal I x = stalk_ideal J x) :
    ∃ W : X.Opens, x ∈ W ∧ (∀ y : X, y ∈ W → stalk_ideal I y = stalk_ideal J y) ∧
      ideal_sheaf_data_restrict I W = ideal_sheaf_data_restrict J W := by
  obtain ⟨W, hxW, hW⟩ := ideal_sheaf_local_agreement I J x h
  exact ⟨W, hxW, hW, ideal_sheaf_data_eq_of_stalk_eq_on_open I J W hW⟩

end ideal_sheaf_smooth_resolution
