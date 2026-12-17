import Mathlib
import Background.formally_smooth_witt_vector
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.kahler_differential_etale
import Background.ideal_sheaf_localization_4
import Background.affine_scheme_ideal_maps
import Background.scheme_structure_morphism
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.noetherian_affine_morphisms
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem det_update_eq_repr {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι K V) (j : ι) (v : V) :
    e.det (Function.update (⇑e) j v) = e.repr v j := by
  have key : ∀ b : ι → K, (Matrix.updateCol (1 : Matrix ι ι K) j b).det = b j := by
    intro b
    have h : (Matrix.cramer (1 : Matrix ι ι K)) b j
        = (Matrix.updateCol (1 : Matrix ι ι K) j b).det := by
      rw [Matrix.cramer_apply]
    rw [← h]
    simp [Matrix.cramer_one]
  have hm : e.toMatrix (Function.update (⇑e) j v)
      = Matrix.updateCol (1 : Matrix ι ι K) j (fun i => e.repr v i) := by
    ext i l
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply, Function.update_apply]
    by_cases hl : l = j
    · simp [hl]
    · rcases eq_or_ne i l with rfl | zero_set_degree_bound_degree_bounds_and_linear_dependence
      · simp [hl, Module.Basis.repr_self]
      · simp [hl, Module.Basis.repr_self, Matrix.one_apply_ne zero_set_degree_bound_degree_bounds_and_linear_dependence, Ne.symm zero_set_degree_bound_degree_bounds_and_linear_dependence]
  rw [Module.Basis.det_apply, hm]
  exact key _

theorem ideal_span_update_unit {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (y : ι → R) (S : Finset ι) (a : ι → R) (j : ι) (hj : j ∈ S) (ha : IsUnit (a j)) :
    Ideal.span (Function.update y j (∑ i ∈ S, a i * y i) '' (S : Set ι)) =
      Ideal.span (y '' (S : Set ι)) := by
  have h_val_cj_eq_cprime : Function.update y j (∑ t ∈ S, a t * y t) j = ∑ t ∈ S, a t * y t := by
    simp
  have h_bound_31 : ∀ i : ι, i ≠ j →
      Function.update y j (∑ t ∈ S, a t * y t) i = y i := by
    intro i hi
    rw [Function.update_apply, if_neg hi]
  have hsplit : ∑ t ∈ S, a t * y t = a j * y j + ∑ t ∈ S.erase j, a t * y t :=
    (Finset.add_sum_erase S (fun t => a t * y t) hj).symm
  have cross_product_proportionality : ∀ i ∈ S, Function.update y j (∑ t ∈ S, a t * y t) i
      ∈ Ideal.span (y '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · rw [h, h_val_cj_eq_cprime]
      exact Ideal.sum_mem _ fun t ht =>
        Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr ht)))
    · rw [h_bound_31 i h]
      exact Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr hi))
  have h_stalk_ideal_eq_4 : a j * y j ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    have h1 : a j * y j
        = Function.update y j (∑ t ∈ S, a t * y t) j - ∑ t ∈ S.erase j, a t * y t := by
      rw [h_val_cj_eq_cprime, hsplit]; ring
    rw [h1]
    refine Submodule.sub_mem _
      (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj))) ?_
    refine Ideal.sum_mem _ fun t ht => Ideal.mul_mem_left _ _ ?_
    rw [← h_bound_31 t (Finset.ne_of_mem_erase ht)]
    exact Ideal.subset_span
      (Set.mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase ht)))
  have graded_eigenvector_fixed : ∀ i ∈ S, y i ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · obtain ⟨u, hu⟩ := ha
      have h_rxj_in_o : y j = (↑u⁻¹ : R) * (a j * y j) := by
        rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
      rw [h, h_rxj_in_o]
      exact Ideal.mul_mem_left _ _ h_stalk_ideal_eq_4
    · rw [← h_bound_31 i h]
      exact Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hi))
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (cross_product_proportionality i (Finset.mem_coe.mp hi))
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (graded_eigenvector_fixed i (Finset.mem_coe.mp hi))

theorem formally_etale_kahler_basis {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    {S' : Type*} [CommRing S'] [Algebra S S'] [Algebra k S'] [IsScalarTower k S S']
    (M : Submonoid S) [IsLocalization M S'] (v : ι → S)
    (h : IsUnit (algebraMap S S'
      ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k ι S).det
        fun i : ι => KaehlerDifferential.D k S (v i)))) :
    ∃ e : Module.Basis ι S' (KaehlerDifferential k S'),
      IsUnit (e.det fun i : ι =>
        KaehlerDifferential.D k S' (algebraMap S S' (v i))) := by
  let alg_inst_6 : Algebra (MvPolynomial ι k) S' :=
    ((algebraMap S S').comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_scalar_tower_9 : IsScalarTower (MvPolynomial ι k) S S' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have is_scalar_tower : IsScalarTower k (MvPolynomial ι k) S' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S S' x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_formally_etale_12 : Algebra.FormallyEtale S S' :=
    Algebra.FormallyEtale.of_isLocalization (M := M)
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial ι k) S' :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S S'
  refine ⟨integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k ι S', ?_⟩
  rw [← integral_closure_kahler_differential.det_kahler_differential_compat k ι S S' v]
  exact h

theorem not_in_basic_open_of_ideal_membership {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (f : Γ(X, U))
    (hf : f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∉ X.basicOpen f := by
  intro hmem
  have h1 : hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) = x :=
    hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f := by
    show hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f
    rw [h1]
    exact hmem
  rw [hU.fromSpec_preimage_basicOpen] at h2
  exact (PrimeSpectrum.mem_basicOpen f _).mp h2 hf

private theorem germ_map_ideal_eq_maximal_ideal {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Ideal.map (X.presheaf.germ U x hx).hom (hU.primeIdealOf ⟨x, hx⟩).asIdeal =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let algebra_instance_3 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_is_localization_6 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x))
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨x, hx⟩).asIdeal
      (X.presheaf.stalk x)
  exact h

theorem mem_support_of_ideal_le_prime {X : Scheme.{u}} (D : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (h : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ D.support := by
  rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_eq_germ_image D x ⟨U, hU⟩ hx]
  refine le_trans (Ideal.map_mono h) ?_
  exact le_of_eq (germ_map_ideal_eq_maximal_ideal hU hx)

private theorem appLE_top_eq_topIso_inv_ideal_sheaf_smooth_resolution_2 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.presheaf_map_eq_of_opens_eq ..

private theorem ideal_map_topIso_inv_injective {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (left_kernel_of_one_minus_eps : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have fiber_product_construction : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact V.topIso.inv_hom_id_apply x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, fiber_product_construction, Ideal.map_id]
  rw [← key J₁, left_kernel_of_one_minus_eps, key J₂]

theorem ideal_sheaf_data_restriction_span {X : Scheme.{u}} (D : X.IdealSheafData) {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ U) (s : Set Γ(X, U))
    (hs : D.ideal ⟨U, hU⟩ = Ideal.span s) :
    D.ideal ⟨U', hU'⟩ = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' s) := by
  have is_affine_u_prime : IsAffine U'.toScheme := hU'
  have htop : IsAffineOpen (⊤ : (U'.toScheme).Opens) := isAffineOpen_top U'.toScheme
  have e2 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U' := by
    intro x _
    exact x.2
  have e1 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U := by
    intro x _
    exact h x.2
  have cross_product_proportionality : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U ⊤ e1).hom (D.ideal ⟨U, hU⟩) :=
    D.comap_ideal_eq_ideal_map_restrict U'.ι ⟨U, hU⟩ ⟨⊤, htop⟩ e1
  have graded_eigenvector_fixed : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U' ⊤ e2).hom (D.ideal ⟨U', hU'⟩) :=
    D.comap_ideal_eq_ideal_map_restrict U'.ι ⟨U', hU'⟩ ⟨⊤, htop⟩ e2
  have happ : U'.ι.appLE U ⊤ e1 = X.presheaf.map (homOfLE h).op ≫ U'.ι.appLE U' ⊤ e2 := by
    rw [Scheme.Hom.map_appLE]
  have log_bound_2 : D.ideal ⟨U', hU'⟩
      = Ideal.map (X.presheaf.map (homOfLE h).op).hom (D.ideal ⟨U, hU⟩) := by
    refine ideal_map_topIso_inv_injective U' ?_
    rw [← appLE_top_eq_topIso_inv_ideal_sheaf_smooth_resolution_2 U' e2, ← graded_eigenvector_fixed, cross_product_proportionality, happ, CommRingCat.hom_comp,
      ← Ideal.map_map]
  rw [log_bound_2, hs, Ideal.map_span]

def coordinate_assignment_compatible {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) (approximation_step_frobenius_approximation_convergence : ℕ → Option (Fin m))
    (N : List X.IdealSheafData) : Prop :=
  ∀ i : ℕ, ∀ hi : i < N.length,
    (approximation_step_frobenius_approximation_convergence i = none → ideal_sheaf_data_restrict (N[i]'hi) U = ⊤) ∧
    (∀ j : Fin m, approximation_step_frobenius_approximation_convergence i = some j → ideal_sheaf_data_restrict (N[i]'hi) U = c.pullback_ideal {j})

def index_assignment_injective {m : ℕ} (approximation_step_frobenius_approximation_convergence : ℕ → Option (Fin m)) (n : ℕ) : Prop :=
  ∀ i i' : ℕ, i < n → i' < n → ∀ j : Fin m, approximation_step_frobenius_approximation_convergence i = some j → approximation_step_frobenius_approximation_convergence i' = some j → i = i'

theorem exists_coordinate_decomposition {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (N : List X.IdealSheafData)
    (hN : tale_covering_condition p (H :: N)) (morphism_evaluation_at_points : locally_generated_by_chart p Z N) (h_intro_var_35 : H ≤ Z)
    (x : X) (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data p U m)
      (approximation_step_frobenius_approximation_convergence : ℕ → Option (Fin m)) (S : Finset (Fin m)) (m' : ℕ) (c' : tale_chart_data p U m')
      (ring_int_embedding : Fin m') (extend_indexed_option : ℕ → Option (Fin m')),
      ideal_sheaf_data_restrict Z U = c.pullback_ideal S ∧
      ideal_sheaf_data_restrict H U = c'.pullback_ideal {ring_int_embedding} ∧
      coordinate_assignment_compatible c approximation_step_frobenius_approximation_convergence N ∧
      index_assignment_injective approximation_step_frobenius_approximation_convergence N.length ∧
      coordinate_assignment_compatible c' (fun i => extend_indexed_option (i + 1)) N ∧
      (∀ i : ℕ, i < N.length → extend_indexed_option (i + 1) ≠ some ring_int_embedding) := by
  obtain ⟨U₁, h_gaussian_emb, m₁, c₁, a₁, S₁, gaussian_embedding_property, gaussian_embedding, h_gaussian_embedding, h_gaussian⟩ := morphism_evaluation_at_points.elim_2 hx
  have h_covering_cond_4 := ((tale_covering_condition_iff p (H :: N)).mp hN).2 x
  obtain ⟨U₂, h_gaussian_emb_2, m₂, c₂, a₂, h_gauss_emb, h_gaussian_emb_3, h_gaussian_embedding_2⟩ := h_covering_cond_4.elim_2
  obtain ⟨V, h_affine_open_4, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := U₁ ⊓ U₂) ⟨h_gaussian_emb, h_gaussian_emb_2⟩
  have h_v_le_u1 : V ≤ U₁ := le_trans hVW inf_le_left
  have h_subset_trans : V ≤ U₂ := le_trans hVW inf_le_right
  have hlen0 : 0 < (H :: N).length := by simp
  have mem_support_2 : x ∈ H.support := Scheme.IdealSheafData.support_antitone h_intro_var_35 hx
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ ring_int_embedding : Fin m₂, a₂ 0 = some ring_int_embedding := by
    cases p_j_eq_two_false : a₂ 0 with
    | none =>
        exfalso
        have h := h_gaussian_emb_3 0 hlen0 p_j_eq_two_false
        simp only [List.getElem_cons_zero] at h
        exact support_avoid_open_with_trivial_ideal H U₂ h x h_gaussian_emb_2 mem_support_2
    | some j => exact ⟨j, rfl⟩
  refine ⟨V, h_affine_open_4, hxV, m₁, c₁.restrict_embedding_to_smaller_subalgebra h_v_le_u1, a₁, S₁, m₂, c₂.restrict_embedding_to_smaller_subalgebra h_subset_trans, ring_int_embedding, a₂,
    section_restriction_compat h_v_le_u1 c₁ Z S₁ h_gaussian, ?_, ?_, ?_, ?_, ?_⟩
  · have h := h_gaussian_embedding_2 0 hlen0 ring_int_embedding hj0
    simp only [List.getElem_cons_zero] at h
    exact section_restriction_compat h_subset_trans c₂ H {ring_int_embedding} h
  · intro i hi
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · exact section_top_restriction_top (N[i]'hi) h_v_le_u1 (gaussian_embedding i hi hn)
    · exact section_restriction_compat h_v_le_u1 c₁ (N[i]'hi) {j} (h_gaussian_embedding i hi j hs)
  · intro i i' hi hi' j h h'
    exact gaussian_embedding_property i hi i' hi' j h h'
  · intro i hi
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · have h := h_gaussian_emb_3 (i + 1) hi' hn
      simp only [List.getElem_cons_succ] at h
      exact section_top_restriction_top (N[i]'hi) h_subset_trans h
    · have h := h_gaussian_embedding_2 (i + 1) hi' j hs
      simp only [List.getElem_cons_succ] at h
      exact section_restriction_compat h_subset_trans c₂ (N[i]'hi) {j} h
  · intro i hi hcon
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    have house_zero_eq_zero_house_function_and_theta_polynomials := h_gauss_emb (i + 1) hi' 0 hlen0 ring_int_embedding hcon hj0
    omega

private theorem span_finite_linear_combination_ideal_sheaf_smooth_resolution {R : Type*} [CommRing R] {ι : Type*}
    [DecidableEq ι] (y : ι → R) (S : Finset ι) (z : R)
    (hz : z ∈ Ideal.span (y '' (S : Set ι))) :
    ∃ a : ι → R, z = ∑ j ∈ S, a j * y j := by
  classical
  have hle : Ideal.span (y '' (S : Set ι)) ≤
      ({ carrier := {w : R | ∃ a : ι → R, w = ∑ j ∈ S, a j * y j}
         add_mem' := by
           rintro u v ⟨property_N, rfl⟩ ⟨valuation_to_absolute_value_valuation_norm_height_bounds, rfl⟩
           refine ⟨fun i => property_N i + valuation_to_absolute_value_valuation_norm_height_bounds i, ?_⟩
           rw [← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun i _ => by ring
         zero_mem' := ⟨0, by simp⟩
         smul_mem' := by
           rintro r u ⟨property_N, rfl⟩
           refine ⟨fun i => r * property_N i, ?_⟩
           rw [smul_eq_mul, Finset.mul_sum]
           exact Finset.sum_congr rfl fun i _ => by ring } : Ideal R) := by
    rw [Ideal.span_le]
    rintro w ⟨j, hj, rfl⟩
    have h_mem_filter_10 : j ∈ S := Finset.mem_coe.mp hj
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem j h_mem_filter_10]
    · simp
    · intro i _ hij
      simp [hij]
  exact hle hz

private theorem ideal_sheaf_data_single_generator {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : tale_chart_data p U m) (I : X.IdealSheafData) (j : Fin m)
    (h : ideal_sheaf_data_restrict I U = c.pullback_ideal {j}) :
    I.ideal ⟨U, hU⟩ = Ideal.span ({c.mv_polynomial_var_image j} : Set Γ(X, U)) := by
  rw [c.ideal_sheaf_data_span hU I {j} h, Finset.coe_singleton, Set.image_singleton]

theorem smooth_ideal_sheaf_coefficient_existence {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) {m : ℕ} (c : tale_chart_data p U m)
    (approximation_step_frobenius_approximation_convergence : ℕ → Option (Fin m)) (S : Finset (Fin m)) {m' : ℕ} (c' : tale_chart_data p U m')
    (ring_int_embedding : Fin m') (extend_indexed_option : ℕ → Option (Fin m')) (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData)
    (h_is_integral_17 : x ∈ Z.support)
    (almost_every : coordinate_assignment_compatible c approximation_step_frobenius_approximation_convergence N)
    (hZU : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (h_sub_map_le_sub : ideal_sheaf_data_restrict H U = c'.pullback_ideal {ring_int_embedding})
    (coord_compatible : coordinate_assignment_compatible c' (fun i => extend_indexed_option (i + 1)) N)
    (hj0 : ∀ i : ℕ, i < N.length → extend_indexed_option (i + 1) ≠ some ring_int_embedding)
    (h_intro_var_35 : H ≤ Z) :
    ∃ a : Fin m → Γ(X, U),
      c'.mv_polynomial_var_image ring_int_embedding = ∑ j ∈ S, a j * c.mv_polynomial_var_image j ∧
      ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
        ∀ i : ℕ, i < N.length → approximation_step_frobenius_approximation_convergence i ≠ some j := by
  classical
  let alg_morphism : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  let alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have h_scalar_tower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.chart_scalar_tower
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.chart_algebra_formally_etale hU
  obtain ⟨D, hD1, hD0⟩ : ∃ D : Derivation k Γ(X, U) Γ(X, U),
      D (c'.mv_polynomial_var_image ring_int_embedding) = 1 ∧ ∀ t : Fin m', t ≠ ring_int_embedding → D (c'.mv_polynomial_var_image t) = 0 := by
    refine ⟨integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m')) Γ(X, U) (ULift.up ring_int_embedding), ?_, ?_⟩
    · rw [← c'.chart_aeval_eq ring_int_embedding]
      exact integral_closure_kahler_differential.kaehler_differential_derivation_diagonal k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up ring_int_embedding)
    · intro t ht
      rw [← c'.chart_aeval_eq t]
      exact integral_closure_kahler_differential.kaehler_differential_derivation_off_diagonal k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up ring_int_embedding) (ULift.up t) (fun hcon => ht (congrArg ULift.down hcon).symm)
  have h_ideal_span_5 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.mv_polynomial_var_image '' (S : Set (Fin m))) :=
    c.ideal_sheaf_data_span hU Z S hZU
  have h_bound_41 : Z.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    ideal_sheaf_support_ideal_containment Z hU hx h_is_integral_17
  have next_witness : ∀ j ∈ S, c.mv_polynomial_var_image j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    refine h_bound_41 ?_
    rw [h_ideal_span_5]
    exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
  have ideal_sheaf_pushforward_2 : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.mv_polynomial_var_image ring_int_embedding} : Set Γ(X, U)) :=
    ideal_sheaf_data_single_generator hU c' H ring_int_embedding h_sub_map_le_sub
  obtain ⟨a, ha⟩ : ∃ a : Fin m → Γ(X, U), c'.mv_polynomial_var_image ring_int_embedding = ∑ j ∈ S, a j * c.mv_polynomial_var_image j := by
    refine span_finite_linear_combination_ideal_sheaf_smooth_resolution c.mv_polynomial_var_image S (c'.mv_polynomial_var_image ring_int_embedding) ?_
    rw [← h_ideal_span_5]
    refine h_intro_var_35 ⟨U, hU⟩ ?_
    rw [ideal_sheaf_pushforward_2]
    exact Ideal.subset_span rfl
  refine ⟨a, ha, ?_⟩
  by_cases hex : ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
      ∀ i : ℕ, i < N.length → approximation_step_frobenius_approximation_convergence i ≠ some j
  · exact hex
  · exfalso
    have hdc_2 : ∀ j ∈ S, ∀ i : ℕ, i < N.length → approximation_step_frobenius_approximation_convergence i = some j →
        D (c.mv_polynomial_var_image j) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      intro j h_mem_filter_10 i hi hli
      obtain ⟨-, hsome⟩ := almost_every i hi
      have h_ideal_eq_span_3 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.mv_polynomial_var_image j} : Set Γ(X, U)) :=
        ideal_sheaf_data_single_generator hU c (N[i]'hi) j (hsome j hli)
      have h_factorial_bound_2 : (N[i]'hi).ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
        rw [h_ideal_eq_span_3, Ideal.span_le, Set.singleton_subset_iff]
        exact next_witness j h_mem_filter_10
      obtain ⟨h_twisted_none, h_exists_26⟩ := coord_compatible i hi
      cases hlv : extend_indexed_option (i + 1) with
      | none =>
          exact absurd (mem_support_of_ideal_le_prime (N[i]'hi) hU hx h_factorial_bound_2)
            (support_avoid_open_with_trivial_ideal (N[i]'hi) U (h_twisted_none hlv) x hx)
      | some t =>
          have h_t_ne_embedding : t ≠ ring_int_embedding := fun hcon =>
            hj0 i hi (hlv.trans (congrArg Option.some hcon))
          have ideal_span_tensor : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c'.mv_polynomial_var_image t} : Set Γ(X, U)) :=
            ideal_sheaf_data_single_generator hU c' (N[i]'hi) t (h_exists_26 t hlv)
          have hct : c'.mv_polynomial_var_image t ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            refine h_factorial_bound_2 ?_
            rw [ideal_span_tensor]
            exact Ideal.subset_span rfl
          have hmem : c.mv_polynomial_var_image j ∈ Ideal.span ({c'.mv_polynomial_var_image t} : Set Γ(X, U)) := by
            rw [← ideal_span_tensor, h_ideal_eq_span_3]
            exact Ideal.subset_span rfl
          obtain ⟨v, frame_derivative_formula⟩ := Ideal.mem_span_singleton'.mp hmem
          have h_etale_chart_2 : D (c.mv_polynomial_var_image j) = c'.mv_polynomial_var_image t * D v := by
            rw [← frame_derivative_formula, Derivation.leibniz, hD0 t h_t_ne_embedding, smul_zero, zero_add, smul_eq_mul]
          rw [h_etale_chart_2]
          exact Ideal.mul_mem_right _ _ hct
    have house_one_le_one_house_function_and_theta_polynomials : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      have hsum : (1 : Γ(X, U)) = ∑ j ∈ S, (a j * D (c.mv_polynomial_var_image j) + c.mv_polynomial_var_image j * D (a j)) := by
        calc (1 : Γ(X, U)) = D (c'.mv_polynomial_var_image ring_int_embedding) := hD1.symm
          _ = D (∑ j ∈ S, a j * c.mv_polynomial_var_image j) := by rw [ha]
          _ = ∑ j ∈ S, D (a j * c.mv_polynomial_var_image j) := map_sum D (fun j => a j * c.mv_polynomial_var_image j) S
          _ = ∑ j ∈ S, (a j * D (c.mv_polynomial_var_image j) + c.mv_polynomial_var_image j * D (a j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Derivation.leibniz, smul_eq_mul]
      rw [hsum]
      refine Ideal.sum_mem _ fun j hj => add_mem ?_ ?_
      · by_cases hlj : ∃ i : ℕ, i < N.length ∧ approximation_step_frobenius_approximation_convergence i = some j
        · obtain ⟨i, hi, hli⟩ := hlj
          exact Ideal.mul_mem_left _ _ (hdc_2 j hj i hi hli)
        · have haj : a j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            by_contra h_witness_106
            exact hex ⟨j, hj, h_witness_106, fun i hi hli => hlj ⟨i, hi, hli⟩⟩
          exact Ideal.mul_mem_right _ _ haj
      · exact Ideal.mul_mem_right _ _ (next_witness j hj)
    exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr house_one_le_one_house_function_and_theta_polynomials)

theorem kaehler_differential_coordinate_formula {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    [Algebra k Γ(X, U)] [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    (h_intro_96 : algebraMap k Γ(X, U) = structure_morphism_ring_hom k p U)
    (hc : algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) = c.away_localization_ring_hom)
    (j : Fin m) :
    integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) =
      KaehlerDifferential.D k Γ(X, U) (c.mv_polynomial_var_image j) := by
  rw [integral_closure_kahler_differential.kaehler_differential_basis_apply, integral_closure_kahler_differential.eq_algebraMap_X, hc,
    tale_chart_data.eval_ring_hom_X_maps_to_coord]

theorem formally_etale_implies_etale {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {V : X.Opens}
    (hV : IsAffineOpen V) {m : ℕ}
    (f : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, V))
    (hC : ∀ a : k, f (MvPolynomial.C a) = structure_morphism_ring_hom k p V a)
    (hf : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _
      f.toAlgebra) :
    f.Etale := by
  let algebra_instance_15 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := f.toAlgebra
  let inst_field : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  have hk : (algebraMap k Γ(X, V)) = structure_morphism_ring_hom k p V :=
    algebra_map_eq_structure_morphism k p V
  have h1 : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V)) = f := rfl
  have h_scalar_tower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [hk, h1, MvPolynomial.algebraMap_eq, hC]
  have instFT : Algebra.FiniteType k Γ(X, V) := finite_type_affine_section k p ⟨V, hV⟩ hk
  have finite_type_algebra : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    obtain ⟨t, ht⟩ := instFT.out
    refine ⟨⟨t, ?_⟩⟩
    rw [Algebra.eq_top_iff]
    intro x
    have hx : x ∈ Algebra.adjoin k (↑t : Set Γ(X, V)) := by
      rw [ht]
      exact Algebra.mem_top
    have hle : Algebra.adjoin k (↑t : Set Γ(X, V)) ≤
        Subalgebra.restrictScalars k
          (Algebra.adjoin (MvPolynomial (ULift.{u} (Fin m)) k) (↑t : Set Γ(X, V))) :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hx
  have abs_fp_eq_fp : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    rw [← Algebra.FinitePresentation.of_finiteType]
    exact finite_type_algebra
  have jacobian_nondegenerate : @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _ algebra_instance_15 :=
    ⟨hf, abs_fp_eq_fp⟩
  exact jacobian_nondegenerate

theorem smooth_coordinate_restriction_unit {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : tale_chart_data p U m) {x : X} (hx : x ∈ U)
    (S : Finset (Fin m)) (a : Fin m → Γ(X, U)) (j : Fin m) (h_mem_filter_10 : j ∈ S)
    (hS : ∀ i ∈ S, c.mv_polynomial_var_image i ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
    (haj : a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ U) (_ : x ∈ V) (c' : tale_chart_data p V m),
      (∀ i : Fin m, i ≠ j →
          c'.mv_polynomial_var_image i = (X.presheaf.map (homOfLE hVU).op).hom (c.mv_polynomial_var_image i)) ∧
      c'.mv_polynomial_var_image j = (X.presheaf.map (homOfLE hVU).op).hom (∑ i ∈ S, a i * c.mv_polynomial_var_image i) ∧
      IsUnit ((X.presheaf.map (homOfLE hVU).op).hom (a j)) := by
  classical
  let structure_morphism_alg_2 : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  let mv_poly_algebra_2 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have scalar_tower_2 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.chart_scalar_tower
  have h_formally_etale_11 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.chart_algebra_formally_etale hU
  obtain ⟨v, h_j_bound_3, h_v_ne_zero_3⟩ : ∃ v : ULift.{u} (Fin m) → Γ(X, U),
      v (ULift.up j) = ∑ i ∈ S, a i * c.mv_polynomial_var_image i ∧
        ∀ i : ULift.{u} (Fin m), i ≠ ULift.up j → v i = c.mv_polynomial_var_image i.down := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin m) => c.mv_polynomial_var_image i.down) (ULift.up j)
      (∑ i ∈ S, a i * c.mv_polynomial_var_image i), ?_, fun i hi => ?_⟩
    · rw [Function.update_apply, if_pos rfl]
    · rw [Function.update_apply, if_neg hi]
  have h_forall_fin_2 : ∀ i : ULift.{u} (Fin m),
      integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m)) Γ(X, U) i =
        KaehlerDifferential.D k Γ(X, U) (c.mv_polynomial_var_image i.down) := fun i =>
    kaehler_differential_coordinate_formula c (algebra_map_eq_structure_morphism k p U)
      (tale_chart_data.chart_algebra_map_eq c) i.down
  have weighted_monomial_function : (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      Function.update (⇑(integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m)) Γ(X, U)))
        (ULift.up j) (KaehlerDifferential.D k Γ(X, U) (∑ i ∈ S, a i * c.mv_polynomial_var_image i)) := by
    funext i
    by_cases hi : i = ULift.up j
    · rw [Function.update_apply, if_pos hi, hi, h_j_bound_3]
    · rw [Function.update_apply, if_neg hi, h_v_ne_zero_3 i hi, h_forall_fin_2 i]
  have h_det_nonzero_2 : (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.mv_polynomial_var_image i) := by
    rw [weighted_monomial_function, det_update_eq_repr, integral_closure_kahler_differential.kaehler_differential_derivation_apply]
  have h_kaehler_diff_derivation : integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
      (c.mv_polynomial_var_image j) = 1 := by
    rw [← c.chart_aeval_eq j]
    exact integral_closure_kahler_differential.kaehler_differential_derivation_diagonal k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
  have h_d_nonempty : ∀ i : Fin m, i ≠ j →
      integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (c.mv_polynomial_var_image i) = 0 := by
    intro i hi
    rw [← c.chart_aeval_eq i]
    exact integral_closure_kahler_differential.kaehler_differential_derivation_off_diagonal k (ULift.{u} (Fin m)) Γ(X, U)
      (ULift.up j) (ULift.up i) (fun h => hi (congrArg ULift.down h).symm)
  have weighted_sum_eq_2 : integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.mv_polynomial_var_image i) =
      a j + ∑ i ∈ S, c.mv_polynomial_var_image i *
        integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) (a i) := by
    have h3 : ∀ i ∈ S, i ≠ j →
        a i * integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (c.mv_polynomial_var_image i) = 0 := by
      intro i _ hij
      rw [h_d_nonempty i hij, mul_zero]
    have h1 : integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.mv_polynomial_var_image i) =
        (∑ i ∈ S, a i * integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U)
          (ULift.up j) (c.mv_polynomial_var_image i)) +
          ∑ i ∈ S, c.mv_polynomial_var_image i * integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, smul_eq_mul]
    rw [h1, Finset.sum_eq_single_of_mem j h_mem_filter_10 h3, h_kaehler_diff_derivation, mul_one]
  have bounded_height_matrix : (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m)) Γ(X, U)).det
      (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) ∉
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_det_nonzero_2]
    intro hmem
    refine haj ?_
    have hrw : a j =
        integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.mv_polynomial_var_image i) -
          ∑ i ∈ S, c.mv_polynomial_var_image i * integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [weighted_sum_eq_2]; ring
    rw [hrw]
    exact Submodule.sub_mem _ hmem
      (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (hS i hi))
  obtain ⟨g, g_def_2⟩ : ∃ g : Γ(X, U), g =
      (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) * a j := ⟨_, rfl⟩
  have integer_primitive : g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [g_def_2]
    intro hmem
    rcases (hU.primeIdealOf ⟨x, hx⟩).isPrime.mem_or_mem hmem with h | h
    · exact bounded_height_matrix h
    · exact haj h
  have h_affine_open_4 : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hVU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hxV : x ∈ X.basicOpen g := section_not_in_prime_implies_basic_open hU hx g integer_primitive
  let structure_morphism_alg : Algebra k Γ(X, X.basicOpen g) := structure_morphism_algebra k p (X.basicOpen g)
  have is_localization_powers : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hU.isLocalization_basicOpen g
  have h_scalar_tower_2 : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    is_scalar_tower_basic_open k p U g (algebra_map_eq_structure_morphism k p U)
      (algebra_map_eq_structure_morphism k p (X.basicOpen g)) rfl
  have is_unit_algebra_map : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen g) g) :=
    IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  have hmul : algebraMap Γ(X, U) Γ(X, X.basicOpen g) g =
      algebraMap Γ(X, U) Γ(X, X.basicOpen g)
        ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m)) Γ(X, U)).det
          (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i))) *
        algebraMap Γ(X, U) Γ(X, X.basicOpen g) (a j) := by
    rw [← map_mul, ← g_def_2]
  rw [hmul] at is_unit_algebra_map
  have h_is_unit_2 := isUnit_of_mul_isUnit_left is_unit_algebra_map
  have is_unit_of_mul := isUnit_of_mul_isUnit_right is_unit_algebra_map
  obtain ⟨e, he⟩ := formally_etale_kahler_basis (Submonoid.powers g) v h_is_unit_2
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin m) → Γ(X, X.basicOpen g),
      ∀ i : ULift.{u} (Fin m), w i = algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i) :=
    ⟨_, fun _ => rfl⟩
  have coroot_commutes_with_other_e : IsUnit (e.det fun i : ULift.{u} (Fin m) =>
      KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) := by
    have h_sum_elim_eq_2 : (fun i : ULift.{u} (Fin m) =>
        KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) =
        fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, X.basicOpen g)
          (algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i)) := by
      funext i
      rw [hw i]
    rw [h_sum_elim_eq_2]
    exact he
  have h_formally_smooth_9 : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    smooth_affine_open_formally_smooth k p (X.basicOpen g) h_affine_open_4
      (algebra_map_eq_structure_morphism k p (X.basicOpen g))
  have hFE := integral_closure_kahler_differential.formally_etale_instance_of_unit_det e w coroot_commutes_with_other_e
  have hC : ∀ b : k,
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.C b) = structure_morphism_ring_hom k p (X.basicOpen g) b := by
    intro b
    have h1 : (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)) (MvPolynomial.C b) =
        algebraMap k Γ(X, X.basicOpen g) b := MvPolynomial.aeval_C w b
    exact h1.trans (DFunLike.congr_fun (algebra_map_eq_structure_morphism k p (X.basicOpen g)) b)
  have maps_to_approx : ∀ i : ULift.{u} (Fin m),
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.X i) = w i := fun i => MvPolynomial.aeval_X w i
  have h_jacobian_val_bounds : ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom).Etale :=
    formally_etale_implies_etale p h_affine_open_4
      ((MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom) hC hFE
  obtain ⟨c', hc'⟩ := etale_sections_factor_through_coordinates p h_affine_open_4 w
    ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
    hC maps_to_approx h_jacobian_val_bounds
  refine ⟨X.basicOpen g, h_affine_open_4, hVU, hxV, c', ?_, ?_, is_unit_of_mul⟩
  · intro i hi
    exact ((hc' i).trans (hw (ULift.up i))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g))
        (h_v_ne_zero_3 (ULift.up i) (fun h => hi (congrArg ULift.down h))))
  · exact ((hc' j).trans (hw (ULift.up j))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) h_j_bound_3)

theorem ideal_sheaf_data_cons_preserves_property {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData) (hN : tale_covering_condition p (H :: N)) (morphism_evaluation_at_points : locally_generated_by_chart p Z N)
    (h_intro_var_35 : H ≤ Z) : locally_generated_by_chart p Z (H :: N) := by
  refine intro_3 ?_
  intro x hx
  obtain ⟨U, hU, hxU, m, c, approximation_step_frobenius_approximation_convergence, S, m', c', ring_int_embedding, extend_indexed_option, hZU, h_sub_map_le_sub, almost_every, h_frobenius_conv, coord_compatible, hj0⟩ :=
    exists_coordinate_decomposition p Z H N hN morphism_evaluation_at_points h_intro_var_35 x hx
  obtain ⟨a, ha, j, h_mem_filter_10, h_witness_106, h_last_obtained⟩ :=
    smooth_ideal_sheaf_coefficient_existence p hU hxU c approximation_step_frobenius_approximation_convergence S c' ring_int_embedding extend_indexed_option Z H N hx almost_every hZU h_sub_map_le_sub coord_compatible hj0 h_intro_var_35
  have h_ideal_span_5 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.mv_polynomial_var_image '' (S : Set (Fin m))) :=
    c.ideal_sheaf_data_span hU Z S hZU
  have ideal_sheaf_pushforward_2 : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.mv_polynomial_var_image ring_int_embedding} : Set Γ(X, U)) :=
    ideal_sheaf_data_single_generator hU c' H ring_int_embedding h_sub_map_le_sub
  have next_witness : ∀ i ∈ S, c.mv_polynomial_var_image i ∈ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    intro i hi
    refine ideal_sheaf_support_ideal_containment Z hU hxU hx ?_
    rw [h_ideal_span_5]
    exact Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  obtain ⟨V, hV, hVU, hxV, c2, h_subspace_bound_2, h_extra_68, h_specialization⟩ :=
    smooth_coordinate_restriction_unit p hU c hxU S a j h_mem_filter_10 next_witness h_witness_106
  have h_tensor_update_eq : c2.mv_polynomial_var_image = Function.update
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.mv_polynomial_var_image i)) j
      (∑ i ∈ S, (X.presheaf.map (homOfLE hVU).op).hom (a i) *
        (X.presheaf.map (homOfLE hVU).op).hom (c.mv_polynomial_var_image i)) := by
    funext i
    by_cases hij : i = j
    · rw [Function.update_apply, if_pos hij, hij, h_extra_68, map_sum]
      exact Finset.sum_congr rfl fun t _ => map_mul _ _ _
    · rw [Function.update_apply, if_neg hij]
      exact h_subspace_bound_2 i hij
  have h_update_col : Ideal.span (c2.mv_polynomial_var_image '' (S : Set (Fin m)))
      = Ideal.span ((fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.mv_polynomial_var_image i)) ''
        (S : Set (Fin m))) := by
    rw [h_tensor_update_eq]
    exact ideal_span_update_unit
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.mv_polynomial_var_image i)) S
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (a i)) j h_mem_filter_10 h_specialization
  have h_ideal_span_4 : Z.ideal ⟨V, hV⟩ = Ideal.span (c2.mv_polynomial_var_image '' (S : Set (Fin m))) := by
    rw [h_update_col, ideal_sheaf_data_restriction_span Z hU hV hVU (c.mv_polynomial_var_image '' (S : Set (Fin m))) h_ideal_span_5,
      Set.image_image]
  have h_sheaf_restrict_3 : ideal_sheaf_data_restrict Z V = c2.pullback_ideal S :=
    ideal_sheaf_data_from_span hV c2 Z S h_ideal_span_4
  have h_ideal_8 : H.ideal ⟨V, hV⟩
      = Ideal.span (c2.mv_polynomial_var_image '' ((({j} : Finset (Fin m))) : Set (Fin m))) := by
    rw [Finset.coe_singleton, Set.image_singleton,
      ideal_sheaf_data_restriction_span H hU hV hVU ({c'.mv_polynomial_var_image ring_int_embedding} : Set Γ(X, U)) ideal_sheaf_pushforward_2,
      Set.image_singleton, ha, ← h_extra_68]
  have h_restrict_eq_2 : ideal_sheaf_data_restrict H V = c2.pullback_ideal {j} :=
    ideal_sheaf_data_from_span hV c2 H {j} h_ideal_8
  have frobenius_approx_unique : ∀ (i : ℕ) (hi : i < N.length) (t : Fin m), approximation_step_frobenius_approximation_convergence i = some t →
      ideal_sheaf_data_restrict (N[i]'hi) V = c2.pullback_ideal {t} := by
    intro i hi t hlt
    have main_theorem_conjugation_vanishing : t ≠ j := by
      intro hcon
      exact h_last_obtained i hi (by rw [hlt, hcon])
    have h_decomposition_4 : ideal_sheaf_data_restrict (N[i]'hi) U = c.pullback_ideal {t} := (almost_every i hi).2 t hlt
    have h_ideal_vanishes : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.mv_polynomial_var_image t} : Set Γ(X, U)) :=
      ideal_sheaf_data_single_generator hU c (N[i]'hi) t h_decomposition_4
    have ideal_comap_mem : (N[i]'hi).ideal ⟨V, hV⟩
        = Ideal.span (c2.mv_polynomial_var_image '' ((({t} : Finset (Fin m))) : Set (Fin m))) := by
      rw [Finset.coe_singleton, Set.image_singleton, h_subspace_bound_2 t main_theorem_conjugation_vanishing,
        ideal_sheaf_data_restriction_span (N[i]'hi) hU hV hVU ({c.mv_polynomial_var_image t} : Set Γ(X, U)) h_ideal_vanishes,
        Set.image_singleton]
    exact ideal_sheaf_data_from_span hV c2 (N[i]'hi) {t} ideal_comap_mem
  have h_approx_none : ∀ (i : ℕ) (hi : i < N.length), approximation_step_frobenius_approximation_convergence i = none →
      ideal_sheaf_data_restrict (N[i]'hi) V = ⊤ := by
    intro i hi hn
    exact section_top_restriction_top (N[i]'hi) hVU ((almost_every i hi).1 hn)
  obtain ⟨witness_tuple, h_triple_5, third_component_6⟩ :
      ∃ coordinate_cell : ℕ → Option (Fin m), coordinate_cell 0 = some j ∧ ∀ i : ℕ, coordinate_cell (i + 1) = approximation_step_frobenius_approximation_convergence i :=
    ⟨fun i => if i = 0 then some j else approximation_step_frobenius_approximation_convergence (i - 1), by simp, fun i => by simp⟩
  refine ⟨V, hxV, m, c2, witness_tuple, S, ?_, ?_, ?_, h_sheaf_restrict_3⟩
  · intro i hi i' hi' t h1 h2
    rcases i with _ | choice_I2_lower_bound
    · rcases i' with _ | h_alpha_bound_2
      · rfl
      · exfalso
        rw [h_triple_5] at h1
        rw [third_component_6 h_alpha_bound_2] at h2
        have hb : h_alpha_bound_2 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        exact h_last_obtained h_alpha_bound_2 hb (h2.trans h1.symm)
    · rcases i' with _ | h_alpha_bound_2
      · exfalso
        rw [h_triple_5] at h2
        rw [third_component_6 choice_I2_lower_bound] at h1
        have hb : choice_I2_lower_bound < N.length := by
          simp only [List.length_cons] at hi
          omega
        exact h_last_obtained choice_I2_lower_bound hb (h1.trans h2.symm)
      · rw [third_component_6 choice_I2_lower_bound] at h1
        rw [third_component_6 h_alpha_bound_2] at h2
        have hb1 : choice_I2_lower_bound < N.length := by
          simp only [List.length_cons] at hi
          omega
        have hb2 : h_alpha_bound_2 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        have hee := h_frobenius_conv choice_I2_lower_bound h_alpha_bound_2 hb1 hb2 t h1 h2
        omega
  · intro i hi hn
    rcases i with _ | choice_I2_lower_bound
    · rw [h_triple_5] at hn
      exact absurd hn (Option.some_ne_none j)
    · rw [third_component_6 choice_I2_lower_bound] at hn
      have hb : choice_I2_lower_bound < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact h_approx_none choice_I2_lower_bound hb hn
  · intro i hi t hs
    rcases i with _ | choice_I2_lower_bound
    · rw [h_triple_5] at hs
      have main_theorem_conjugation_vanishing : t = j := (Option.some.inj hs).symm
      subst main_theorem_conjugation_vanishing
      exact h_restrict_eq_2
    · rw [third_component_6 choice_I2_lower_bound] at hs
      have hb : choice_I2_lower_bound < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact frobenius_approx_unique choice_I2_lower_bound hb t hs

end ideal_sheaf_smooth_resolution
