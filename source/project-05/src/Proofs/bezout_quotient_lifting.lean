module
public import Proofs.universal_mapping_property
public import Proofs.graded_functor_construction
public import Proofs.homogeneous_poly_factorization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace bezout_ideal_quotient_lifting

def open_set_ideal {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span (insert (MvPolynomial.X b - 1) (Set.range σ))

def eliminate_var {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type} [CommRing R]
    [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0) :
    MvPolynomial (Fin (n + 1)) k ⧸ open_set_ideal σ b →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    have hle : open_set_ideal σ b ≤ RingHom.ker (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] R) := by
      rw [open_set_ideal, Ideal.span_le]
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact RingHom.mem_ker.2 (by simp [hxb])
      · exact RingHom.mem_ker.2 (hx j)
    exact RingHom.mem_ker.1 (hle ha)

theorem quotient_lift_evaluates_to_aeval {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type}
    [CommRing R] [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0)
    (p : MvPolynomial (Fin (n + 1)) k) : eliminate_var σ b x hxb hx (Ideal.Quotient.mk _ p) = aeval x p :=
  rfl

theorem quotient_mk_xb_eq_one_and_sigma_vanishes {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    (Ideal.Quotient.mk (open_set_ideal σ b) (MvPolynomial.X b) = 1) ∧
      ∀ j, aeval (fun l => Ideal.Quotient.mk (open_set_ideal σ b) (MvPolynomial.X l)) (σ j) = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · rw [← map_one (Ideal.Quotient.mk (open_set_ideal σ b)), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [← covering_data_structure_derivation_height_main.aeval_quotient_commutes, aeval_X_left_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

theorem surjective_onto_interval {T : functor_structure ρ} (hT : ∀ j, T.chart_covering_bijection j) {t : ℕ} (E : functor_with_localization_lift T t)
    (b : Fin (r + 1)) : ∃ (m : ℕ) (g a : Fin m → MvPolynomial (Fin (r + 1)) k),
      (∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
        ∑ i, aeval x (a i) * aeval x (g i) = 1) ∧
      ∀ i (R : Type) [CommRing R] [Algebra k R] (P : T.tree_truncation_data R) (x : Fin (r + 1) → R), T.extended_graph_type P b x →
        IsUnit (aeval x (g i)) → ∃ Q : E.tree_truncation_data R, E.proj Q = P := by
  classical
  obtain ⟨h_sum_extension, hx₀⟩ := quotient_mk_xb_eq_one_and_sigma_vanishes ρ b
  obtain ⟨P₀, hP₀⟩ := T.existence_of_specialization_graded_lifts_homogeneous (hT b) h_sum_extension hx₀
  obtain ⟨s, hs, hQ⟩ := E.lift P₀
  obtain ⟨t', height_one_spectrum_of_maximal, height_eq_one_when_in_ring⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hs)
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 height_eq_one_when_in_ring
  let e := t'.equivFin
  refine ⟨t'.card, fun i => (Ideal.Quotient.mk_surjective (e.symm i).1).choose,
    fun i => (Ideal.Quotient.mk_surjective (c (e.symm i))).choose, ?_, ?_⟩
  · intro R _ _ x hxb hx
    have key : ∀ p, aeval x p = eliminate_var ρ b x hxb hx (Ideal.Quotient.mk _ p) := fun p => rfl
    simp only [key, (Ideal.Quotient.mk_surjective _).choose_spec]
    rw [← map_one (eliminate_var ρ b x hxb hx), ← hc, map_sum]
    simp only [smul_eq_mul, map_mul]
    exact Fintype.sum_equiv e.symm _ _ fun i => rfl
  · intro i R _ _ P x hx hu
    obtain ⟨hxb, h_fun_eq⟩ := T.valuation_condition_equiv_invariance hx
    obtain ⟨Q, hQ'⟩ := hQ _ (height_one_spectrum_of_maximal (e.symm i).2)
    have homogeneous_form_eval_diophantine_approximation_main_2 : IsUnit (eliminate_var ρ b x hxb h_fun_eq (e.symm i).1) := by
      rw [← (Ideal.Quotient.mk_surjective (e.symm i).1).choose_spec, quotient_lift_evaluates_to_aeval]
      exact hu
    let φ := IsLocalization.Away.liftAlgHom (S := Localization.Away (e.symm i).1) _ homogeneous_form_eval_diophantine_approximation_main_2
    have hφ : φ.comp (IsScalarTower.toAlgHom k _ (Localization.Away (e.symm i).1)) =
        eliminate_var ρ b x hxb h_fun_eq := by
      ext a
      simp [φ, IsLocalization.Away.liftAlgHom_apply]
    refine ⟨E.map φ Q, ?_⟩
    rw [E.proj_map, hQ', T.map_map, hφ]
    have h := T.divisibility_condition_sigma_equiv (eliminate_var ρ b x hxb h_fun_eq) hP₀
    have hxx : (fun l => eliminate_var ρ b x hxb h_fun_eq (Ideal.Quotient.mk _ (MvPolynomial.X l))) = x :=
      funext fun l => by rw [quotient_lift_evaluates_to_aeval, aeval_X]
    rw [hxx] at h
    exact T.ext h hx

def group_object_instance (F : covering_data_structure_derivation_height_main ρ) (hρ : aeval_scaling_coefficients ρ) {T : functor_structure ρ} (hT : ∀ j, T.chart_covering_bijection j) {t : ℕ}
    (E : functor_with_localization_lift T t) : functor_with_localization_lift (F.group hρ T hT) t where
  tree_truncation_data := E.tree_truncation_data
  group := E.group
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  proj := E.proj
  proj_map := E.proj_map
  normalized_weyl_element := E.normalized_weyl_element
  functor_lift := E.functor_lift
  injective_weyl_element h := E.injective_weyl_element h
  exact := E.exact
  lift := E.lift

theorem lifting_criterion_implies_covering_property (F : covering_data_structure_derivation_height_main ρ) (hρ : aeval_scaling_coefficients ρ) {T : functor_structure ρ} (hT : ∀ j, T.chart_covering_bijection j)
    {t : ℕ} (E : functor_with_localization_lift T t)
    (hE : ∀ d (R : Type) [CommRing R] [Algebra k R] (P : T.tree_truncation_data R) (x : Fin (r + 1) → R), T.extended_graph_type P (F.base_change_index d) x →
      IsUnit (aeval x (F.Φ d)) → ∃ Q : E.tree_truncation_data R, E.proj Q = P) :
    (group_object_instance F hρ hT E).universal_mapping_property_condition := by
  intro d
  obtain ⟨h_extra_55, hz⟩ := quotient_mk_xb_eq_one_and_sigma_vanishes F.enumerated_polynomials d
  obtain ⟨P₀, hP₀⟩ := (F.group hρ T hT).existence_of_specialization_graded_lifts_homogeneous trivial h_extra_55 hz
  obtain ⟨-, x, u, hx, hzu⟩ := id hP₀
  have hu : IsUnit (aeval x (F.Φ d)) := IsUnit.of_mul_eq_one_right u (by rw [← hzu d]; exact h_extra_55)
  obtain ⟨Q₀, prod_monic⟩ := hE d _ P₀ x hx hu
  refine ⟨fun R _ _ z => E.map (eliminate_var F.enumerated_polynomials d z.1 z.2.1 z.2.2) Q₀, ?_, ?_⟩
  · intro R _ _ z
    change (F.group hρ T hT).extended_graph_type (E.proj (E.map _ Q₀)) d z.1
    rw [E.proj_map, prod_monic]
    have h := (F.group hρ T hT).divisibility_condition_sigma_equiv (eliminate_var F.enumerated_polynomials d z.1 z.2.1 z.2.2) hP₀
    have z_decomposition : (fun l => eliminate_var F.enumerated_polynomials d z.1 z.2.1 z.2.2 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = z.1 :=
      funext fun l => by rw [quotient_lift_evaluates_to_aeval, aeval_X]
    rw [z_decomposition] at h
    exact h
  · intro R S _ _ _ _ f z y hzy
    change E.map f (E.map _ Q₀) = E.map _ Q₀
    rw [E.map_map]
    have hcomp : f.comp (eliminate_var F.enumerated_polynomials d z.1 z.2.1 z.2.2) = eliminate_var F.enumerated_polynomials d y.1 y.2.1 y.2.2 := by
      apply Ideal.Quotient.algHom_ext k
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, quotient_lift_evaluates_to_aeval, aeval_X, hzy l]
    rw [hcomp]

theorem nonempty_index_type_from_unit_sum {T : functor_structure ρ} {m : Fin (r + 1) → ℕ} (a g : ∀ b, Fin (m b) → MvPolynomial (Fin (r + 1)) k)
    (hga : ∀ b (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
      ∑ i, aeval x (a b i) * aeval x (g b i) = 1) : Nonempty (Σ b, Fin (m b)) := by
  obtain ⟨j, x, hx⟩ := T.cover (0 : T.tree_truncation_data k)
  obtain ⟨hxj, h_fun_eq⟩ := T.valuation_condition_equiv_invariance hx
  have h := hga j k x hxj h_fun_eq
  rcases Nat.eq_zero_or_pos (m j) with h0 | h0
  · haveI : IsEmpty (Fin (m j)) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact absurd h zero_ne_one
  · exact ⟨⟨j, ⟨0, h0⟩⟩⟩

end bezout_ideal_quotient_lifting

theorem functor_with_localization_lift.existence_of_equivalent_reduced_system (hρ : aeval_scaling_coefficients ρ) {T : functor_structure ρ} (hT : ∀ j, T.chart_covering_bijection j) {t : ℕ}
    (X : functor_with_localization_lift T t) :
    ∃ (r₁ n₁ : ℕ) (ρ₁ : Fin n₁ → MvPolynomial (Fin (r₁ + 1)) k) (T₁ : functor_structure ρ₁) (X₁ : functor_with_localization_lift T₁ t)
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.tree_truncation_data R ≃+ X₁.tree_truncation_data R), aeval_scaling_coefficients ρ₁ ∧ (∀ j, T₁.chart_covering_bijection j) ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.tree_truncation_data R),
        φ S (X.map f P) = X₁.map f (φ R P)) ∧ X₁.universal_mapping_property_condition := by
  choose m g a hga hlift using bezout_ideal_quotient_lifting.surjective_onto_interval hT X
  obtain ⟨F, hF⟩ := existence_of_factorization_via_choice hρ g a hga (bezout_ideal_quotient_lifting.nonempty_index_type_from_unit_sum (T := T) a g hga)
  refine ⟨F.r₁, F.num_generating_polys, F.enumerated_polynomials, F.group hρ T hT, bezout_ideal_quotient_lifting.group_object_instance F hρ hT X,
    fun R _ _ => AddEquiv.refl _, F.valuation_preserved_by_map hρ, fun _ => trivial, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  refine bezout_ideal_quotient_lifting.lifting_criterion_implies_covering_property F hρ hT X fun d R _ _ P x hx hu => ?_
  obtain ⟨i, hi⟩ := hF d
  obtain ⟨h, hh⟩ := hi R x (T.valuation_condition_equiv_invariance hx).1
  exact hlift _ i R P x hx (isUnit_of_mul_isUnit_left (hh ▸ hu))

end valuation_height_bounds_4.derivation_height_main
