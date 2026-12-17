import Proofs.scheme_ideal_approximation
import Proofs.graded_away_localization

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.graded_ring_localization

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : auxiliary_polynomial_system_height_bound_transcendence k K)

lemma mem_power_one {v : K} (frame_derivative_formula : v ∈ span_of_y Y) : v ∈ span_of_y Y ^ 1 := by
  rwa [pow_one]

lemma degree_one_component_in_span {w : K} (hw : w ∈ span_of_y Y) (h : w ∈ span_of_y Y ^ 1) :
    DirectSum.of (fun d => ↥(span_of_y Y ^ d)) 1 ⟨w, h⟩ ∈
      Ideal.span (Set.range (mv_polynomial_var_image Y)) := by
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Ideal.subset_span ⟨i, rfl⟩
  | zero =>
    rw [show (⟨0, h⟩ : ↥(span_of_y Y ^ 1)) = 0 from rfl, map_zero]
    exact zero_mem _
  | add x y hx hy h1 h2 =>
    rw [show (⟨x + y, h⟩ : ↥(span_of_y Y ^ 1)) =
      ⟨x, mem_power_one Y hx⟩ + ⟨y, mem_power_one Y hy⟩ from rfl, map_add]
    exact add_mem (h1 _) (h2 _)
  | smul c x hx h1 =>
    rw [show (⟨c • x, h⟩ : ↥(span_of_y Y ^ 1)) = c • ⟨x, mem_power_one Y hx⟩ from rfl,
      ← DirectSum.lof_eq_of k, LinearMap.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h1 _)

lemma product_in_next_power {n : ℕ} {v : K} (frame_derivative_formula : v ∈ span_of_y Y ^ n * span_of_y Y) :
    v ∈ span_of_y Y ^ (n + 1) := by
  rwa [pow_succ]

lemma degree_n_plus_one_in_span (n : ℕ) {v : K} (frame_derivative_formula : v ∈ span_of_y Y ^ (n + 1)) :
    DirectSum.of (fun d => ↥(span_of_y Y ^ d)) (n + 1) ⟨v, frame_derivative_formula⟩ ∈
      Ideal.span (Set.range (mv_polynomial_var_image Y)) := by
  have hv' : v ∈ span_of_y Y ^ n * span_of_y Y := by rwa [← pow_succ]
  refine Submodule.mul_induction_on' (C := fun v frame_derivative_formula =>
    DirectSum.of (fun d => ↥(span_of_y Y ^ d)) (n + 1) ⟨v, product_in_next_power Y frame_derivative_formula⟩ ∈
      Ideal.span (Set.range (mv_polynomial_var_image Y))) ?_ ?_ hv'
  · intro u hu w hw
    have e : DirectSum.of (fun d => ↥(span_of_y Y ^ d)) (n + 1)
        ⟨u * w, product_in_next_power Y (Submodule.mul_mem_mul hu hw)⟩ =
        DirectSum.of _ n ⟨u, hu⟩ * DirectSum.of _ 1 ⟨w, mem_power_one Y hw⟩ := by
      rw [DirectSum.of_mul_of]
      rfl
    rw [e]
    exact Ideal.mul_mem_left _ _ (degree_one_component_in_span Y hw _)
  · intro x hx y hy h1 h2
    rw [show (⟨x + y, product_in_next_power Y (add_mem hx hy)⟩ : ↥(span_of_y Y ^ (n + 1))) =
      ⟨x, product_in_next_power Y hx⟩ + ⟨y, product_in_next_power Y hy⟩ from rfl, map_add]
    exact add_mem h1 h2

lemma irrelevant_ideal_in_span :
    (HomogeneousIdeal.irrelevant (limit_value_degree_bound Y)).toIdeal ≤ Ideal.span (Set.range (mv_polynomial_var_image Y)) := by
  classical
  intro a ha
  have ha' := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha
  rw [GradedRing.proj_apply] at ha'
  rw [← DirectSum.sum_support_decompose (limit_value_degree_bound Y) a]
  refine Ideal.sum_mem _ fun i _ => ?_
  cases i with
  | zero => rw [ha']; exact zero_mem _
  | succ n =>
    obtain ⟨v, frame_derivative_formula⟩ := exists_direct_sum_of_mem_degree_component Y (DirectSum.decompose (limit_value_degree_bound Y) a (n + 1)).2
    rw [frame_derivative_formula]
    exact degree_n_plus_one_in_span Y n v.2

def alg_hom_composite : Proj (limit_value_degree_bound Y) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (limit_value_degree_bound Y) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (limit_value_degree_bound Y 0)))

def spec_to_proj_away_map (b : Fin (Y.M + 1)) : Spec (CommRingCat.of (Y.local_deriv_bound b)) ⟶ Proj (limit_value_degree_bound Y) :=
  Spec.map (CommRingCat.ofHom (ring_equiv_away_mvPolynomial Y b).toRingHom) ≫
    Proj.awayι (limit_value_degree_bound Y) (mv_polynomial_var_image Y b) (xi_l_in_extended_set Y b) one_pos

instance (b : Fin (Y.M + 1)) : IsIso (Spec.map (CommRingCat.ofHom (ring_equiv_away_mvPolynomial Y b).toRingHom)) := by
  have : IsIso (CommRingCat.ofHom (ring_equiv_away_mvPolynomial Y b).toRingHom) :=
    (ring_equiv_away_mvPolynomial Y b).toCommRingCatIso.isIso_hom
  infer_instance

lemma eval_from_zero_ring_hom_eq {f : graded_direct_sum_type Y} (h0 : gen_element_of_index_schanuel_main_existence Y f ≠ 0) (a : limit_value_degree_bound Y 0) :
    to_polynomial Y h0 (fromZeroRingHom (limit_value_degree_bound Y) _ a) = gen_element_of_index_schanuel_main_existence Y a := by
  rw [to_polynomial, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have : (fromZeroRingHom (limit_value_degree_bound Y) (Submonoid.powers f) a).val =
      algebraMap (graded_direct_sum_type Y) (Localization.Away f) a := by
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  rw [this, IsLocalization.lift_eq]
  rfl

lemma spec_map_composition_away_identity (b : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Y.local_deriv_bound b).val.toRingHom) ≫ spec_to_proj_away_map Y b =
      Spec.map (CommRingCat.ofHom (away_to_function_field_ring_hom Y b)) ≫
        Proj.awayι (limit_value_degree_bound Y) (mv_polynomial_var_image Y b) (xi_l_in_extended_set Y b) one_pos := by
  rw [spec_to_proj_away_map, ← Category.assoc, ← Spec.map_comp]
  rfl

lemma product_of_x_b_x_c_nonzero (b c : Fin (Y.M + 1)) : gen_element_of_index_schanuel_main_existence Y (mv_polynomial_var_image Y b * mv_polynomial_var_image Y c) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero (x_b_nonzero Y b) (x_b_nonzero Y c)

lemma away_composition_independent_of_index (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (away_to_function_field_ring_hom Y b)) ≫
        Proj.awayι (limit_value_degree_bound Y) (mv_polynomial_var_image Y b) (xi_l_in_extended_set Y b) one_pos =
      Spec.map (CommRingCat.ofHom (away_to_function_field_ring_hom Y c)) ≫
        Proj.awayι (limit_value_degree_bound Y) (mv_polynomial_var_image Y c) (xi_l_in_extended_set Y c) one_pos := by
  have e1 := away_map_compat Y (xi_l_in_extended_set Y b) (xi_l_in_extended_set Y c) rfl (x_b_nonzero Y b)
    (product_of_x_b_x_c_nonzero Y b c)
  have e2 := away_map_compat Y (xi_l_in_extended_set Y c) (xi_l_in_extended_set Y b) (mul_comm _ _)
    (x_b_nonzero Y c)
    (product_of_x_b_x_c_nonzero Y b c)
  rw [show away_to_function_field_ring_hom Y b = _ from e1.symm, show away_to_function_field_ring_hom Y c = _ from e2.symm,
    CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

lemma away_localization_elem_ratio (b c : Fin (Y.M + 1)) :
    ring_equiv_away_mvPolynomial Y b (Away.isLocalizationElem (xi_l_in_extended_set Y b) (xi_l_in_extended_set Y c)) =
      ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ := by
  apply Subtype.ext
  rw [away_ring_equiv_coe, away_to_field_hom_mk_formula]
  simp

theorem proj_to_spec_satisfies_scheme_covering : ring_aut_extension_structure Y (alg_hom_composite Y) := by
  refine ⟨spec_to_proj_away_map Y, Spec.map (CommRingCat.ofHom (away_to_function_field_ring_hom Y 0)) ≫
    Proj.awayι (limit_value_degree_bound Y) (mv_polynomial_var_image Y 0) (xi_l_in_extended_set Y 0) one_pos, fun b => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [spec_to_proj_away_map]
    infer_instance
  · rw [spec_to_proj_away_map, alg_hom_composite, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    ext r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, away_ring_equiv_coe, eval_from_zero_ring_hom_eq, Subalgebra.coe_algebraMap]
    rw [SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]
  · rw [spec_map_composition_away_identity, away_composition_independent_of_index Y b 0]
  · intro z
    have hz : z ∈ ⨆ b, Proj.basicOpen (limit_value_degree_bound Y) (mv_polynomial_var_image Y b) := by
      rw [Proj.iSup_basicOpen_eq_top _ _ (irrelevant_ideal_in_span Y)]
      trivial
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    rw [← Proj.opensRange_awayι _ _ (xi_l_in_extended_set Y b) one_pos] at hb
    obtain ⟨p, rfl⟩ := hb
    obtain ⟨q, rfl⟩ :=
      (Spec.map (CommRingCat.ofHom (ring_equiv_away_mvPolynomial Y b).toRingHom)).homeomorph.surjective p
    exact ⟨b, q, rfl⟩
  · intro b c q
    have hr : Set.range (spec_to_proj_away_map Y c).base =
        (Proj.basicOpen (limit_value_degree_bound Y) (mv_polynomial_var_image Y c) : Set (Proj (limit_value_degree_bound Y))) := by
      ext y
      constructor
      · rintro ⟨q', rfl⟩
        rw [← Proj.opensRange_awayι _ _ (xi_l_in_extended_set Y c) one_pos]
        exact ⟨_, rfl⟩
      · intro hy
        rw [← Proj.opensRange_awayι _ _ (xi_l_in_extended_set Y c) one_pos] at hy
        obtain ⟨p, rfl⟩ := hy
        obtain ⟨q', rfl⟩ :=
          (Spec.map (CommRingCat.ofHom (ring_equiv_away_mvPolynomial Y c).toRingHom)).homeomorph.surjective p
        exact ⟨q', rfl⟩
    have key := SetLike.ext_iff.mp (Proj.awayι_preimage_basicOpen (limit_value_degree_bound Y) (xi_l_in_extended_set Y b) one_pos
      (xi_l_in_extended_set Y c) one_pos) ((Spec.map (CommRingCat.ofHom (ring_equiv_away_mvPolynomial Y b).toRingHom)).base q)
    change (spec_to_proj_away_map Y b).base q ∈ Set.range (spec_to_proj_away_map Y c).base ↔ _
    rw [hr, ← away_localization_elem_ratio]
    exact key.trans ((PrimeSpectrum.mem_basicOpen _ _).trans Iff.rfl)

end bounded_height_framework.main_multivariable_approximation.graded_ring_localization

namespace bounded_height_framework.main_multivariable_approximation

theorem existence_of_scheme_covering_main_multivariable_approximation_2 : existence_of_scheme_covering_main_multivariable_approximation_3 := fun _ _ _ _ _ Y =>
  ⟨_, graded_ring_localization.alg_hom_composite Y, graded_ring_localization.proj_to_spec_satisfies_scheme_covering Y⟩

end bounded_height_framework.main_multivariable_approximation
