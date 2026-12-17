import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_filter_shift
import Background.ideal_sheaf_support_7
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.colon_ideal_sheaf
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.ideal_sheaf_tower_2
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.ideal_sheaf_tower
import Background.tower_ideal_inequality
import Background.ideal_sheaf_comap_membership
import Background.ideal_sheaf_boundary_2
import Background.iterated_open_set_scheme
import Background.ideal_sheaf_smooth_tower
import Background.list_index_shift
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem comap_top_iff_top {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro h
    have h2 : J.comap (e.inv ≫ e.hom) = (J.comap e.hom).comap e.inv := by
      rw [Scheme.IdealSheafData.comap_comp]
    rw [e.inv_hom_id, Scheme.IdealSheafData.comap_id, h,
      Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · rintro rfl
    exact Scheme.IdealSheafData.comap_top ..

private theorem product_top_in_list {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D = ⊤) (E : List X.IdealSheafData) :
    filter_non_top_ideals_ideal_sheaf_smooth_resolution (D :: E) = filter_non_top_ideals_ideal_sheaf_smooth_resolution E := by
  subst h
  simp [filter_non_top_ideals_ideal_sheaf_smooth_resolution]

private theorem normalize_cons_nontrivial {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D ≠ ⊤) (E : List X.IdealSheafData) :
    filter_non_top_ideals_ideal_sheaf_smooth_resolution (D :: E) = D :: filter_non_top_ideals_ideal_sheaf_smooth_resolution E := by
  simp [filter_non_top_ideals_ideal_sheaf_smooth_resolution, h]

theorem normalize_commutes_with_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (E : List Y.IdealSheafData) :
    filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map (fun D => D.comap e.hom) E) =
      List.map (fun D => D.comap e.hom) (filter_non_top_ideals_ideal_sheaf_smooth_resolution E) := by
  induction E with
  | nil => simp [filter_non_top_ideals_ideal_sheaf_smooth_resolution]
  | cons D E ih =>
    by_cases h : D = ⊤
    · have h' : D.comap e.hom = ⊤ := (comap_top_iff_top e D).mpr h
      simp only [List.map_cons, product_top_in_list h,
        product_top_in_list h', ih]
    · have h' : D.comap e.hom ≠ ⊤ := fun hc => h ((comap_top_iff_top e D).mp hc)
      simp only [List.map_cons, normalize_cons_nontrivial h,
        normalize_cons_nontrivial h', ih]

private theorem normalize_append {Y : Scheme.{u}} (A B : List Y.IdealSheafData) :
    filter_non_top_ideals_ideal_sheaf_smooth_resolution (A ++ B) = filter_non_top_ideals_ideal_sheaf_smooth_resolution A ++ filter_non_top_ideals_ideal_sheaf_smooth_resolution B := by
  simp only [filter_non_top_ideals_ideal_sheaf_smooth_resolution, List.filter_append]

private theorem normalize_cons_congr {Y : Scheme.{u}} (a : Y.IdealSheafData)
    {L L' : List Y.IdealSheafData} (h : filter_non_top_ideals_ideal_sheaf_smooth_resolution L = filter_non_top_ideals_ideal_sheaf_smooth_resolution L') :
    filter_non_top_ideals_ideal_sheaf_smooth_resolution (a :: L) = filter_non_top_ideals_ideal_sheaf_smooth_resolution (a :: L') := by
  by_cases ha : a = ⊤
  · rw [product_top_in_list ha L, product_top_in_list ha L']
    exact h
  · rw [normalize_cons_nontrivial ha L, normalize_cons_nontrivial ha L', h]

private theorem normalize_map_idempotent {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (E : List X.IdealSheafData) :
    filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map f E) = filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map f (filter_non_top_ideals_ideal_sheaf_smooth_resolution E)) := by
  induction E with
  | nil => simp [filter_non_top_ideals_ideal_sheaf_smooth_resolution]
  | cons a E ih =>
    by_cases ha : a = ⊤
    · have h1 : filter_non_top_ideals_ideal_sheaf_smooth_resolution (a :: E) = filter_non_top_ideals_ideal_sheaf_smooth_resolution E := product_top_in_list ha E
      have h2 : f a = ⊤ := by rw [ha]; exact hf
      have h3 : filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map f (a :: E)) = filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map f E) := by
        rw [List.map_cons]
        exact product_top_in_list h2 (List.map f E)
      rw [h1, h3]
      exact ih
    · have h1 : filter_non_top_ideals_ideal_sheaf_smooth_resolution (a :: E) = a :: filter_non_top_ideals_ideal_sheaf_smooth_resolution E := normalize_cons_nontrivial ha E
      rw [h1]
      simp only [List.map_cons]
      exact normalize_cons_congr (f a) ih

theorem normalize_map_append_singleton_congr {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (D : Y.IdealSheafData)
    (E E' : List X.IdealSheafData) (h : filter_non_top_ideals_ideal_sheaf_smooth_resolution E = filter_non_top_ideals_ideal_sheaf_smooth_resolution E') :
    filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map f E ++ [D]) = filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map f E' ++ [D]) := by
  rw [normalize_append (List.map f E) [D], normalize_append (List.map f E') [D],
    normalize_map_idempotent f hf E, normalize_map_idempotent f hf E', h]

namespace ideal_sheaf_boundary_tower

theorem kernel_le_center (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) ≤
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t := by
  have hlt : t < s.toblowup_sequence.length := ht
  have hc := center_eq_comap_of_support T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t hlt
  rw [hc, ideal_sheaf_data_comap_eq_kernel]
  exact Scheme.Hom.le_ker_comp _ _

structure inductive_invariant_structure (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) (t : ℕ) : Prop where
  h_mult_bound_3 : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l i).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)
  idx_lt : j < ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).length
  derivation_polynomial_eval_valuation_bound : ∀ [inst_locally_of_finite_type : AlgebraicGeometry.LocallyOfFiniteType
        (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      iterated_integral_closure T.base (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) n
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t) ≤
        ⨆ l ≤ n, iterate_colon_ideal_sheaf T.base
          (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)) (n - l)
          (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t)
  h_invariant_2 :
    filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map (fun D => D.comap (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j)) =
      filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map (fun D => D.comap (span_power T j hj I₀ E₀ s U₀ t).ι) (s.boundary t))
  tale_covering_condition_2 : tale_covering_condition (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t)
  boundary_eq_3 : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t)[j]'idx_lt =
      Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)
  smooth_2 :
    AlgebraicGeometry.Smooth (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)

namespace inductive_invariant_structure

theorem divisibility_from_inductive_step {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition}
    {U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens} {t : ℕ}
    (hinv : inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ t) :
    ∀ i < t, ∃ B : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult i).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := hinv.h_mult_bound_3 0 (Nat.zero_le _) i hi
  refine ⟨B, ?_⟩
  have h0 : truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr 0 i =
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult i :=
    step_zero_equals_center hres hno T j hj I₀ E₀ s hpr i
  simp only [Nat.sub_zero] at hB
  rw [hB, h0]

private theorem comap_composition_square {X A A' B : Scheme.{u}} (ι : A' ⟶ A) (p : A ⟶ X)
    (q : A' ⟶ B) (e : B ⟶ X) (I : X.IdealSheafData) (hsq : ι ≫ p = q ≫ e) :
    (I.comap p).comap ι = (I.comap e).comap q := by
  rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp]

private theorem comap_unique_lift {A A' B B' : Scheme.{u}} (m : ℕ)
    (π : B ⟶ A) (mem_A_of : A' ⟶ A) (ιB : B' ⟶ B) (ρ : B' ⟶ A')
    (C J : A.IdealSheafData) (J' : B.IdealSheafData)
    (c derivation_ideal_power : A'.IdealSheafData) (h_ideal_sheaf_data_4 : B'.IdealSheafData)
    (hsq : ιB ≫ π = ρ ≫ mem_A_of)
    (center_eq_comap_3 : C.comap mem_A_of = c)
    (decay_bounds : J.comap mem_A_of = derivation_ideal_power)
    (house_pow_le_pow_house : ideal_sheaf_data_comap π C ^ m * J' = J.comap π)
    (hsucc : ideal_sheaf_data_comap ρ c ^ m * h_ideal_sheaf_data_4 = derivation_ideal_power.comap ρ)
    (h_locally_principal_4 : locally_principal_ideal (ideal_sheaf_data_comap ρ c)) :
    J'.comap ιB = h_ideal_sheaf_data_4 := by
  have h_extra_49 : (ideal_sheaf_data_comap π C).comap ιB = ideal_sheaf_data_comap ρ c := by
    rw [ideal_sheaf_data_comap_eq, ideal_sheaf_data_comap_eq, ← Scheme.IdealSheafData.comap_comp, hsq,
      Scheme.IdealSheafData.comap_comp, center_eq_comap_3]
  have v_le_bound_expr : ideal_sheaf_data_comap ρ c ^ m * J'.comap ιB = ideal_sheaf_data_comap ρ c ^ m * h_ideal_sheaf_data_4 := by
    rw [hsucc, ← h_extra_49, ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_mul,
      house_pow_le_pow_house, ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp, decay_bounds]
  exact (h_locally_principal_4.pow m).ideal_sheaf_mul_cancellation_eq v_le_bound_expr

private theorem tower_ideal_comap_eq_target
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) :
    t ≤ s.length →
    (∀ i < t, ∃ B : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult i).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)) →
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  induction t with
  | zero =>
      intro _ _
      have hs0 : s.stratum_inclusion 0 = s.isoZero.hom := by
        rw [← scheme_tower.shift_proj_eq_original_proj s.toblowup_sequence 0, scheme_tower.proj_zero_2,
          scheme_tower.shift_iso_zero_eq_original_iso_zero]
      have hsq := (proj_compatibility_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr 0).trans
        (congrArg (fun f => f ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) hs0)
      have hb := comap_composition_square (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr 0)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj 0) s.isoZero.hom
        (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) I₀ hsq
      rw [scheme_tower.proj_zero_2] at hb
      rw [scheme_tower.iterated_ideal_base_case]
      exact hb.trans s.derivation_closed_ideal_is_zero.symm
  | succ t ih =>
      intro ht log_height_division_bound
      have t_lt_length : t < s.length := Nat.lt_of_succ_le ht
      have decay_bounds := ih (Nat.le_of_lt t_lt_length) (fun i hi => log_height_division_bound i (Nat.lt_succ_of_lt hi))
      have := boundary_morphism_is_closed_immersion hres hno T j hj I₀ E₀ s hpr t
      have center_eq_comap_3 : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).comap
            (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
        rw [boundary_subscheme_center_identity]
        exact ideal_sheaf_data_map_comap_eq _ _
      have house_pow_le_pow_house : ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
              ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t) ^ T.mult *
            (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult (t + 1) =
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
            ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t) :=
        scheme_tower.iterated_ideal_divisibility (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
          (log_height_division_bound t (Nat.lt_succ_self t))
      have blowup_down : normalized_blowup (s.blowup_sequence_step t) (s.center t) :=
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.blowup_map t
          (by rw [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved]; exact t_lt_length)
      exact comap_unique_lift T.mult ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1)) (s.blowup_sequence_step t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult (t + 1))
        (s.center t) (s.ideal t) (s.ideal (t + 1))
        (tower_map_commute_succ hres hno T j hj I₀ E₀ s hpr t) center_eq_comap_3 decay_bounds house_pow_le_pow_house
        (s.tower_index_bound t t_lt_length) (invertible_pullback blowup_down)

theorem comap_kernel_equals_ideal {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition}
    {U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens} {t : ℕ}
    (hinv : inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  tower_ideal_comap_eq_target hres hno T j hj I₀ E₀ s hpr t ht hinv.divisibility_from_inductive_step

theorem ideal_comap_via_open_embedding {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition}
    {U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens} {t : ℕ}
    (hinv : inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
        (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (span_power T j hj I₀ E₀ s U₀ t).ι := by
  refine Eq.trans (Scheme.IdealSheafData.comap_comp ..) ?_
  exact congrArg
    (fun I : (s.toblowup_sequence.blowup_sequence_term t).IdealSheafData =>
      I.comap (span_power T j hj I₀ E₀ s U₀ t).ι)
    (comap_kernel_equals_ideal hinv ht)

theorem center_support_containment {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition}
    {U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens} {t : ℕ}
    (hinv : inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses)
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
    (ht : t < s.length) :
    (↑((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      ideal_sheaf_vanishing_set ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t) T.mult := by
  have ht' : t < s.toblowup_sequence.length := ht
  have h_div_le_self_3 : t ≤ s.length := le_of_lt ht
  have floor_log_pos : 0 < T.mult := hm
  have : AlgebraicGeometry.Smooth (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_2
  have : AlgebraicGeometry.IsClosedImmersion
      (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    lifted_closed_morphism_is_closed_immersion T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have : AlgebraicGeometry.Smooth
      (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) := by
    rw [lifted_morphism_factors_through_structure T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact iterated_open_smooth_morphism T j hj I₀ E₀ s U₀ hV t (le_of_lt ht')
  have hdom := hinv.derivation_polynomial_eval_valuation_bound (T.mult - 1) (Nat.sub_lt floor_log_pos Nat.one_pos)
  have h_ring_hom_log_bound : ∀ l < T.mult,
      truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact tower_ideal_power_inequality_general hres hno T j hj I₀ E₀ s hpr h_u_exists_4 l hl t h_div_le_self_3
      (hinv.divisibility_from_inductive_step) (hinv.h_mult_bound_3 l (le_of_lt hl))
  have hc : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t =
      pushforward_ideal (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toblowup_sequence.center t).comap (span_power T j hj I₀ E₀ s U₀ t).ι) :=
    center_eq_comap_of_support T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht'
  have v_le_bound_expr : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
      (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (span_power T j hj I₀ E₀ s U₀ t).ι :=
    ideal_comap_via_open_embedding hinv h_div_le_self_3
  intro x hx
  rw [hc, closed_immersion_comap_support_image] at hx
  obtain ⟨y, hy0, rfl⟩ := hx
  have hy1 : y ∈ ideal_sheaf_vanishing_set ((s.ideal t).comap (span_power T j hj I₀ E₀ s U₀ t).ι) T.mult :=
    center_support_subset_mult T j hj I₀ E₀ s U₀ hV t ht' hy0
  have hy2 : y ∈ ideal_sheaf_vanishing_set
      (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
        (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)) T.mult := by
    rw [v_le_bound_expr]
    exact hy1
  exact ideal_sheaf_membership_under_comap T.base
    (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
    (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) T.mult hm
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t)
    (fun l => truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t) hdom h_ring_hom_log_bound y hy2

private theorem kernel_closed_immersion_composition {A S P : Scheme.{u}} (g : A ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion g] (f : S ⟶ P) :
    Scheme.Hom.ker (g ≫ f) = Scheme.Hom.ker ((Scheme.Hom.ker g).subschemeι ≫ f) := by
  symm
  rw [← closed_immersion_ker_iso_composed_with_f g, Category.assoc, Scheme.Hom.ker_comp_of_isIso]

private theorem comap_comp_eq_comap_of_iso {A S P : Scheme.{u}} (e : A ≅ S) (f : S ⟶ P)
    (C : A.IdealSheafData) :
    pushforward_ideal (e.hom ≫ f) C = pushforward_ideal f (C.comap e.inv) := by
  have : AlgebraicGeometry.IsClosedImmersion (C.subschemeι ≫ e.hom) := inferInstance
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker (C.subschemeι ≫ e.hom) = C.comap e.inv := by
    rw [← ideal_sheaf_data_comap_eq_kernel]
    exact iso_pushforward_equals_comap_inverse e C
  rw [ideal_sheaf_data_comap_eq_kernel, ideal_sheaf_data_comap_eq_kernel, ← Category.assoc,
    kernel_closed_immersion_composition (C.subschemeι ≫ e.hom) f, existence_of_differentiable_determinant_function]

theorem resolution_step_with_ker_inserted {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition}
    {U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens} {t : ℕ}
    (hinv : inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : subscheme_ideal_sheaf_extension_property.{u}) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses)
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
    (ht : t < s.length) :
    locally_generated_by_chart (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) := by
  have ht' : t < s.toblowup_sequence.length := ht
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_2
  have hci : AlgebraicGeometry.IsClosedImmersion
      (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    lifted_closed_morphism_is_closed_immersion T j hj I₀ E₀ s hres hno hpr U₀ hU t
  obtain ⟨e, he⟩ :
      ∃ e : _ ≅ (Scheme.Hom.ker
          (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subscheme,
        e.hom ≫ (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι =
          lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t :=
    ⟨(closed_immersion_ker_isomorphic_to_source (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).symm,
      closed_immersion_ker_iso_inverse_composed (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)⟩
  have hcomp : e.inv ≫ lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t =
      (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
    calc e.inv ≫ lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t
        = e.inv ≫ (e.hom ≫
            (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι) := by
          rw [he]
      _ = (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
          rw [Iso.inv_hom_id_assoc]
  have h_tale_covering_4 : tale_covering_condition (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) := by
    have h1 := drop_preserves_validity (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) j hinv.idx_lt hinv.tale_covering_condition_2
    rwa [eraseIdx_eq_cons_eraseIdx _ _ hinv.idx_lt, hinv.boundary_eq_3] at h1
  have h_locally_generated : locally_generated_by_chart
      (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((s.toblowup_sequence.center t).comap (span_power T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j)) := by
    rw [lifted_morphism_factors_through_structure T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact relative_property_invariant_under_filter _ _ _ _ hinv.h_invariant_2.symm
      (boundary_condition_preserved_under_pullback T j hj I₀ E₀ s U₀ hV t ht')
  have hq : e.inv ≫ (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      = (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t := by
    rw [← Category.assoc, hcomp]
  have comap_list : List.map (fun D => D.comap e.inv)
        (List.map (fun D => D.comap (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
          (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j))
      = List.map (fun D => D.comap
          (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
          (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro D _
    simp only [Function.comp_apply]
    rw [← Scheme.IdealSheafData.comap_comp, hcomp]
  have h_aux_9 : locally_generated_by_chart
      ((Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      (((s.toblowup_sequence.center t).comap (span_power T j hj I₀ E₀ s U₀ t).ι).comap e.inv)
      (List.map (fun D => D.comap
          (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
        (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j)) := by
    have h2 := covering_property_preserved_under_iso
      (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) e.symm
      ((s.toblowup_sequence.center t).comap (span_power T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j)) h_locally_generated
    rw [← hq, ← comap_list]
    exact h2
  have log_bound := hlift T.base ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t)
      (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) h_tale_covering_4
      (((s.toblowup_sequence.center t).comap (span_power T j hj I₀ E₀ s U₀ t).ι).comap e.inv) h_aux_9
  have h_zero_locus_prop := comap_comp_eq_comap_of_iso e
      (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι
      ((s.toblowup_sequence.center t).comap (span_power T j hj I₀ E₀ s U₀ t).ι)
  rw [he] at h_zero_locus_prop
  rw [← h_zero_locus_prop, ← center_eq_comap_of_support T j hj I₀ E₀ s hres hno hpr U₀ hU hm
    hsupp t ht'] at log_bound
  exact log_bound

theorem ideal_containment_without_ker {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition}
    {U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens} {t : ℕ}
    (hinv : inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : subscheme_ideal_sheaf_extension_property.{u}) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses)
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
    (ht : t < s.length) :
    locally_generated_by_chart (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) := by
  refine insert_preserves_relation_to_element _ _ _ j hinv.idx_lt ?_
  rw [eraseIdx_eq_cons_eraseIdx _ j hinv.idx_lt, hinv.boundary_eq_3]
  exact resolution_step_with_ker_inserted hinv hlift hm hV hU hsupp ht

theorem existence_of_lift_ideal
    {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition}
    {U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens} {t : ℕ}
    (hinv : inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t) := by
  by_cases hlm : l < T.mult
  · have h_noetherian_adjoin : AlgebraicGeometry.IsNoetherian
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      chain_objects_noetherian hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
    have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
      hinv.smooth_2
    have h_div_le_self_3 : t ≤ s.length := le_of_lt ht
    have house_pow_le_pow_house : truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t ^ (T.mult - l) :=
      tower_ideal_power_inequality_general hres hno T j hj I₀ E₀ s hpr h_u_exists_4 l hlm t h_div_le_self_3
        hinv.divisibility_from_inductive_step (hinv.h_mult_bound_3 l hl)
    have hcs := smooth_ideal_power_containment T.base
      (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t) l T.mult hlm house_pow_le_pow_house
    have hsub := center_support_containment hinv h_u_exists_4 hm hV hU hsupp ht
    have hle : truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t ≤
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
      smooth_ideal_power_from_list (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
        (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t)
        (ideal_containment_without_ker hinv hlift hm hV hU hsupp ht) (T.mult - l)
        (fun x hx => hcs (hsub hx))
    have hlen : t < (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).length := by
      rw [boundary_subscheme_length_preserved hres hno T j hj I₀ E₀ s hpr]
      exact ht
    obtain ⟨B, hB, -⟩ := comap_factorization_exists_unique_flat
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t) (T.mult - l)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).blowup_map t hlen) hle
    exact ⟨B, hB⟩
  · refine ⟨(truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t).comap
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, pow_zero, one_mul]

theorem ideal_power_bound_blowup_smoothness_induction {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition}
    {U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens} {t : ℕ}
    (hinv : inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t ≤
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_2
  refine smooth_ideal_power_from_list (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
    (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t)
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t)
    (ideal_containment_without_ker hinv hlift hm hV hU hsupp ht) (T.mult - l) ?_
  by_cases hlm : l < T.mult
  · have h_div_le_self_3 : t ≤ s.length := le_of_lt ht
    have house_pow_le_pow_house : truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t ^ (T.mult - l) :=
      tower_ideal_power_inequality_general hres hno T j hj I₀ E₀ s hpr h_u_exists_4 l hlm t h_div_le_self_3
        hinv.divisibility_from_inductive_step (hinv.h_mult_bound_3 l hl)
    have hcs := smooth_ideal_power_containment T.base
      (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t) l T.mult hlm house_pow_le_pow_house
    have hsub := center_support_containment hinv h_u_exists_4 hm hV hU hsupp ht
    exact fun x hx => hcs (hsub hx)
  · have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, ideal_sheaf_vanishing_zero]
    exact Set.subset_univ _

end inductive_invariant_structure

theorem base_case_invertibility (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (h_disjoint_surj_2 : tale_covering_condition T.stratum_inclusion E₀) (h_j_le_e : j < E₀.length)
    (exists_index_x : E₀[j]'h_j_le_e = Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map
          (fun D => D.comap (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
        filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map (fun D => D.comap U₀.ι) (s.boundary 0))) :
    inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ 0 := by
  have h_smooth_29 : AlgebraicGeometry.Smooth T.stratum_inclusion := inferInstance
  have h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := inferInstance
  have hps : truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr 0 = T.stratum_inclusion :=
    base_map_of_zeroth_section hres hno T j hj I₀ E₀ s hpr
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ 0 = E₀ :=
    initial_step_preserves_list hres hno T j hj I₀ E₀ s hpr
  have hidx : j < ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ 0).length := by
    rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact h_j_le_e
  have moller_character_formula : iterated_integral_closure T.base T.stratum_inclusion 0 I₀ = I₀ := by
    have h1 := iterate_ideal_sheaf_op_unfold T.base T.stratum_inclusion I₀ 1
    have h2 := iterate_ideal_sheaf_op_one T.base T.stratum_inclusion I₀
    rw [h1, Nat.sub_self] at h2
    exact h2
  have diagram_commutes : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult 0 = I₀ := by
    have e1 := step_zero_equals_center hres hno T j hj I₀ E₀ s hpr 0
    have e2 := base_change_at_zero hres hno T j hj I₀ E₀ s hpr 0
    rw [e2, moller_character_formula] at e1
    exact e1.symm
  refine
    { h_mult_bound_3 := ?_
      idx_lt := hidx
      derivation_polynomial_eval_valuation_bound := ?_
      h_invariant_2 := ?_
      tale_covering_condition_2 := ?_
      boundary_eq_3 := ?_
      smooth_2 := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro h_intro_80 n _
    have jacobian_eq_2 := @construction_independent_of_point T.base _ _
      (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr 0) T.stratum_inclusion h_intro_80 h_locally_finite_type_8 hps n I₀
    have key : iterated_integral_closure T.base (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr 0) n
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult 0) =
        truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr n 0 := by
      rw [diagram_commutes]
      exact jacobian_eq_2.trans (base_change_at_zero hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_trans (le_of_eq key) (le_iSup_of_le n (le_iSup_of_le le_rfl (le_of_eq ?_)))
    simp only [Nat.sub_self, iterate_colon_zero]
  · rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
    exact hcmp
  · rw [hps, homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
    exact h_disjoint_surj_2
  · revert hidx
    rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
    intro h
    exact exists_index_x
  · rw [hps]
    exact h_smooth_29

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
