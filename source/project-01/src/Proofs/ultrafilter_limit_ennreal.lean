module

public import Proofs.quantale_enriched_category

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_completeness
universe u
open matroid_structure_entropy_decomposition_determinant_2

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def ultrafilter_limit_ennreal (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem ultrafilter_limit_tendsto_ultrafilter_limit_completeness (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (ultrafilter_limit_ennreal 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem ultrafilter_limit_constant (c : ℝ≥0∞) : ultrafilter_limit_ennreal 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 _) tendsto_const_nhds

theorem ultrafilter_limit_additive (a b : I → ℝ≥0∞) : ultrafilter_limit_ennreal 𝒰 (fun i => a i + b i) = ultrafilter_limit_ennreal 𝒰 a + ultrafilter_limit_ennreal 𝒰 b :=
  tendsto_nhds_unique (ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 _) ((ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 a).add (ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 b))

variable (M : I → distance_structure_entropy_decomposition_determinant.{u} R)

def product_ultra_cauchy_distance {ι : Type} [Fintype ι] (X Y : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2).Sub ι) : ℝ≥0∞ :=
  ultrafilter_limit_ennreal 𝒰 fun i => (M i).rel (piLift_sections X i) (piLift_sections Y i)

theorem product_ultra_cauchy_via_lifted (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    product_ultra_cauchy_distance 𝒰 M (pi_submodule_lift_algebraic_endomorphism_submodule S) (pi_submodule_lift_algebraic_endomorphism_submodule T) = ultrafilter_limit_ennreal 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [product_ultra_cauchy_distance, piLift_sections_right_inverse, piLift_sections_right_inverse]

theorem product_relation_exists : distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2) (product_ultra_cauchy_distance 𝒰 M) where
  rel_eq_zero_of_le_modular_lattice_metric {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := pi_submodule_lift_bijective.2 X
    obtain ⟨T, rfl⟩ := pi_submodule_lift_bijective.2 Y
    simp only [product_ultra_cauchy_via_lifted, fun i => (M i).rel_eq_zero_of_le_modular_lattice_metric (pi_submodule_lift_order_preserving_iff.1 h i), ultrafilter_limit_constant]
  rel_inf_eq_rel X Y := by
    obtain ⟨S, rfl⟩ := pi_submodule_lift_bijective.2 X
    obtain ⟨T, rfl⟩ := pi_submodule_lift_bijective.2 Y
    simp only [← pi_submodule_lift_preserves_meet, product_ultra_cauchy_via_lifted, Pi.inf_apply, distance_structure_entropy_decomposition_determinant.rel_inf_eq_rel]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := pi_submodule_lift_bijective.2 X
    obtain ⟨T, rfl⟩ := pi_submodule_lift_bijective.2 Y
    obtain ⟨U, rfl⟩ := pi_submodule_lift_bijective.2 Z
    simp only [product_ultra_cauchy_via_lifted, fun i => (M i).rel_add (pi_submodule_lift_order_preserving_iff.1 h i) (pi_submodule_lift_order_preserving_iff.1 h' i), ultrafilter_limit_additive]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := pi_submodule_lift_bijective.2 X
    obtain ⟨T, rfl⟩ := pi_submodule_lift_bijective.2 Y
    simp only [← piLift_map_commute, ← piLift_vmap_commute, ← pi_submodule_lift_preserves_join, product_ultra_cauchy_via_lifted, Pi.sup_apply, distance_structure_entropy_decomposition_determinant.rel_map]

def product_ultra_cauchy_space : distance_structure_entropy_decomposition_determinant.{u} R := .of_le_pow_two _ (product_ultra_cauchy_distance 𝒰 M) (product_relation_exists 𝒰 M)
end Ultra

section Closure
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {Q : distance_structure_entropy_decomposition_determinant.{u} R} (φ : M.Hom Q.tomatroid_structure_entropy_decomposition_determinant_2)

theorem Q_relation_via_app_pseudo_emetric : distance_axioms_entropy_decomposition_determinant M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  rel_eq_zero_of_le_modular_lattice_metric h := Q.rel_eq_zero_of_le_modular_lattice_metric (φ.mono h)
  rel_inf_eq_rel A B := by rw [φ.hom_map_inf_hom_submodule_lattice_action_2, Q.rel_inf_eq_rel]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.hom_map_sup_hom_submodule_lattice_action_2, φ.graded_component_homomorphism_compat, φ.reindex_t_app, Q.rel_map]

def limit_structure (X : Q.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def dense_approximable_submodule_set (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], limit_structure φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem membership_dense_iff_approximable [i : Fintype ι] {X : Q.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} : X.1 ∈ dense_approximable_submodule_set φ ι ↔ limit_structure φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem app_image_is_approximable (A : M.Sub ι) : limit_structure φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem bot_mem_sub_of_w : submodule_family_closed R Q.W (dense_approximable_submodule_set φ) where
  bot_mem ι _ := (membership_dense_iff_approximable (X := ⊥)).2 (by simpa using app_image_is_approximable φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (membership_dense_iff_approximable (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendsto_inf_of_pair hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (membership_dense_iff_approximable (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendsto_sup_submodule hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (membership_dense_iff_approximable (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.graded_component_homomorphism_compat] using tendsto_map_of_tendsto t hA⟩
  mem_comap_of_mem_valuation_subring t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (membership_dense_iff_approximable (X := Sub.reindex_T t ⟨_, hX⟩)).2
      ⟨fun n => (A n).reindex_T t, by simpa only [φ.reindex_t_app] using tendsto_matrix_column t hA⟩

def constructed_lattice_object : matroid_structure_entropy_decomposition_determinant_2.{u} R := .of_le_pow_two Q.W (dense_approximable_submodule_set φ) (bot_mem_sub_of_w φ)

def subobject_hom_projection : (constructed_lattice_object φ).Hom Q.tomatroid_structure_entropy_decomposition_determinant_2 where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  graded_component_homomorphism_compat _ _ := rfl
  reindex_t_app _ _ := rfl

def module_hom_lift : M.Hom (constructed_lattice_object φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, membership_dense_iff_approximable.2 (app_image_is_approximable φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.hom_map_sup_hom_submodule_lattice_action_2 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.hom_map_inf_hom_submodule_lattice_action_2 A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.hom_map_top_hom_submodule_lattice_action_2 (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.hom_map_bot_hom_submodule_lattice_action_2 (ι := ι)) :) }
  graded_component_homomorphism_compat t A := Subtype.ext (congrArg Subtype.val (φ.graded_component_homomorphism_compat t A) :)
  reindex_t_app t A := Subtype.ext (congrArg Subtype.val (φ.reindex_t_app t A) :)

def second_construction : distance_structure_entropy_decomposition_determinant.{u} R := .of_le_pow_two (constructed_lattice_object φ) _ (Q_relation_via_app_pseudo_emetric (subobject_hom_projection φ))

theorem approximation_by_integral_element_gaussian_theta_transformations (X : (second_construction φ).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((subobject_hom_projection φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (membership_dense_iff_approximable (X := (subobject_hom_projection φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem cauchy_seq_of_pair {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem completeness_from_cauchy_limits (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (second_construction φ).distance_completeness :=
  cauchy_implies_convergent fun ι _ X hX => by
    choose A hA using fun n : ℕ => approximation_by_integral_element_gaussian_theta_transformations φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have of_target : Tendsto (fun n => (φ.app ι (A n), (subobject_hom_projection φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (subobject_hom_projection φ).app ι (X n) := cauchy_seq_iff_rel_epsilon.2 (cauchy_seq_iff_rel_epsilon.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (cauchy_seq_of_pair hX' of_target)
    exact ⟨⟨Y.1, membership_dense_iff_approximable.2 ⟨A, hY⟩⟩, tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 (tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.1 (hY.congr_uniformity of_target) :)⟩
end Closure

def const_map_witt_vector_valuation_filtration_2 (𝒰 : Ultrafilter ℕ) (M : distance_structure_entropy_decomposition_determinant.{u} R) : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom (product_ultra_cauchy_space 𝒰 fun _ => M).tomatroid_structure_entropy_decomposition_determinant_2 :=
  Hom.piLift fun _ => Hom.identity_is_polynomial_growth M.tomatroid_structure_entropy_decomposition_determinant_2

theorem ultrapower_rel_preservation (𝒰 : Ultrafilter ℕ) (M : distance_structure_entropy_decomposition_determinant.{u} R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    (product_ultra_cauchy_space 𝒰 fun _ => M).rel ((const_map_witt_vector_valuation_filtration_2 𝒰 M).app ι A) ((const_map_witt_vector_valuation_filtration_2 𝒰 M).app ι B) = M.rel A B :=
  (product_ultra_cauchy_via_lifted 𝒰 (fun _ => M) _ _).trans (ultrafilter_limit_constant 𝒰 _)

theorem ultrapower_limit_of_cauchy {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : distance_structure_entropy_decomposition_determinant.{u} R}
    {A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (product_ultra_cauchy_space 𝒰 fun _ => M).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (fun n => (const_map_witt_vector_valuation_filtration_2 𝒰 M).app ι (A n)) atTop
      (𝓝 (pi_submodule_lift_algebraic_endomorphism_submodule A)) := by
  refine tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (product_ultra_cauchy_via_lifted 𝒰 (fun _ => M) _ _) (product_ultra_cauchy_via_lifted 𝒰 (fun _ => M) _ _)).trans
    (ultrafilter_limit_additive 𝒰 _ _).symm).trans_le (le_of_tendsto (ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem matrix_spanning_det_nonzero (M : distance_structure_entropy_decomposition_determinant.{u} R) : ∃ (N : strict_complete_distance.{u} R) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2),
    (∀ ι [Fintype ι] (B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := const_map_witt_vector_valuation_filtration_2 (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := uniform_rank_formula (second_construction δ) <| completeness_from_cauchy_limits δ fun ι _ A hA =>
    ⟨_, ultrapower_limit_of_cauchy Nat.hyperfilter_le_atTop (by simpa only [cauchy_seq_iff_rel_epsilon, δ, ultrapower_rel_preservation] using hA)⟩
  refine ⟨N, φ.comp (module_hom_lift δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (ultrapower_rel_preservation _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := approximation_by_integral_element_gaussian_theta_transformations δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end entropy_decomposition_determinant.ultrafilter_limit_completeness
