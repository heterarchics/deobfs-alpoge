module

public import Proofs.relation_completeness_lattice

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_completeness
universe u
open matroid_structure_entropy_decomposition_determinant_4

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def ultrafilter_limit_ennreal (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_to_supremum (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (ultrafilter_limit_ennreal 𝒰 a)) :=
  Ultrafilter.le_nhds_lim (𝒰.map a)

theorem ultrafilter_limit_constant (c : ℝ≥0∞) : ultrafilter_limit_ennreal 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_to_supremum 𝒰 _) tendsto_const_nhds

theorem ultrafilter_limit_additive (a b : I → ℝ≥0∞) : ultrafilter_limit_ennreal 𝒰 (fun i => a i + b i) = ultrafilter_limit_ennreal 𝒰 a + ultrafilter_limit_ennreal 𝒰 b :=
  tendsto_nhds_unique (tendsto_to_supremum 𝒰 _) ((tendsto_to_supremum 𝒰 a).add (tendsto_to_supremum 𝒰 b))

variable (M : I → distance_structure_entropy_decomposition_determinant.{u} R)

def product_ultra_cauchy_distance {ι : Type} [Fintype ι] (X Y : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Sub ι) : ℝ≥0∞ :=
  ultrafilter_limit_ennreal 𝒰 fun i => (M i).rel (piLift_sections X i) (piLift_sections Y i)

section Comp
variable {N : I → matroid_structure_entropy_decomposition_determinant_4.{u} R}

private theorem subobject_extensionality {A : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : pi_submodule_lift_algebraic_endomorphism_submodule S = A) :
    piLift_sections A = S := by
  subst h; exact pi_submodule_left_inverse S

private theorem closure_mono_2 {A B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub ι} (h : A ≤ B) : piLift_sections A ≤ piLift_sections B :=
  pi_submodule_order_iff.1 (by rwa [piLift_sections_left_inverse, piLift_sections_left_inverse])

private theorem closure_inf_eq (A B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub ι) : piLift_sections (A ⊓ B) = piLift_sections A ⊓ piLift_sections B :=
  subobject_extensionality (by rw [pi_submodule_inf, piLift_sections_left_inverse, piLift_sections_left_inverse])

private theorem closure_map_sup_eq (t : Matrix κ ι R) (A : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub ι) (B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub κ) :
    piLift_sections (A.map t ⊔ B) = fun i => (piLift_sections A i).map t ⊔ piLift_sections B i := by
  refine subobject_extensionality ?_
  change pi_submodule_lift_algebraic_endomorphism_submodule ((fun i => (piLift_sections A i).map t) ⊔ piLift_sections B) = _
  rw [pi_submodule_sup, pi_submodule_map_matrix_algebraic_endomorphism_submodule_3, piLift_sections_left_inverse, piLift_sections_left_inverse]

private theorem closure_comap_eq (t : Matrix κ ι R) (B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub κ) :
    piLift_sections (B.preimage_2 t) = fun i => (piLift_sections B i).preimage_2 t :=
  subobject_extensionality (by rw [pi_submodule_comap_matrix_algebraic_endomorphism_submodule_3, piLift_sections_left_inverse])
end Comp

theorem ultrafilter_lift_rel_iff (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    product_ultra_cauchy_distance 𝒰 M (pi_submodule_lift_algebraic_endomorphism_submodule S) (pi_submodule_lift_algebraic_endomorphism_submodule T) = ultrafilter_limit_ennreal 𝒰 fun i => (M i).rel (S i) (T i) := by
  simp only [product_ultra_cauchy_distance, pi_submodule_left_inverse]

theorem product_metric_is_metric : distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4) (product_ultra_cauchy_distance 𝒰 M) :=
  ⟨fun h => by simp only [product_ultra_cauchy_distance, fun i => (M i).rel_zero_of_le (closure_mono_2 h i), ultrafilter_limit_constant],
    fun _ _ => by simp only [product_ultra_cauchy_distance, closure_inf_eq, Pi.inf_apply, distance_structure_entropy_decomposition_determinant.rel_inf_eq_rel],
    fun h h' => by
      simp only [product_ultra_cauchy_distance, ← ultrafilter_limit_additive, fun i => (M i).rel_add (closure_mono_2 h i) (closure_mono_2 h' i)],
    fun _ _ _ => by simp only [product_ultra_cauchy_distance, closure_map_sup_eq, closure_comap_eq, distance_structure_entropy_decomposition_determinant.rel_map]⟩

def product_ultra_cauchy_space : distance_structure_entropy_decomposition_determinant.{u} R := .of_exists_and_bound _ (product_ultra_cauchy_distance 𝒰 M) (product_metric_is_metric 𝒰 M)
end Ultra

section Closure
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {Q : distance_structure_entropy_decomposition_determinant.{u} R} (φ : M.Hom Q.tomatroid_structure_entropy_decomposition_determinant_4)

theorem pullback_uniformity : distance_axioms_entropy_decomposition_determinant M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) :=
  ⟨fun h => Q.rel_zero_of_le (φ.mono h), fun _ _ => by simp only [Hom.hom_map_inf_hom_submodule_lattice_action_3, distance_structure_entropy_decomposition_determinant.rel_inf_eq_rel],
    fun h h' => Q.rel_add (φ.mono h) (φ.mono h'),
    fun _ _ _ => by simp only [Hom.hom_map_sup_hom_submodule_lattice_action_3, Hom.eval_map_commutes_group_action_estimates, Hom.reindex_t_app, distance_structure_entropy_decomposition_determinant.rel_map]⟩

def limit_structure (X : Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : Prop :=
  ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def approximable_set_ultrafilter_limit_completeness (ι : Type) : Set (Submodule R (ι → Q.W)) :=
  {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], limit_structure φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem approximable_set_iff [i : Fintype ι] {X : Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} : X.1 ∈ approximable_set_ultrafilter_limit_completeness φ ι ↔ limit_structure φ X := by
  exact ⟨fun h => h.2, fun hX => ⟨X.2, fun {j} => Subsingleton.elim i j ▸ hX⟩⟩

theorem app_image_is_approximable (A : M.Sub ι) : limit_structure φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem approximable_set_is_module_system : DistinguishedSubmoduleSet R Q.W (approximable_set_ultrafilter_limit_completeness φ) := by
  constructor
  · intro ι _
    exact (approximable_set_iff (X := ⊥)).2 (φ.hom_map_bot_hom_submodule_lattice_action_3 (ι := ι) ▸ app_image_is_approximable φ ⊥)
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (approximable_set_iff (X := ⟨A, hA.1⟩ ⊓ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊓ b n, (inf_tendsto ha hb).congr fun n => (φ.hom_map_inf_hom_submodule_lattice_action_3 _ _).symm⟩
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (approximable_set_iff (X := ⟨A, hA.1⟩ ⊔ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊔ b n, (sup_tendsto ha hb).congr fun n => (φ.hom_map_sup_hom_submodule_lattice_action_3 _ _).symm⟩
  · intro ι κ _ _ t A hA
    obtain ⟨a, ha⟩ := hA.2
    exact (approximable_set_iff (X := Sub.map t ⟨A, hA.1⟩)).2
      ⟨fun n => (a n).map t, (map_matrix_continuous t ha).congr fun n => (φ.eval_map_commutes_group_action_estimates t _).symm⟩
  · intro ι κ _ _ t B hB
    obtain ⟨b, hb⟩ := hB.2
    exact (approximable_set_iff (X := Sub.preimage_2 t ⟨B, hB.1⟩)).2
      ⟨fun n => (b n).preimage_2 t, (tendsto_mul_matrix t hb).congr fun n => (φ.reindex_t_app t _).symm⟩

def constructed_lattice_object : matroid_structure_entropy_decomposition_determinant_4.{u} R := .of_exists_and_bound Q.W (approximable_set_ultrafilter_limit_completeness φ) (approximable_set_is_module_system φ)

def subobject_hom_projection : (constructed_lattice_object φ).Hom Q.tomatroid_structure_entropy_decomposition_determinant_4 where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  eval_map_commutes_group_action_estimates _ _ := rfl
  reindex_t_app _ _ := rfl

def module_hom_lift : M.Hom (constructed_lattice_object φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, approximable_set_iff.2 (app_image_is_approximable φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.hom_map_sup_hom_submodule_lattice_action_3 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.hom_map_inf_hom_submodule_lattice_action_3 A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.hom_map_top_hom_submodule_lattice_action_3 (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.hom_map_bot_hom_submodule_lattice_action_3 (ι := ι)) :) }
  eval_map_commutes_group_action_estimates t A := Subtype.ext (congrArg Subtype.val (φ.eval_map_commutes_group_action_estimates t A) :)
  reindex_t_app t A := Subtype.ext (congrArg Subtype.val (φ.reindex_t_app t A) :)

def second_construction : distance_structure_entropy_decomposition_determinant.{u} R := .of_exists_and_bound (constructed_lattice_object φ) _ (pullback_uniformity (subobject_hom_projection φ))

theorem approximation_by_reals (X : (second_construction φ).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((subobject_hom_projection φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (approximable_set_iff (φ := φ) (X := (subobject_hom_projection φ).app ι X)).1 X.2
  obtain ⟨n, hn⟩ := (hA.eventually (Metric.eball_mem_nhds _ hε)).exists
  exact ⟨A n, Metric.mem_eball.1 hn⟩

theorem cauchy_seq_of_pair_cauchy {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans
    (h.comp tendsto_snd).uniformity_symm

theorem completeness_from_cauchy_convergence (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (second_construction φ).distance_completeness := by
  refine cauchy_implies_property fun ι _ X hX => ?_
  choose A hA using fun n : ℕ => approximation_by_reals φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have box_extension_bound : Tendsto (fun n => (φ.app ι (A n), (subobject_hom_projection φ).app ι (X n))) atTop
      (uniformity _) := by
    refine uniformity_basis_edist.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε)]
      with n hn using (hA n).trans hn
  have h_analytic_at_3 : CauchySeq fun n => (subobject_hom_projection φ).app ι (X n) :=
    (cauchy_seq_iff_edist_small (M := Q)).2 ((cauchy_seq_iff_edist_small (M := second_construction φ)).1 hX)
  obtain ⟨Y, hY⟩ := h ι A (cauchy_seq_of_pair_cauchy h_analytic_at_3 box_extension_bound)
  exact ⟨⟨Y.1, (approximable_set_iff (X := Y)).2 ⟨A, hY⟩⟩,
    (tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3 (M := second_construction φ)).2 ((tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3 (M := Q)).1 (hY.congr_uniformity box_extension_bound))⟩
end Closure

def sup_of_scaled_elements (𝒰 : Ultrafilter ℕ) (M : distance_structure_entropy_decomposition_determinant.{u} R) : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom (product_ultra_cauchy_space 𝒰 fun _ => M).tomatroid_structure_entropy_decomposition_determinant_4 :=
  Hom.pi_lift_algebraic_endomorphism_submodule_3 fun _ => Hom.identity_is_polynomial_growth M.tomatroid_structure_entropy_decomposition_determinant_4

private theorem ultrafilter_lift_const_eq (𝒰 : Ultrafilter ℕ) (M : distance_structure_entropy_decomposition_determinant.{u} R) (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    (sup_of_scaled_elements 𝒰 M).app ι A = pi_submodule_lift_algebraic_endomorphism_submodule fun _ => A :=
  Hom.pi_lift_app _ A

theorem ultrafilter_lift_const_rel_eq (𝒰 : Ultrafilter ℕ) (M : distance_structure_entropy_decomposition_determinant.{u} R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    (product_ultra_cauchy_space 𝒰 fun _ => M).rel ((sup_of_scaled_elements 𝒰 M).app ι A) ((sup_of_scaled_elements 𝒰 M).app ι B) = M.rel A B := by
  change product_ultra_cauchy_distance 𝒰 (fun _ => M) _ _ = _
  rw [ultrafilter_lift_const_eq, ultrafilter_lift_const_eq, ultrafilter_lift_rel_iff, ultrafilter_limit_constant]

theorem cauchy_seq_tendsto_ultrafilter_limit {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : distance_structure_entropy_decomposition_determinant.{u} R}
    {A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (product_ultra_cauchy_space 𝒰 fun _ => M).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (fun n => (sup_of_scaled_elements 𝒰 M).app ι (A n)) atTop
      (𝓝 (pi_submodule_lift_algebraic_endomorphism_submodule A)) := by
  refine (tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3 (M := product_ultra_cauchy_space 𝒰 fun _ => M)).2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := cauchy_seq_iff_edist_small.1 hA (ε / 2) (ENNReal.half_pos hε.ne')
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ i in (𝒰 : Filter ℕ), k ≤ i := h𝒰 (eventually_ge_atTop k)
  filter_upwards [eventually_ge_atTop k] with n hn
  change product_ultra_cauchy_distance 𝒰 (fun _ => M) _ _ + product_ultra_cauchy_distance 𝒰 (fun _ => M) _ _ ≤ ε
  rw [ultrafilter_lift_const_eq, ultrafilter_lift_rel_iff, ultrafilter_lift_rel_iff, ← ENNReal.add_halves ε]
  exact add_le_add (le_of_tendsto (tendsto_to_supremum 𝒰 _) (homogeneous_form_eval_diophantine_approximation_main_2.mono fun i hi => hk n hn i hi))
    (le_of_tendsto (tendsto_to_supremum 𝒰 _) (homogeneous_form_eval_diophantine_approximation_main_2.mono fun i hi => hk i hi n hn))

theorem exists_hom_preserving_rel_simple (M : distance_structure_entropy_decomposition_determinant.{u} R) : ∃ (N : strict_complete_distance.{u} R) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4),
    (∀ ι [Fintype ι] (B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hc : (second_construction (sup_of_scaled_elements 𝒰 M)).distance_completeness := by
    refine completeness_from_cauchy_convergence _ fun ι _ A hA => ⟨_, cauchy_seq_tendsto_ultrafilter_limit h𝒰 ?_⟩
    rw [cauchy_seq_iff_edist_small] at hA ⊢
    simpa only [ultrafilter_lift_const_rel_eq] using hA
  obtain ⟨N, ψ, hs, hr⟩ := exists_faithful_embedding _ hc
  refine ⟨N, ψ.comp (module_hom_lift (sup_of_scaled_elements 𝒰 M)), fun ι _ B ε hε => ?_, fun ι _ A B => ?_⟩
  · obtain ⟨X, rfl⟩ := hs ι B
    obtain ⟨A, hA⟩ := approximation_by_reals (sup_of_scaled_elements 𝒰 M) X hε
    refine ⟨A, ?_⟩
    rw [edist_def_unfold] at hA ⊢
    exact (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA
  · exact (hr ι _ _).trans (ultrafilter_lift_const_rel_eq 𝒰 M A B)

end entropy_decomposition_determinant.ultrafilter_limit_completeness
