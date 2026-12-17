import Proofs.ideal_saturation_main_2

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped Matrix

namespace ideal_saturation_main_theorems
namespace height_bound_thue_siegel

section linear_constraints
variable {R : Type} [CommRing R] {c : ℕ} {m : Type} [Fintype m]

theorem det_product_as_sum_of_submatrix_dets (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) :
    (P * Q).det = ∑ f : Fin c → m, (∏ i, P i (f i)) * (Q.submatrix f id).det := by
  have e : ∀ i, (P * Q) i = ∑ k, P i k • Q k := fun i => by
    funext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have s := (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap.map_sum
    (fun i k => P i k • Q k)
  have t : ∀ f : Fin c → m, (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap
      (fun i => P i (f i) • Q (f i)) = (∏ i, P i (f i)) * (Q.submatrix f id).det := fun f => by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  show Matrix.detRowAlternating (fun i => (P * Q) i) = _
  simp_rw [e]
  exact s.trans (Finset.sum_congr rfl fun f _ => t f)

theorem rank_implies_independent_rows (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (Q.submatrix f id).det ≠ 0 := by
  rw [det_product_as_sum_of_submatrix_dets] at h
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h (Finset.sum_eq_zero fun f _ => by rw [hc f, mul_zero])

theorem iterated_config_limit_bound (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (P.submatrix id f).det ≠ 0 := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul] at h
  obtain ⟨f, hf⟩ := rank_implies_independent_rows _ _ h
  exact ⟨f, by rwa [← Matrix.det_transpose, Matrix.transpose_submatrix]⟩

end linear_constraints

section jacobian_determinant_analytic_properties_cover_refinement
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

def valuation_ratio_of_bases {J : Type} (G : J → exponential_map_posdef N A) : Matrix J (Fin N) k := Matrix.of fun j i => eval₂ φ x (pderiv i (G j))

theorem eval_jacobian_minor_det {J : Type} (G : J → exponential_map_posdef N A) {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (det_update_col_def G ι κ) = ((valuation_ratio_of_bases φ x G).submatrix ι κ).det := (eval₂Hom φ x).map_det _

theorem linear_map_preserves_reduction {J T : Type} [Fintype T] (F : J → exponential_map_posdef N A) (H : T → exponential_map_posdef N A) (M : J → T → exponential_map_posdef N A)
    (hF : ∀ j, F j = ∑ t, M j t * H t) (hH : ∀ t, eval₂ φ x (H t) = 0) (j : J) (i : Fin N) :
    eval₂ φ x (pderiv i (F j)) = ∑ t, eval₂ φ x (M j t) * eval₂ φ x (pderiv i (H t)) := by
  rw [hF j]
  simp only [map_sum, eval₂_sum, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, hH, zero_mul, add_zero]

theorem fst_divisor_height {J : Type} [Fintype J] {G : J → exponential_map_posdef N A} {f : exponential_map_posdef N A} (hf : f ∈ gen G) :
    ∃ M : J → exponential_map_posdef N A, f = ∑ j, M j * G j := by
  obtain ⟨M, e⟩ := (Submodule.mem_span_range_iff_exists_fun (exponential_map_posdef N A)).1 hf
  exact ⟨M, by rw [← e]; simp only [smul_eq_mul]⟩

theorem finite_combination_in_span {T : Type} [Fintype T] (G : T → exponential_map_posdef N A) (M : T → exponential_map_posdef N A) : ∑ t, M t * G t ∈ gen G :=
  Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)

theorem scalar_times_span_element_in_ideal {J : Type} [Fintype J] {G : J → exponential_map_posdef N A} {I : Ideal (exponential_map_posdef N A)} {h : exponential_map_posdef N A} (hh : ∀ j, h * G j ∈ I)
    {f : exponential_map_posdef N A} (hf : f ∈ gen G) : h * f ∈ I := by
  obtain ⟨M, rfl⟩ := fst_divisor_height hf
  rw [Finset.mul_sum]
  exact I.sum_mem fun j _ => by rw [mul_left_comm]; exact I.mul_mem_left _ (hh j)

theorem transfer {J J' : Type} [Fintype J'] {G : J → exponential_map_posdef N A} {G' : J' → exponential_map_posdef N A} (e : gen G = gen G')
    (o : is_pull_family (gen G) φ x) {c : ℕ} {ι : Fin c → J} {κ : Fin c → Fin N} (h : eval₂ φ x (det_update_col_def G ι κ) ≠ 0) :
    ∃ ι' : Fin c → J', eval₂ φ x (det_update_col_def G' ι' κ) ≠ 0 := by
  have m : ∀ t, G (ι t) ∈ gen G' := fun t => by rw [← e]; exact Ideal.subset_span ⟨ι t, rfl⟩
  choose M hM using fun t => fst_divisor_height (m t)
  have v : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have q : (valuation_ratio_of_bases φ x G).submatrix ι κ = Matrix.of (fun t j => eval₂ φ x (M t j)) * (valuation_ratio_of_bases φ x G').submatrix id κ := by
    ext t i
    simp only [Matrix.submatrix_apply, valuation_ratio_of_bases, Matrix.of_apply, Matrix.mul_apply, id_eq]
    exact linear_map_preserves_reduction φ x (G ∘ ι) G' M hM v t (κ i)
  rw [eval_jacobian_minor_det, q] at h
  obtain ⟨f, hf⟩ := rank_implies_independent_rows _ _ h
  exact ⟨f, by rwa [eval_jacobian_minor_det]⟩

end jacobian_determinant_analytic_properties_cover_refinement

section One
variable {N : ℕ} {A : Type} [CommRing A]

theorem unit_matrix_sum_formula {J J' : Type} [Fintype J'] {G : J → exponential_map_posdef N A} {G' : J' → exponential_map_posdef N A} (e : gen G = gen G') {c : ℕ}
    (hr : frobenius_energy_measure c G) : frobenius_energy_measure c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ x o
  obtain ⟨ι', h'⟩ := transfer φ x e o hx
  exact ⟨ι', κ, h'⟩

theorem transfer_strong_effective_nullstellensatz {J J' : Type} [Fintype J] [Fintype J'] {G : J → exponential_map_posdef N A} {G' : J' → exponential_map_posdef N A} (e : gen G = gen G')
    {c : ℕ} (hs : strong_effective_nullstellensatz_c c G) : strong_effective_nullstellensatz_c c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ x o
  rw [eval₂_mul] at hx
  have hh : eval₂ φ x h ≠ 0 := left_ne_zero_of_mul hx
  obtain ⟨ι', hι'⟩ := transfer φ x e o (right_ne_zero_of_mul hx)
  have eval_all_zero : ∀ j, eval₂ φ x (G j) = 0 := fun j => o.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  have eval_g'_zero : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have hG' : ∀ j, h * G' j ∈ gen (G ∘ ι) := fun j => scalar_times_span_element_in_ideal hm (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  choose B hB using fun j => fst_divisor_height (hG' j)
  let consistency_condition_masking_complexity_framework : Matrix (Fin c) (Fin c) (exponential_map_posdef N A) := Matrix.of fun s t => B (ι' s) t
  have key : ∀ t, consistency_condition_masking_complexity_framework.det * G (ι t) ∈ gen (G' ∘ ι') := by
    intro t
    have h3 : consistency_condition_masking_complexity_framework *ᵥ (fun u => G (ι u)) = fun s => h * G' (ι' s) := by
      funext s
      simp only [Matrix.mulVec, dotProduct, consistency_condition_masking_complexity_framework, Matrix.of_apply]
      exact (hB (ι' s)).symm
    have h1 : consistency_condition_masking_complexity_framework.adjugate *ᵥ (consistency_condition_masking_complexity_framework *ᵥ fun u => G (ι u)) = consistency_condition_masking_complexity_framework.det • fun u => G (ι u) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      funext u
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [h3] at h1
    have h4 := congrFun h1 t
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h4
    rw [← h4]
    have := finite_combination_in_span (G' ∘ ι') (fun s => consistency_condition_masking_complexity_framework.adjugate t s * h)
    simpa only [Function.comp_apply, mul_assoc] using this
  refine ⟨ι', κ, consistency_condition_masking_complexity_framework.det * h, fun j => ?_, ?_⟩
  · rw [mul_assoc, hB j, Finset.mul_sum]
    exact Ideal.sum_mem _ fun t _ => by rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ (key t)
  · have dA : eval₂ φ x consistency_condition_masking_complexity_framework.det = (Matrix.of fun s t => eval₂ φ x (B (ι' s) t)).det := (eval₂Hom φ x).map_det consistency_condition_masking_complexity_framework
    have q : eval₂ φ x h • (valuation_ratio_of_bases φ x G').submatrix ι' κ =
        Matrix.of (fun s t => eval₂ φ x (B (ι' s) t)) * (valuation_ratio_of_bases φ x G).submatrix ι κ := by
      ext s i
      have l := linear_map_preserves_reduction φ x (fun s => h * G' (ι' s)) (G ∘ ι) (fun s t => B (ι' s) t) (fun s => hB (ι' s))
        (fun t => eval_all_zero (ι t)) s (κ i)
      simp only [Function.comp_apply, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, eval_g'_zero, zero_mul,
        add_zero] at l
      simpa only [Matrix.smul_apply, Matrix.submatrix_apply, valuation_ratio_of_bases, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul]
        using l
    have d := congrArg Matrix.det q
    rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at d
    rw [eval_jacobian_minor_det] at hι'
    rw [eval₂_mul, eval₂_mul]
    refine mul_ne_zero (mul_ne_zero ?_ hh) ?_
    · intro z
      rw [dA] at z
      rw [z, zero_mul] at d
      exact mul_ne_zero (pow_ne_zero _ hh) hι' d
    · rwa [eval_jacobian_minor_det]

end One

section equivalence_transform_data
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

theorem map_evaluation_lemma {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R)
    (F : MvPolynomial (Fin n) R) : eval y (derivation_frame_existence.subst M F) = eval (M *ᵥ y) F := by
  apply MvPolynomial.induction_on F
  · intro a
    simp [derivation_frame_existence.subst]
  · intro p q hp hq
    simp only [derivation_frame_existence.subst, map_add] at hp hq ⊢
    rw [hp, hq]
  · intro p i hp
    simp only [derivation_frame_existence.subst, map_mul, aeval_X] at hp ⊢
    rw [hp]
    simp [Matrix.mulVec, dotProduct]

theorem eval_subst_GL_eq_eval_mapped_matvec (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (h : exponential_map_posdef N A) (g : GL (Fin N) A) :
    eval₂ φ x (derivation_frame_existence.subst g.val h) = eval₂ φ ((g.val.map φ) *ᵥ x) h := by
  rw [← eval_map, ((pointwise_subset_of_family_eq N A h).2.2.2.2.2.1 k φ).1 g.val, map_evaluation_lemma, eval_map]

theorem parametrized_family_existence (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (G : exponential_map_posdef N A) (g : GL (Fin N) A) (i : Fin N) :
    eval₂ φ x (pderiv i (derivation_frame_existence.subst g.val G)) =
      ∑ l, (g.val.map φ) l i * eval₂ φ ((g.val.map φ) *ᵥ x) (pderiv l G) := by
  rw [← eval_map, ← pderiv_map, ((pointwise_subset_of_family_eq N A G).2.2.2.2.2.1 k φ).1 g.val,
    (pointwise_subset_of_family_eq N k (map φ G)).2.2.2.2.2.2.2.1 (g.val.map φ) x i]
  simp only [pderiv_map, eval_map]

theorem gen_subst_eq_move_gen_jacobian_submatrix_transfer (mv : gl_action_axioms) {J : Type} (G : J → exponential_map_posdef N A) (g : GL (Fin N) A) :
    gen (fun j => derivation_frame_existence.subst g.val (G j)) = move g (gen G) := (mv N A (gen G) g).2.2.2.2.1 J G

theorem mem_gen_subst_iff (mv : gl_action_axioms) {J : Type} (G : J → exponential_map_posdef N A) (g : GL (Fin N) A) :
    is_pull_family (gen fun j => derivation_frame_existence.subst g.val (G j)) φ x ↔ is_pull_family (gen G) φ ((g.val.map φ) *ᵥ x) := by
  rw [gen_subst_eq_move_gen_jacobian_submatrix_transfer mv]
  exact ((mv N A (gen G) g).2.2.2.2.2.2.1 k φ x).1

theorem nonvanishing_eval_subst_transfer (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) {J : Type} {G : J → exponential_map_posdef N A} (g : GL (Fin N) A) {c : ℕ} {ι : Fin c → J}
    {κ : Fin c → Fin N} (hx : eval₂ φ ((g.val.map φ) *ᵥ x) (det_update_col_def G ι κ) ≠ 0) :
    ∃ f : Fin c → Fin N, eval₂ φ x (det_update_col_def (fun j => derivation_frame_existence.subst g.val (G j)) ι f) ≠ 0 := by
  have hg : g.val.map φ * (g⁻¹).val.map φ = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one]
  have q : (valuation_ratio_of_bases φ x fun j => derivation_frame_existence.subst g.val (G j)).submatrix ι id =
      (valuation_ratio_of_bases φ ((g.val.map φ) *ᵥ x) G).submatrix ι id * g.val.map φ := by
    ext t i
    simp only [Matrix.submatrix_apply, valuation_ratio_of_bases, Matrix.of_apply, Matrix.mul_apply, id_eq, parametrized_family_existence φ x pointwise_subset_of_family_eq]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have r : (valuation_ratio_of_bases φ x fun j => derivation_frame_existence.subst g.val (G j)).submatrix ι id * ((g⁻¹).val.map φ).submatrix id κ =
      (valuation_ratio_of_bases φ ((g.val.map φ) *ᵥ x) G).submatrix ι κ := by
    have s : ∀ X : Matrix (Fin c) (Fin N) k,
        X * ((g⁻¹).val.map φ).submatrix id κ = (X * (g⁻¹).val.map φ).submatrix id κ := fun X => by
      ext a b
      rfl
    rw [s, q, Matrix.mul_assoc, hg, Matrix.mul_one]
    rfl
  rw [eval_jacobian_minor_det, ← r] at hx
  obtain ⟨f, hf⟩ := iterated_config_limit_bound _ _ hx
  exact ⟨f, by rwa [eval_jacobian_minor_det]⟩

theorem rank_preserved_under_subst (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (mv : gl_action_axioms) {J : Type} {G : J → exponential_map_posdef N A} (g : GL (Fin N) A) {c : ℕ}
    (hr : frobenius_energy_measure c G) : frobenius_energy_measure c fun j => derivation_frame_existence.subst g.val (G j) := by
  intro k _ φ x o
  rw [mem_gen_subst_iff φ x mv] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ _ o
  obtain ⟨f, hf⟩ := nonvanishing_eval_subst_transfer φ x pointwise_subset_of_family_eq g hx
  exact ⟨ι, f, hf⟩

theorem span_property_preserved_under_subst (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (mv : gl_action_axioms) {J : Type} {G : J → exponential_map_posdef N A} (g : GL (Fin N) A) {c : ℕ}
    (hs : strong_effective_nullstellensatz_c c G) : strong_effective_nullstellensatz_c c fun j => derivation_frame_existence.subst g.val (G j) := by
  intro k _ φ x o
  rw [mem_gen_subst_iff φ x mv] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ _ o
  rw [eval₂_mul] at hx
  obtain ⟨f, hf⟩ := nonvanishing_eval_subst_transfer φ x pointwise_subset_of_family_eq g (right_ne_zero_of_mul hx)
  refine ⟨ι, f, derivation_frame_existence.subst g.val h, fun j => ?_, ?_⟩
  · have e : gen ((fun j => derivation_frame_existence.subst g.val (G j)) ∘ ι) =
        (gen (G ∘ ι)).map (aeval fun i => ∑ j, C (g.val i j) * X j : exponential_map_posdef N A →ₐ[A] exponential_map_posdef N A) := by
      unfold gen
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [e]
    have := Ideal.mem_map_of_mem (aeval fun i => ∑ j, C (g.val i j) * X j : exponential_map_posdef N A →ₐ[A] exponential_map_posdef N A) (hm j)
    rwa [map_mul] at this
  · rw [eval₂_mul, eval_subst_GL_eq_eval_mapped_matvec φ x pointwise_subset_of_family_eq]
    exact mul_ne_zero (left_ne_zero_of_mul hx) hf

end equivalence_transform_data

end height_bound_thue_siegel

open height_bound_thue_siegel in
theorem main_result_89 : derivation_frame_existence.subst_operational_identities → graded_system_axioms → gl_action_axioms → gl_action_preserves_conditions := by
  intro pointwise_subset_of_family_eq _ mv N c A J J' _ _ _ G G' g e
  have e' : gen (fun j => derivation_frame_existence.subst g.val (G j)) = gen G' := (gen_subst_eq_move_gen_jacobian_submatrix_transfer mv G g).trans e.symm
  exact ⟨fun hr => unit_matrix_sum_formula e' (rank_preserved_under_subst pointwise_subset_of_family_eq mv g hr), fun hs => transfer_strong_effective_nullstellensatz e' (span_property_preserved_under_subst pointwise_subset_of_family_eq mv g hs)⟩

end ideal_saturation_main_theorems
