module
public import Proofs.mod_p_galois_torsion

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open valuation_height_bounds_4 Module Matrix
open scoped Classical

namespace conditional_mod_p_galois_matrix

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}

private theorem gal_action_composition (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    galois_action_on_weierstrass_points W (σ * τ) P = galois_action_on_weierstrass_points W σ (galois_action_on_weierstrass_points W τ P) := by
  cases P <;> rfl

private theorem identity_element_left_mul (P : weierstrass_points_algebraic_closure W) : galois_action_on_weierstrass_points W 1 P = P := by
  cases P <;> rfl

private theorem action_preserves_range (he : full_p_torsion_embedding W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    galois_action_on_weierstrass_points W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have boolean_component_weight : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, boolean_component_weight, map_zero, map_zero]

private def preimage_under_action (he : full_p_torsion_embedding W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  Classical.choose (AddMonoidHom.mem_range.mp (action_preserves_range he σ v))

private theorem preimage_maps_correctly (he : full_p_torsion_embedding W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (preimage_under_action he σ v) = galois_action_on_weierstrass_points W σ (e v) :=
  Classical.choose_spec (AddMonoidHom.mem_range.mp (action_preserves_range he σ v))

private def induced_add_monoid_hom (he : full_p_torsion_embedding W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := preimage_under_action he σ
  map_zero' := he.1 (by rw [preimage_maps_correctly, map_zero, map_zero])
  map_add' v w := he.1 (by rw [map_add, preimage_maps_correctly, preimage_maps_correctly, preimage_maps_correctly, map_add, map_add])

private def induced_matrix (he : full_p_torsion_embedding W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((induced_add_monoid_hom he σ).toZModLinearMap p)

private theorem matrix_action_matches_galois (he : full_p_torsion_embedding W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (induced_matrix he σ *ᵥ v) = galois_action_on_weierstrass_points W σ (e v) := by
  rw [induced_matrix, LinearMap.toMatrix'_mulVec]
  exact preimage_maps_correctly he σ v

private theorem matrix_eq_of_mulVec_eq_galois_action_matrix_representation {A B : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private def galois_to_matrix_monoid_hom (he : full_p_torsion_embedding W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := induced_matrix he
  map_one' := matrix_eq_of_mulVec_eq_galois_action_matrix_representation fun v => he.1 (by rw [matrix_action_matches_galois, identity_element_left_mul, one_mulVec])
  map_mul' σ τ := matrix_eq_of_mulVec_eq_galois_action_matrix_representation fun v => he.1 (by
    rw [matrix_action_matches_galois, ← mulVec_mulVec, matrix_action_matches_galois, matrix_action_matches_galois, gal_action_composition])

private def galois_to_gl_hom_galois_action_matrix_representation (he : full_p_torsion_embedding W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (galois_to_matrix_monoid_hom he).toHomUnits

private theorem galois_action_via_gl_matrix (he : full_p_torsion_embedding W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : galois_action_on_weierstrass_points W σ (e v) = e ((galois_to_gl_hom_galois_action_matrix_representation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  (matrix_action_matches_galois he σ v).symm


private def weierstrass_torsion_points_set : weierstrass_points_algebraic_closure W → Set (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

private theorem weierstrass_torsion_points_finite (P : weierstrass_points_algebraic_closure W) : (weierstrass_torsion_points_set P).Finite := by
  cases P <;> simp [weierstrass_torsion_points_set]

private theorem fixes_support_implies_fixes_point (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W)
    (h : ∀ z ∈ weierstrass_torsion_points_set P, σ z = z) : galois_action_on_weierstrass_points W σ P = P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    simp only [weierstrass_torsion_points_set, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
    simp [galois_action_on_weierstrass_points, WeierstrassCurve.Affine.Point.map_some, h.1, h.2]

private def adjoin_all_supports (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.adjoin F (⋃ v, weierstrass_torsion_points_set (e v))

private theorem finite_dimensional_mod_reduct : FiniteDimensional F (adjoin_all_supports e) := by
  have : Finite (⋃ v, weierstrass_torsion_points_set (e v)) := (Set.finite_iUnion fun v => weierstrass_torsion_points_finite _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

private theorem fixing_subgroup_le_kernel (he : full_p_torsion_embedding W p e) :
    (adjoin_all_supports e).fixingSubgroup ≤ (galois_to_gl_hom_galois_action_matrix_representation he).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  ext1
  refine matrix_eq_of_mulVec_eq_galois_action_matrix_representation fun v => he.1 ?_
  rw [← galois_action_via_gl_matrix he, Units.val_one, one_mulVec]
  refine fixes_support_implies_fixes_point σ _ fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z ?_
  exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨v, hz⟩)

private theorem comap_reduction_is_open (he : full_p_torsion_embedding W p e) (H : Subgroup (GL (Fin 2) (ZMod p))) :
    IsOpen (H.comap (galois_to_gl_hom_galois_action_matrix_representation he) : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := by
  have := finite_dimensional_mod_reduct (e := e)
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen (adjoin_all_supports e))
  refine (fixing_subgroup_le_kernel he).trans fun σ hσ => ?_
  rw [Subgroup.mem_comap, (MonoidHom.mem_ker).1 hσ]
  exact H.one_mem

private theorem open_subgroup_bounded_extension [NumberField F]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hS : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))) (h0 : S.index ≠ 0) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ S.index ∧
      K.fixingSubgroup ≤ S := by
  set K := IntermediateField.fixedField S
  have hK : K.fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, Subgroup.isClosed_of_isOpen S hS⟩
  have hfd : FiniteDimensional F K := (InfiniteGalois.isOpen_iff_finite K).1 (by rw [hK]; exact hS)
  refine ⟨K, hfd, ?_, hK.le⟩
  have : S.FiniteIndex := ⟨h0⟩
  rw [← AlgHom.card F K (AlgebraicClosure F), Fintype.card_eq_nat_card]
  refine Nat.card_le_card_of_surjective (Quotient.lift (s := QuotientGroup.leftRel S)
    (fun σ => (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val) ?_) ?_
  · intro σ τ hστ
    have hmem : σ⁻¹ * τ ∈ K.fixingSubgroup := hK ▸ QuotientGroup.leftRel_apply.mp hστ
    ext x
    have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem x x.2
    calc σ x = σ ((σ⁻¹ * τ) x) := by rw [hx]
      _ = τ x := by simp [AlgEquiv.mul_apply]
  · intro φ
    refine ⟨QuotientGroup.mk (AlgEquiv.ofBijective (φ.liftNormal (AlgebraicClosure F))
      (AlgHom.normal_bijective F _ _ _)), ?_⟩
    ext x
    exact φ.liftNormal_commutes (AlgebraicClosure F) x

private theorem bounded_degree_with_matrix_action [NumberField F] (he : full_p_torsion_embedding W p e)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hA : is_special_matrix_set A) (H : Subgroup (GL (Fin 2) (ZMod p)))
    (hH : ∀ σ, galois_to_gl_hom_galois_action_matrix_representation he σ ∈ H → (galois_to_gl_hom_galois_action_matrix_representation he σ : Matrix (Fin 2) (Fin 2) (ZMod p))ᵀ ∈ A)
    (h0 : H.relIndex (galois_to_gl_hom_galois_action_matrix_representation he).range ≠ 0) (h_div_le_self : H.relIndex (galois_to_gl_hom_galois_action_matrix_representation he).range ≤ 60) :
    ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
      FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ is_special_matrix_set A ∧
      ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, galois_action_on_weierstrass_points W σ (e a) = e (a ᵥ* g) := by
  rw [← Subgroup.index_comap] at h0 h_div_le_self
  obtain ⟨K, hfd, total_coeff_degree, hK⟩ := open_subgroup_bounded_extension _ (comap_reduction_is_open he H) h0
  refine ⟨K, A, hfd, total_coeff_degree.trans h_div_le_self, hA, fun σ hσ => ⟨_, hH σ (hK hσ), ?_, fun a => ?_⟩⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  · rw [vecMul_transpose]
    exact galois_action_via_gl_matrix he σ a

private theorem commutant_of_special_matrix {J M : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J)
    (h : M * J = J * M) : ∃ s t : ZMod p, M = s • 1 + t • J := by
  obtain ⟨pred_trace, hsq⟩ := left_kernel_of_one_minus_eps
  rw [trace_fin_two] at pred_trace
  have hb : J 0 1 ≠ 0 := by
    intro hb
    apply hsq (J 0 0)
    rw [det_fin_two, hb]
    linear_combination J 0 0 * pred_trace
  have h_val_bound_9 := congrFun (congrFun h 0) 0
  have height_zero_one_bound := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h_val_bound_9 height_zero_one_bound
  set t := M 0 1 / J 0 1
  have ht : t * J 0 1 = M 0 1 := div_mul_cancel₀ _ hb
  refine ⟨M 0 0 - t * J 0 0, t, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [ht]
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * h_val_bound_9 - J 1 0 * ht
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * height_zero_one_bound + (J 0 0 - J 1 1) * ht

private theorem kernel_dim_one_implies_proportional {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hN : N ≠ 0)
    {v w : Fin 2 → ZMod p} (cons_le_sum_pairs : v ≠ 0) (boolean_component_weight : N *ᵥ v = 0) (hw : N *ᵥ w = 0) : ∃ c : ZMod p, w = c • v := by
  obtain ⟨i, hi⟩ : ∃ i, N i 0 ≠ 0 ∨ N i 1 ≠ 0 := by
    by_contra! h
    exact hN (Matrix.ext fun i j => by fin_cases j <;> simp [(h i).1, (h i).2])
  have flat_energy := congrFun boolean_component_weight i
  have scaled_matrix_entry := congrFun hw i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at flat_energy scaled_matrix_entry
  have hD : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hi with hi | hi
    · apply mul_left_cancel₀ hi
      linear_combination w 1 * flat_energy - v 1 * scaled_matrix_entry
    · apply mul_left_cancel₀ hi
      linear_combination v 0 * scaled_matrix_entry - w 0 * flat_energy
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => cons_le_sum_pairs (by ext k; fin_cases k <;> simp [h0, h1])
    have hw0 : v 1 * w 0 = 0 := by linear_combination -hD + w 1 * h0
    refine ⟨w 1 / v 1, ?_⟩
    ext k
    fin_cases k
    · simp [h0, (mul_eq_zero.1 hw0).resolve_left h1]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext k
    fin_cases k
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination hD

private theorem common_eigenvector_for_commuting_matrices (hp2 : (2 : ZMod p) ≠ 0) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (pred_trace : J.trace = 0) (det_bound_divisibility : J.det ≠ 0) {a : ZMod p} (ha : a ^ 2 + J.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), M * J = J * M →
      ∃ c : ZMod p, M *ᵥ v = c • v := by
  rw [trace_fin_two] at pred_trace
  set N := J - a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  have hN : N ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [N] at h0 h1
    have h2 : 2 * a = 0 := by linear_combination pred_trace - h0 - h1
    have ha0 : a = 0 := (mul_eq_zero.1 h2).resolve_left hp2
    exact det_bound_divisibility (by linear_combination ha - a * ha0)
  have term_ggnlep : N.det = 0 := by
    rw [det_fin_two] at ha ⊢
    simp [N]
    linear_combination ha - a * pred_trace
  obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := Matrix.exists_mulVec_eq_zero_iff.2 term_ggnlep
  refine ⟨v, cons_le_sum_pairs, fun M hM => ?_⟩
  obtain ⟨c, hc⟩ := kernel_dim_one_implies_proportional hN cons_le_sum_pairs boolean_component_weight (w := M *ᵥ v) (by
    have hNM : N * M = M * N := by
      simp only [N, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hM]
    rw [mulVec_mulVec, hNM, ← mulVec_mulVec, boolean_component_weight, mulVec_zero])
  exact ⟨c, hc⟩

private theorem no_anticommutation_with_commutation (hp2 : (2 : ZMod p) ≠ 0) {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (left_kernel_of_one_minus_eps : J.det ≠ 0) (hg : g.det ≠ 0) (h1 : g * J = J * g) (h2 : g * J = -(J * g)) : False := by
  have h : (2 : ZMod p) • (J * g) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h1 ▸ h2)
  have hz := congrArg det ((smul_eq_zero.mp h).resolve_left hp2)
  rw [det_mul, Matrix.det_zero] at hz
  exact mul_ne_zero left_kernel_of_one_minus_eps hg hz

end conditional_mod_p_galois_matrix

open conditional_mod_p_galois_matrix in
theorem main_theorem_main_result_and_hypothesis_chain_3 : conditional_mod_p_galois_matrix := by
  intro h_theta_transform_2 dichotomy_gl2 F _ _ W p _ e p_ge_five he h_det_norm_lower_bound
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h_det_eq_3 : ∀ σ, (galois_to_gl_hom_galois_action_matrix_representation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := fun σ =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  by_cases h_left_inverse : p ∣ Nat.card (galois_to_gl_hom_galois_action_matrix_representation he).range
  · rcases h_theta_transform_2 p _ h_left_inverse with ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ | sl_condition
    · refine bounded_degree_with_matrix_action he (eigenspace_of_vector v) (Or.inl ⟨v, cons_le_sum_pairs, rfl⟩) ⊤ (fun σ _ => ?_) (by simp) (by simp)
      obtain ⟨c, hc⟩ := boolean_component_weight _ ⟨σ, rfl⟩
      exact ⟨c, by rw [vecMul_transpose, hc]⟩
    · exfalso
      refine h_det_norm_lower_bound ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := sl_condition g
      exact ⟨σ, fun v => by rw [galois_action_via_gl_matrix he, hσ]; rfl⟩
  · rcases dichotomy_gl2 p _ p_ge_five h_left_inverse with ⟨J, pred_trace, det_bound_divisibility, left_kernel_of_one_minus_eps⟩ | ⟨hidx, -⟩
    · set gl_group_elem := Matrix.GeneralLinearGroup.mkOfDetNeZero J det_bound_divisibility
      set H := Subgroup.centralizer {gl_group_elem}
      have hcomm : ∀ σ, (galois_to_gl_hom_galois_action_matrix_representation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * galois_to_gl_hom_galois_action_matrix_representation he σ ∨
          (galois_to_gl_hom_galois_action_matrix_representation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * galois_to_gl_hom_galois_action_matrix_representation he σ) :=
        fun σ => left_kernel_of_one_minus_eps _ ⟨σ, rfl⟩
      have h_support_ne_univ : (gl_group_elem : Matrix (Fin 2) (Fin 2) (ZMod p)) = J := rfl
      have hmem : ∀ σ, galois_to_gl_hom_galois_action_matrix_representation he σ ∈ H ↔
          (galois_to_gl_hom_galois_action_matrix_representation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * galois_to_gl_hom_galois_action_matrix_representation he σ := by
        intro σ
        rw [Subgroup.mem_centralizer_singleton_iff, Units.ext_iff, Units.val_mul, Units.val_mul, h_support_ne_univ]
      have hidx : (H.comap (galois_to_gl_hom_galois_action_matrix_representation he)).index ≤ 2 ∧ (H.comap (galois_to_gl_hom_galois_action_matrix_representation he)).index ≠ 0 := by
        by_cases cubic_diophantine_bound_for_helper_fn : ∀ σ, σ ∈ H.comap (galois_to_gl_hom_galois_action_matrix_representation he)
        · rw [(Subgroup.eq_top_iff' _).2 cubic_diophantine_bound_for_helper_fn, Subgroup.index_top]
          omega
        · push Not at cubic_diophantine_bound_for_helper_fn
          obtain ⟨σ₀, h_convolution⟩ := cubic_diophantine_bound_for_helper_fn
          rw [Subgroup.mem_comap, hmem] at h_convolution
          have hY := (hcomm σ₀).resolve_left h_convolution
          have h2 : (H.comap (galois_to_gl_hom_galois_action_matrix_representation he)).index = 2 := by
            refine Subgroup.index_eq_two_iff.2 ⟨σ₀, fun b => ?_⟩
            simp only [Subgroup.mem_comap, hmem]
            rw [map_mul, Units.val_mul]
            set X := (galois_to_gl_hom_galois_action_matrix_representation he b : Matrix (Fin 2) (Fin 2) (ZMod p))
            set Y := (galois_to_gl_hom_galois_action_matrix_representation he σ₀ : Matrix (Fin 2) (Fin 2) (ZMod p))
            have hXY : (X * Y).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (h_det_eq_3 b) (h_det_eq_3 σ₀)
            rcases hcomm b with hX | hX
            · have hP : X * Y * J = -(J * (X * Y)) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, mul_assoc]
              exact Or.inr ⟨hX, fun h => no_anticommutation_with_commutation hp2 det_bound_divisibility hXY h hP⟩
            · have hP : X * Y * J = J * (X * Y) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, neg_mul, neg_neg, mul_assoc]
              exact Or.inl ⟨hP, fun h => no_anticommutation_with_commutation hp2 det_bound_divisibility (h_det_eq_3 b) h hX⟩
          omega
      rw [Subgroup.index_comap] at hidx
      by_cases hs : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := hs
        obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := common_eigenvector_for_commuting_matrices hp2 pred_trace det_bound_divisibility ha
        refine bounded_degree_with_matrix_action he (eigenspace_of_vector v) (Or.inl ⟨v, cons_le_sum_pairs, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨c, hc⟩ := boolean_component_weight _ ((hmem σ).1 hσ)
        exact ⟨c, by rw [vecMul_transpose, hc]⟩
      · push Not at hs
        have h_j_le_pow_n : trace_zero_nonsingular_det J := ⟨pred_trace, hs⟩
        have hJt : trace_zero_nonsingular_det Jᵀ := ⟨by rwa [trace_transpose], by simpa [det_transpose] using hs⟩
        refine bounded_degree_with_matrix_action he (span_of_identity_and_J Jᵀ) (Or.inr ⟨Jᵀ, hJt, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨s, t, hst⟩ := commutant_of_special_matrix h_j_le_pow_n ((hmem σ).1 hσ)
        exact ⟨s, t, by rw [hst, transpose_add, transpose_smul, transpose_one, transpose_smul]⟩
    · have cons_le_sum_pairs : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      refine bounded_degree_with_matrix_action he (eigenspace_of_vector ![1, 0]) (Or.inl ⟨_,               cons_le_sum_pairs, rfl⟩) (Subgroup.center _)
        (fun σ hσ => ?_) (by omega) (by omega)
      obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hσ
      refine ⟨c, ?_⟩
      rw [vecMul_transpose, ← hc]
      ext i
      fin_cases i <;> simp

end valuation_height_bounds_4.main_result_and_hypothesis_chain
