import Proofs.lie_algebra_intertwining
import Proofs.lifting_automorphism_property
import Proofs.complex_automorphism_extension

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.Top.U
open Matrix Module Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie

theorem p_adic_main_theorem (H : ∀ L : Subfield ℂ, Countable L → ∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y)
    {E' E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (le : E' ≤ E) {n : ℕ} (hn : n * finrank ℚ E' ≤ finrank ℚ E)
    {T : Type} [Zero T] (f : Fin n → T) : ∃ t : (ℂ ≃+* ℂ) → T, (∀ σ σ', (∀ a ∈ E, σ a = σ' a) → t σ = t σ') ∧
      ∀ (σ : ℂ ≃+* ℂ) k, ∃ σ' : ℂ ≃+* ℂ, (∀ a ∈ E', σ' a = σ a) ∧ t σ' = f k := by
  classical
  have : FiniteDimensional ℚ E' := .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have : NumberField E := ⟨⟩
  have : NumberField E' := ⟨⟩
  have : Nonempty (E' →+* ℂ) := ⟨E'.val.toRingHom⟩
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := n)
    (fun x : E →+* ℂ => x.comp (IntermediateField.inclusion le).toRingHom)
    (by rwa [NumberField.Embeddings.card, NumberField.Embeddings.card, mul_comm])
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin n).trans_le (hy.trans_eq (Fintype.card_coe _).symm))
  choose τ hτ using fun k => H E.toSubfield (finBasis ℚ E).equivFun.injective.countable (x k).1
  obtain ⟨τ₀, h₀⟩ := H E'.toSubfield (finBasis ℚ E').equivFun.injective.countable y
  let R' : (ℂ ≃+* ℂ) → E' → ℂ := fun σ a => σ a
  let s : (E' → ℂ) → Fin n → ℂ ≃+* ℂ := fun u k => ((τ k).trans τ₀.symm).trans (Function.invFun R' u)
  refine ⟨fun σ => Function.extend (fun k (a : E) => s (R' σ) k a) f 0 fun a : E => σ a, fun σ σ' h => ?_, fun σ k => ?_⟩
  · simp only [show R' σ = R' σ' from funext fun a => h a (le a.2), show (fun a : E => σ a) = _ from funext fun a => h a a.2]
  · have e : R' (s (R' σ) k) = R' σ := funext fun a => by
      have : τ k a = τ₀ a := (hτ k ⟨a, le a.2⟩).trans ((RingHom.congr_fun (Finset.mem_filter.1 (x k).2).2 a).trans (h₀ a).symm)
      simp only [R', s, RingEquiv.trans_apply, this, RingEquiv.symm_apply_apply]
      exact congrFun (Function.invFun_eq (f := R') ⟨σ, rfl⟩) a
    refine ⟨s (R' σ) k, fun a h => congrFun e ⟨a, h⟩, ?_⟩
    simp only [e]
    refine Function.Injective.extend_apply (fun k k' h => x.injective (Subtype.ext (RingHom.ext fun a => ?_))) _ _ k
    exact (hτ k a).symm.trans ((τ₀.symm.injective (RingEquiv.injective _ (congrFun h a))).trans (hτ k' a))
theorem full_rank_integer_matrix_injective_on_rationals {n m : ℕ} {φ : Matrix (Fin n) (Fin m) ℤ} (h : φ.rank = m) :
    Function.Injective (φ.map (Int.cast : ℤ → ℚ)).mulVec := by
  have a := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← Matrix.rank, h, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at a
  have b : LinearIndependent ℤ φ.col := mulVec_injective_iff.1 (LinearMap.ker_eq_bot.1 a)
  have c := (linearIndependent_algebraMap_comp_iff (S := ℚ)).2 b
  rw [mulVec_injective_iff]
  exact c

variable {n m r : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {J : vec_2 n ℝ} {E E' : filtration_structure_filtration_weight_decomposition} {A : Matrix (Fin r) (Fin r) ℤ} {μ ν ξ : Fin r → ℤ}
theorem rank_preservation_under_integer_cast {φ : Matrix (Fin n) (Fin m) ℤ} (h : embedding_data_automorphic_transfer_framework L L' φ) : intertwines_ad L' L (φ.map (Int.cast : ℤ → ℚ)) := fun x => by
  have a : ∀ {k : ℕ} (M : structure_alt_jac k) (v : vec_2 k ℤ), (ad M ℤ v).map (Int.castRingHom ℚ) = ad M ℚ (cast_vec_int_to_rat v) := fun M v =>
    Matrix.ext fun i j => by
      simp only [ad, cast_vec_int_to_rat, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_id, eq_intCast, Int.cast_sum,
        Int.cast_mul]
  have t : ∀ i, φ.map (Int.cast : ℤ → ℚ) * ad L' ℚ (Pi.single i 1) =
      ad L ℚ (φ.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single i 1) * φ.map (Int.cast : ℤ → ℚ) := fun i => by
    have := congrArg (fun M => M.map (Int.castRingHom ℚ)) (h.2 (Pi.single i 1))
    simp only [Matrix.map_mul, a] at this
    rwa [show cast_vec_int_to_rat (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [cast_vec_int_to_rat, Pi.single_apply],
      show cast_vec_int_to_rat (φ *ᵥ Pi.single i 1) = φ.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single i 1 from funext fun j => by simp [cast_vec_int_to_rat]] at this
  rw [pi_eq_sum_univ' x]
  simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, t]
theorem integer_vector_coeq_real (φ : Matrix (Fin n) (Fin m) ℤ) : delta_to_real_matrix φ = map_to_real_x (φ.map (Int.cast : ℤ → ℚ)) := Matrix.ext fun _ _ => by simp [delta_to_real_matrix, map_to_real_x]

theorem cartan_image_property_reflexive : W_x_T_l A μ μ := ⟨0, .z, by simp⟩
theorem negation_of_bounded_function (h : W_x_T_l A μ ν) : W_x_T_l A (-μ) (-ν) := by
  obtain ⟨v, h, rfl⟩ := h
  refine ⟨-v, ?_, by rw [mulVec_neg]; abel⟩
  induction h with
  | z => exact neg_zero (G := Fin r → ℤ).symm ▸ .z
  | s v i _ a =>
    convert weight_lattice_closure.s _ i a using 1
    rw [neg_add, ← Pi.single_neg, neg_vecMul]
    congr 2
    simp only [Pi.sub_apply, Pi.neg_apply]; ring
theorem relation_transitivity_lie_algebra_intertwining (h : W_x_T_l A μ ν) (h' : W_x_T_l A ν ξ) : W_x_T_l A μ ξ := by
  obtain ⟨v, h, rfl⟩ := h
  obtain ⟨w, h', rfl⟩ := h'
  refine ⟨v + w, ?_, by rw [mulVec_add]; abel⟩
  induction h' with
  | z => rwa [add_zero]
  | s w i _ a =>
    convert weight_lattice_closure.s _ i a using 1
    rw [add_assoc, add_vecMul, vecMul_transpose A v, sub_sub]
theorem box {U} (P : root_data_structure L J E A U) (a : J ∈ special_mu_set L) (σ) : P.μ σ ∈ Set.Icc (-1 : Fin r → ℤ) 1 := by
  have : ∀ i, -1 ≤ P.μ σ i ∧ P.μ σ i ≤ 1 := fun i => by
    have e : ad L ℂ (unit_conjugate J) *ᵥ _ = _ := P.eigenvalue_equation_for_P_e σ i
    have c := congrArg (· *ᵥ (σ ∘ P.e i)) (ad_left_cubed_is_neg_self a)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, e, mulVec_smul, smul_smul, ← neg_smul] at c
    have h := smul_left_injective ℂ (bounded_commuting_family.spectrum_ncard P σ i) c
    generalize P.μ σ i = a at h
    have : ((a * (a - 1) * (a + 1) : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination I * h - (a : ℂ) ^ 3 * (I ^ 2 - 1) * I_sq - a * I_sq
    have := Int.cast_eq_zero.1 this
    simp only [mul_eq_zero] at this
    omega
  exact ⟨fun i => (this i).1, fun i => (this i).2⟩
theorem refinement_with_imaginary_part_condition (mv : conjugate_symmetry_step) (P : root_data_structure L J E A ⊤) (j : J ∈ special_mu_set L) (cm : matrix_entrywise_bounded_analytic E) (F : P.normalization_structure) {a : ℂ} (ha : a ∈ E)
    (a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0) (t : (ℂ ≃+* ℂ) → Fin r → ℤ) (ht : ∀ σ σ', (∀ a ∈ E, σ a = σ' a) → t σ = t σ') :
    ∃ J' ∈ affine_set L J, ∃ P' : root_data_structure L J' E A ⊤, P'.normalization_structure ∧ ∀ σ, W_x_T_l A (P.μ σ) (P'.μ σ) ∧
      (0 < (σ a).im → W_x_T_l A (P.μ σ) (t σ) → P'.μ σ = t σ) := by
  classical
  let w := fun σ => if W_x_T_l A (P.μ σ) (t σ) then t σ else P.μ σ
  have w_of_EE_identity : ∀ σ, W_x_T_l A (P.μ σ) (w σ) := fun σ => by
    simp only [w]; split_ifs with h
    exacts [h, cartan_image_property_reflexive]
  have c := fun σ => bounded_commuting_family.conj P σ (σ.trans starRingAut) fun _ _ => rfl
  have w_of_WEx_identity : ∀ σ σ' : ℂ ≃+* ℂ, (∀ a ∈ E, σ a = σ' a) → w σ = w σ' := fun σ σ' h => by
    simp only [w, ht σ σ' h, neg_inj.1 ((c σ).symm.trans (bounded_commuting_family.conj P σ' _ fun a b => congrArg star (h a b)))]
  have q : ∀ σ, W_x_T_l A (P.μ σ) (if 0 < (σ a).im then w σ else -w (σ.trans starRingAut)) := fun σ => by
    split_ifs
    · exact w_of_EE_identity σ
    · have := negation_of_bounded_function (w_of_EE_identity (σ.trans starRingAut))
      rwa [c, neg_neg] at this
  obtain ⟨J', b, P', f, e⟩ := mv _ L J j E r A P cm F _ q fun σ σ' h => by
    have i : (σ' a).im = -(σ a).im := by rw [h a ha]; rfl
    by_cases s : 0 < (σ a).im
    · rw [if_pos s, if_neg (by linarith), w_of_WEx_identity _ σ fun x y => (congrArg star (h x y)).trans (star_star _)]
    · rw [if_neg s, if_pos (by have := lt_of_le_of_ne (not_lt.1 s) (a0 σ); linarith), neg_neg]
      exact w_of_WEx_identity _ _ h
  exact ⟨J', b, P', f, fun σ => e ▸ ⟨q σ, fun x y => by simp only [w, if_pos x, if_pos y]⟩⟩
theorem local_transfer (mv : conjugate_symmetry_step) (r : ℕ) : ∃ k : ℕ, ∀ {n} {L : structure_alt_jac n} {J E E'} {A : Matrix (Fin r) (Fin r) ℤ} (P : root_data_structure L J E A ⊤),
    J ∈ special_mu_set L → matrix_entrywise_bounded_analytic E' → matrix_entrywise_bounded_analytic E → E' ≤ E → k * finrank ℚ E' ≤ finrank ℚ E → P.normalization_structure →
    (∀ σ σ' : ℂ ≃+* ℂ, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') → ∃ J' ∈ affine_set L J, ∃ P' : root_data_structure L J' E A ⊤, P'.normalization_structure ∧
      ∀ σ, W_x_T_l A (P.μ σ) (P'.μ σ) ∧ ∀ ν, W_x_T_l A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨k, f, -, hf⟩ := (Set.finite_Icc (-1 : Fin r → ℤ) 1).fin_param
  refine ⟨k, fun {n L J E E' A} P j bounded_index_implies_property cm le hk F h => ?_⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := p_adic_main_theorem (fun L c => (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := bounded_index_implies_property.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((bounded_index_implies_property.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := refinement_with_imaginary_part_condition mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → W_x_T_l A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := refinement_with_imaginary_part_condition mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf.ge ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', b, P', F', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [bounded_commuting_family.conj P σ _ fun _ _ => rfl]; exact negation_of_bounded_function w)
    exact ⟨σ'.trans starRingAut, by rw [bounded_commuting_family.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
def lift_to_extended_parameter_data {D : data_bundle_almost_complex_lattice_automorphic} (P : root_data_structure D.L D.y₀ E A ⊤) (cm : matrix_entrywise_bounded_analytic E) (t : P.normalization_structure ∧ Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, P.μ σ ≠ 0) : main_hypothesis_bundle_derivation_property_equivalence D E :=
  ⟨1, fun _ => r, fun _ => A, fun _ => ⊤, fun _ => P, cm, ⟨iSup_const, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩, fun _ => t⟩
theorem exponential_decay_bound_on_set (hc : main_structural_properties) (ext : lifting_property_def_spectral_diophantine_framework) (mv : conjugate_symmetry_step) (r : ℕ) : ∃ k : ℕ, ∀ {D : data_bundle_almost_complex_lattice_automorphic} {E E'} {A : Matrix (Fin r) (Fin r) ℤ}
    (P : root_data_structure D.L D.y₀ E' A ⊤), matrix_entrywise_bounded_analytic E' → matrix_entrywise_bounded_analytic E → E' ≤ E → k * finrank ℚ E' ≤ finrank ℚ E →
    ∃ (D' : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), embedding_data_automorphic_transfer_framework D'.L D.L φ ∧ morphism_data_spectral_diophantine_framework D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      complex_structure_matrix D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ ∃ P' : root_data_structure D'.L D'.y₀ E A ⊤, P'.normalization_structure ∧
        ∀ σ, W_x_T_l A (P.μ σ) (P'.μ σ) ∧ ∀ ν, W_x_T_l A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨k, hk⟩ := local_transfer mv r
  refine ⟨k, fun {D E E' A} P bounded_index_implies_property cm le h => ?_⟩
  obtain ⟨n, L, φ, a, b, c, Q, F, e⟩ := ext _ _ _ D.mem _ _ _ P E bounded_index_implies_property cm le
  obtain ⟨J', x, P', y⟩ := hk Q b bounded_index_implies_property cm le h F fun σ σ' h => e ▸ neg_inj.1
    ((bounded_commuting_family.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (bounded_commuting_family.conj P σ' _ fun a b => congrArg star (h a b)))
  rw [e] at y
  refine ⟨⟨n, L, J', connectedComponentIn_subset _ _ x⟩, φ, a, intertwiner_trivial_at_zero hc (rank_preservation_under_integer_cast a) (full_rank_integer_matrix_injective_on_rationals a.1)
    (mem_connectedComponentIn D.mem) (integer_vector_coeq_real φ ▸ b) (integer_vector_coeq_real φ ▸ x), ⟨range_is_submodule_lie_algebra_intertwining (rank_preservation_under_integer_cast a), c.trans (Submodule.span_mono ?_)⟩, P', y⟩
  rintro _ ⟨ω, v, s, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem up (hc : main_structural_properties) (ext : lifting_property_def_spectral_diophantine_framework) (mv : conjugate_symmetry_step) : ultrafilter_limit_structure_probabilistic_independence_bounds_3 := by
  rintro D E' ⟨p⟩
  have i : ∀ j, is_ad_invariant D (p.U j) := fun j x y b => by
    refine Submodule.iSup_induction p.U (motive := fun x => ad D.L ℚ x *ᵥ y ∈ p.U j) (p.sum.1.ge trivial) (fun l x a => ?_)
      (by simp [ad_zero_simultaneous_diagonalization_lie]) fun x x' a a' => by simpa only [ad_additive_adjoint_structure_constants, add_mulVec] using add_mem a a'
    by_cases e : j = l
    · subst e; exact bounded_commuting_family.sub_2 (p.P j) x a y b
    · exact (mem_iff_ad_zero.1 (p.sum.2 j l e b) x a).symm ▸ zero_mem _
  choose W i' c using fun j => (i j).exists_compl_x
  choose F ι π s e _ f _ g using fun j => (i j).exists_decomposition (i' j) (c j)
  choose Q q _ using fun j => pair_preserved_under_map (J' := (F j).y₀) (U' := ⊤) (p.P j) (s j).existence_of_commuting_projection (by rw [← e]; exact map_preservation_lie_algebra_intertwining (s j).existence_of_commuting_projection _)
    (fun l z => ((p.P j).mem l).1 (by
      rw [← bounded_commuting_family.span_implies (p.P j) (β := ι j * π j) (fun x a => by rw [← mulVec_mulVec, f j x a]) l, matrix_map_rat_cast_mul, ← mulVec_mulVec, z,
        mulVec_zero])) (eq_top_iff.2 fun x _ => ⟨_, g j x, (s j).iInf_mem_x x⟩)
  choose k hk using exponential_decay_bound_on_set hc ext mv
  refine ⟨∑ j, k (p.r j), fun E cm le h => le_R_implies_le_E cm (fun j => (s j).hom (e j)) (fun j x => ⟨_, (s j).iInf_mem_x x⟩) (fun x a y _ => ?_)
    fun j => ?_⟩
  · have : ⨆ j, p.U j ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := iSup_le fun j u b => by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← f j u b, mulVec_mulVec, (s j).inverse_map_roundtrip, a, ad_zero_simultaneous_diagonalization_lie, Matrix.mul_zero, zero_mulVec]
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_real_commutes_with_coe, show ad D.L ℚ x = 0 from ext_of_mulVec_single fun l =>
      (LinearMap.mem_ker.1 (this (p.sum.1.ge trivial))).trans (zero_mulVec _).symm, show map_to_real_x 0 = 0 from matrix_rat_cast_zero, zero_mulVec, neg_zero]
  · obtain ⟨D', φ, -, a, b, P', x, y⟩ := hk _ (Q j) p.cm cm le (le_trans (Nat.mul_le_mul_right _
      (Finset.single_le_sum (f := fun j => k (p.r j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) h)
    obtain ⟨-, t1, t2, σ, sum_bounded_by_next_growth⟩ := p.opaque_composition_claim j
    obtain ⟨σ', opaque_implication_3⟩ := (y σ).2 _ cartan_image_property_reflexive
    exact ⟨D', _, a, b, lift_to_extended_parameter_data P' cm ⟨x, t1, t2, σ', by rwa [opaque_implication_3, q]⟩, fun _ σ ν w => (y σ).2 ν (relation_transitivity_lie_algebra_intertwining (y σ).1 w)⟩

theorem is_relation_implies_symmetry_and_dimension {s : ℕ} {B : Matrix (Fin s) (Fin s) ℤ} (h : Is A B) (b : B.IsSymm) : Aᵀ = A ∧ r = s := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨by simpa [IsSymm] using b.submatrix e, Fin.equiv_iff_eq.1 ⟨e⟩⟩
theorem main_proposal_statement_claim : main_proposal_statement := fun hc _ linear_form_in_ideal ext gaussian_sum_modulus dec trace_zero_sl2_subalgebra tower_one_lower_bound _ up D => by
  obtain ⟨m, F, π, a, b⟩ := dec D
  have one : ∀ j, ∃ G α z E, morphism_data_spectral_diophantine_framework (F j) G α z ∧ Nonempty (main_hypothesis_bundle_derivation_property_equivalence G E) := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := linear_form_in_ideal _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    obtain ⟨n, L, φ, e1, e2, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
    have eisenstein_lambert_series : J ≠ 0 := fun z => (a j).2.1 (zero_basepoint_implies_trivial (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := nonzero_mu_component P x' eisenstein_lambert_series
    let G : data_bundle_almost_complex_lattice_automorphic := ⟨n, L, _, e2⟩
    have l : morphism_data_spectral_diophantine_framework (F j) G _ 0 := intertwiner_trivial_at_zero hc (rank_preservation_under_integer_cast e1) (full_rank_integer_matrix_injective_on_rationals e1.1) x (integer_vector_coeq_real φ ▸ e2) (integer_vector_coeq_real φ ▸ mem_connectedComponentIn e2)
    have t : Aᵀ = A ∧ 2 ≤ r → ∃ G α z E, morphism_data_spectral_diophantine_framework (F j) G α z ∧ Nonempty (main_hypothesis_bundle_derivation_property_equivalence G E) := fun t =>
      ⟨G, _, _, E, l, ⟨lift_to_extended_parameter_data (D := G) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩⟩
    rcases gaussian_sum_modulus r A (Set.range P.μ) P.eval_shift_hom.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, s⟩ with h | h | h | h
    · obtain ⟨G', α, z, u, v⟩ := trace_zero_sl2_subalgebra G E r A Q cm f (fun z => s (funext fun i => by
        have := Q.eigenvalue_equation_for_P_e σ i
        rw [show unit_conjugate (delta_to_real_matrix φ *ᵥ J) = 0 from funext fun k => ofReal_eq_zero.2 (congrFun z k), commutator_x, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, e] at this
        simpa using (smul_eq_zero.1 this.symm).resolve_right (bounded_commuting_family.spectrum_ncard Q σ i))) (e ▸ h)
      exact ⟨G', _, _, E, composition_of_intertwiners l u, v⟩
    · exact t ((is_relation_implies_symmetry_and_dimension h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
    · exact t ((is_relation_implies_symmetry_and_dimension h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega)
    · exact t ⟨(is_relation_implies_symmetry_and_dimension h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  choose G α z E' l p using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := exists_partition_of_unity_for_function G
  obtain ⟨γ, -, g⟩ := d.lift_concat (fun j => (a j).2.2.1) b l
  classical
  obtain ⟨r, E, r1, r2, cm, sp, e⟩ := tower_one_lower_bound (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, q, w⟩ := le_R_implies_le_E cm (fun j => (d.submatrix_2 j).hom (d.y0_in_domain_X j)) (fun j x => ⟨_, (d.submatrix_2 j).iInf_mem_x x⟩) (fun x h y _ => by
    rw [partition_of_unity_separation d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show int_to_rat_coe (0 : vec_2 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  refine ⟨D', _, _, _, composition_of_intertwiners g x, ⟨y, E, q, w, r, r1, r2, fun ν n1 shift_two f f1 f2 => sp ν n1 shift_two f f1 (f2.trans
    (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ))))⟩, fun u _ => ?_⟩
  rw [add_zero, rat_det_mul, ← mulVec_mulVec, ← mulVec_add, LinearMap.range_eq_map, span_map_eq_map_span]
  exact ⟨_, mem_real_span_top, rfl⟩
end almost_complex_lattice_automorphic.Top.U
