import Proofs.matrix_ring_homomorphism_maps
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.basis_good_condition
open Matrix NumberField Finset
open Module (finrank)
open L (parabolic_automorphism_structure left_mult_conjugation ad_trace_form_symmetric ad_complex_lifts_real ad_negation_simultaneous_diagonalization_lie)
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

theorem semilinear_sup {E F : vector_field_and_frame_conditions} {σ τ : ℂ ≃+* ℂ} (a : is_vanishing_on_set E σ τ) (b : is_vanishing_on_set F σ τ) : is_vanishing_on_set (E ⊔ F) σ τ := fun _ m =>
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun q => by
    show σ (algebraMap ℚ ℂ q) = τ (algebraMap ℚ ℂ q); simp) a b m
theorem gamma_in_level3_implies_L_property (F : vector_field_and_frame_conditions) [FiniteDimensional ℚ F] (φ : F →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ y : F, σ y = φ y :=
  (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
theorem finsupp_of_tuple (E F : vector_field_and_frame_conditions) [NumberField E] [NumberField ↥(E ⊔ F)] {c : ℕ} (hE : finrank ℚ E ≤ c) (hF : 20 * c ^ 6 ≤ finrank ℚ F)
    (s : Finset (ℂ ≃+* ℂ)) (hs : s.card ≤ c) (f : ℂ → ℝ) (f_i_nonzero : ∀ z, 0 ≤ f z) (ξ : ↥(E ⊔ F)) {A ρ : ℝ} (A1 : 1 ≤ A) (product_triple_homomorphism : 0 ≤ ρ)
    (h_radius_2 : ρ ^ c ^ 3 ≤ A⁻¹) (h : ∀ σ : ℂ ≃+* ℂ, f (σ ξ) ≤ A ^ 8 ∧ ((¬ ∃ τ ∈ s, is_vanishing_on_set F σ τ) → f (σ ξ) ≤ 1 ∧
      (is_vanishing_on_set E σ (.refl ℂ) → f (σ ξ) ≤ ρ))) : ∏ φ : ↥(E ⊔ F) →+* ℂ, f (φ ξ) ≤ A⁻¹ := by
  classical
  choose e he using gamma_in_level3_implies_L_property (E ⊔ F)
  choose u hu using gamma_in_level3_implies_L_property E
  let res := fun φ : ↥(E ⊔ F) →+* ℂ => φ.comp (IntermediateField.inclusion (le_sup_left : E ≤ E ⊔ F)).toRingHom
  have re : ∀ φ z (m : z ∈ E), e φ z = res φ ⟨z, m⟩ := fun φ z m => he φ ⟨z, le_sup_left (a := E) m⟩
  obtain ⟨option_condition, hb⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ ∃ τ ∈ s, is_vanishing_on_set F (e φ) τ := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  obtain ⟨fix, hx⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ is_vanishing_on_set E (e φ) (.refl ℂ) := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  have c_i_in_E : (univ : Finset (E →+* ℂ)).card ≤ c := (Embeddings.card E ℂ).trans_le hE
  have c1 : 1 ≤ c := Module.finrank_pos.trans_le hE
  have h1 : option_condition.card ≤ c * c := by
    refine (card_le_card (t := s.biUnion fun τ => univ.filter fun φ => is_vanishing_on_set F (e φ) τ) fun φ m => by simpa using (hb φ).1 m).trans
      ((card_biUnion_le_card_mul _ _ c fun τ _ => (card_le_card_of_injOn res (fun _ _ => mem_univ _) fun φ a ψ b w =>
        RingHom.ext fun z => ?_).trans c_i_in_E).trans (by gcongr))
    rw [← he, ← he]
    exact semilinear_sup (fun z m => by rw [re φ z m, re ψ z m, w])
      (fun z m => ((mem_filter.1 a).2 z m).trans ((mem_filter.1 b).2 z m).symm) z z.2
  have h2 : 20 * c ^ 6 ≤ c * fix.card := by
    refine hF.trans ((IntermediateField.finrank_le_of_le_right (le_sup_right : F ≤ E ⊔ F)).trans ((Embeddings.card _ ℂ).ge.trans
      ((card_le_card_of_injOn (t := univ ×ˢ fix) (fun φ => (res φ, (u (res φ)).symm.toRingHom.comp φ)) (fun φ _ => ?_)
        fun φ _ ψ _ w => ?_).trans (by rw [card_product]; gcongr))))
    · exact mem_product.2 ⟨mem_univ _, (hx _).2 fun z m => (re _ z m).trans
        ((u (res φ)).symm_apply_eq.2 (hu (res φ) ⟨z, m⟩).symm)⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj w
      rw [a] at b
      exact RingHom.ext fun z => (u (res ψ)).symm.injective (RingHom.congr_fun b z)
  have h3 : c ^ 3 * (8 * option_condition.card + 1) ≤ (fix \ option_condition).card := by
    have := le_card_sdiff option_condition fix
    have : 20 * c ^ 5 ≤ fix.card := Nat.le_of_mul_le_mul_left (le_of_eq_of_le (by ring) h2) c1
    have : c ^ 3 * (8 * option_condition.card + 1) ≤ 8 * c ^ 5 + c ^ 3 := le_of_le_of_eq (b := c ^ 3 * (8 * (c * c) + 1)) (by gcongr) (by ring)
    have : c ^ 3 ≤ c ^ 5 := pow_le_pow_right₀ c1 (by norm_num)
    have : c * c ≤ c ^ 5 := (pow_two c).ge.trans (pow_le_pow_right₀ c1 (by norm_num))
    omega
  have product_triple_le : ρ ≤ 1 := (pow_le_one_iff_of_nonneg product_triple_homomorphism (by positivity)).1 (h_radius_2.trans (inv_le_one_of_one_le₀ A1))
  calc _ ≤ ∏ φ, (if φ ∈ option_condition then A ^ 8 else 1) * (if φ ∈ fix \ option_condition then ρ else 1) := prod_le_prod₀ (fun _ _ => f_i_nonzero _) fun φ _ => by
        obtain ⟨a, b⟩ := h (e φ)
        rw [he] at a b
        rw [← hb, ← hx] at b
        by_cases w : φ ∈ option_condition
        · simpa [w] using a
        · by_cases w' : φ ∈ fix
          exacts [by simpa [w, w'] using (b w).2 w', by simpa [w, w'] using (b w).1]
    _ = (A ^ 8) ^ option_condition.card * ρ ^ (fix \ option_condition).card := by simp only [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
    _ ≤ (A ^ 8) ^ option_condition.card * A⁻¹ ^ (8 * option_condition.card + 1) := mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one product_triple_homomorphism product_triple_le h3).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) h_radius_2 _))) (by positivity)
    _ = A⁻¹ := by rw [pow_succ A⁻¹, ← pow_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]

section
variable {n m : ℕ} {L : structure_alt_jac n} {L₁ : structure_alt_jac m} {ι κ μ : Type} {F : vector_field_and_frame_conditions}
theorem l_function_commutes_with_map (x : vec_2 n ℝ) : left_mult_conjugation L (unit_conjugate x) = (left_mult_conjugation L x).map (↑) := by
  show _ = Complex.ofRealHom.mapMatrix _
  rw [left_mult_conjugation, left_mult_conjugation, two_smul, two_smul, ad_complex_lifts_real]
  simp only [map_add, map_one, map_pow]; rfl
theorem three_way_shifted_sum {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} {ε π : sq_matrix n ℂ} (p : is_isomorphism_data L L₁ J J' ε) (h_vanishing_cardinality : Jᴴ = Jᵀ)
    (h_j_conjugate : J'ᴴ = J'ᵀ) {x : vec_2 n ℂ} {x₁ : vec_2 m ℂ} (e : J' *ᵥ x₁ = ε *ᵥ x) (i : π * ε * π = π * ε ∨ π * ε * π = ε * π)
    (k : πᴴ * transpose_relation L ℂ = transpose_relation L ℂ * π) (t : left_mult_conjugation L x * π = π ∨ left_mult_conjugation L x * π = -π) (a : sq_matrix m ℂ) (h : a = J * π * J') :
    a * a = a ∧ aᴴ * transpose_relation L₁ ℂ = transpose_relation L₁ ℂ * a ∧ (left_mult_conjugation L₁ x₁ * a = a ∨ left_mult_conjugation L₁ x₁ * a = -a) := by
  subst h
  have u : ad L₁ ℂ x₁ * J = J * ad L ℂ x := by rw [← p.left_intertwining, e, ad_mulVec_eq_mul_ad p.e, ← Matrix.mul_assoc, p.b]
  have w : left_mult_conjugation L₁ x₁ * (J * π * J') = J * (left_mult_conjugation L x * π) * J' := by
    simp only [left_mult_conjugation, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← u]
    simp only [Matrix.mul_assoc, ← u]
  have k' := congrArg transpose p.transpose_relation
  simp only [transpose_mul, transpose_transpose, ad_trace_form_symmetric] at k'
  refine ⟨?_, ?_, t.imp (fun t => by rw [w, t]) fun t => by rw [w, t, Matrix.mul_neg, Matrix.neg_mul]⟩
  · rw [show J * π * J' * (J * π * J') = J * (π * (J' * J) * π) * J' by simp only [Matrix.mul_assoc], p.a]
    obtain i | i := i <;> rw [i]
    exacts [by simp only [Matrix.mul_assoc, p.c], by simp only [← Matrix.mul_assoc, p.b]]
  · rw [conjTranspose_mul, conjTranspose_mul, h_vanishing_cardinality, h_j_conjugate, Matrix.mul_assoc, Matrix.mul_assoc, p.transpose_relation, ← Matrix.mul_assoc _ _ J', k]
    simp only [← Matrix.mul_assoc, k']
theorem module_tensor_product [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : matrix_entries_in_field_weight_decomposition_proximity F A) (b : matrix_entries_in_field_weight_decomposition_proximity F B) : matrix_entries_in_field_weight_decomposition_proximity F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem rational_matrix_satisfies_predicate (A : Matrix ι κ ℚ) : matrix_entries_in_field_weight_decomposition_proximity F (map_ofReal_formula A) := fun _ _ => SubfieldClass.ratCast_mem F _
theorem predicate_one_minus_sum [Fintype ι] {π : ι → sq_matrix n ℂ} (a : ∀ i, matrix_entries_in_field_weight_decomposition_proximity F (π i)) : matrix_entries_in_field_weight_decomposition_proximity F (1 - ∑ i, π i) := fun i j =>
  sub_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (by rw [Matrix.sum_apply]; exact sum_mem fun k _ => a k i j)
theorem map_sigma_conjugate_transpose (t : structure_morphism_data F) {A : Matrix ι κ ℂ} (a : matrix_entries_in_field_weight_decomposition_proximity F A) (σ : ℂ ≃+* ℂ) : (A.map σ)ᴴ = (A.map σ)ᵀ :=
  Matrix.ext fun i j => (t.2 _ (t.2 _ (a j i) σ).1 σ).2
theorem maps_into_submodule {U : nat_le_mul_class n} {x : vec_2 n ℝ} (a : x ∈ real_span_lie U) : unit_conjugate x ∈ cons_bit U :=
  L.lie_algebra_galois_descent.2 fun φ => L.toR_mem_span_toR.1 a (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap)
end

section
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q c₁ C C' q₁ : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s} (κ : approximation_data_weight_decomposition_proximity τ c₁ C C' q₁)
def evaluated_family_in_kernel (j : Fin s.R'.m) (g : algebraic_group_decomposition κ.D₁.n) : ℂ :=
  (s.R'.π j * κ.b.J' * map_ofReal_formula g.1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' * map_ofReal_formula g⁻¹.1 * κ.b.J).trace
theorem automorphism_preserves_eigenvector_relation (σ : ℂ ≃+* ℂ) : κ.b.J'.map σ *ᵥ unit_conjugate κ.x' = s.ε.map σ *ᵥ unit_conjugate i.x' := by
  have : κ.b.J' * matrix_int_cast ℂ κ.b.ι = s.ε := by
    have := congrArg (κ.b.J' * ·) κ.b.pair_element.2.2.2.1
    simpa only [← Matrix.mul_assoc, κ.b.pair_element.1, κ.b.pair_element.2.2.1] using this
  rw [← congrArg (·.map σ) this, bounded_mat_mul, ← mulVec_mulVec, approximation_data_weight_decomposition_proximity.x', W.integrality_conditions_main, L.mat_vec_mul_commutes_real_embedding]
  congr 2
  exact Matrix.ext fun a b => by simp [matrix_int_cast]
theorem valuation_power_decay (perturbed_matrix : trace_norm_inequality) (g : algebraic_group_decomposition κ.D₁.n) (hg : parabolic_automorphism_structure κ.D₁.L g.1) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) : ‖σ (evaluated_family_in_kernel κ j g)‖ ≤ has_transition κ.D₁ κ.x' g ∧
    (σ (evaluated_family_in_kernel κ j g) = 0 → κ.b.J.map σ * (s.R'.π j).map σ * κ.b.J'.map σ * map_ofReal_formula g.1 *
      (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) = 0) := by
  have scaling_factor_existence := s.scaling_factor_existence.2.1
  have jp := (relation_preserved_under_b κ.b s.determinant_nat_abs.1.fa.2.2.1).map σ
  obtain ⟨k, e⟩ := (scaling_factor_existence.pr j).2.2.2.2.2 σ
  have hx := maps_into_submodule scaling_factor_existence.pt.1.2.2
  have ceil_t_pow : ∀ k, (s.R'.π k)ᴴ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * s.R'.π k := fun k => by
    rw [← transpose_projection_relation, ← (scaling_factor_existence.pr k).2.2.2.2.1]; rfl
  have T := fun π => three_way_shifted_sum (π := π) jp (map_sigma_conjugate_transpose s.fl.1 κ.b.rat.1 σ) (map_sigma_conjugate_transpose s.fl.1 κ.b.rat.2.1 σ) (automorphism_preserves_eigenvector_relation κ σ)
  have := perturbed_matrix κ.D₁ g (κ.b.J.map σ * s.R'.π k * κ.b.J'.map σ) (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) _ κ.x'
    (κ.b.quarter_min.2.2.1.2.2.2.1 _ scaling_factor_existence.pt.1.1) hg (l_function_commutes_with_map _) fun a m => (List.mem_pair.1 m).elim
    (T _ (.inl (projection_idempotent_on_subspace s.R' k jp.e)) (ceil_t_pow k) ?_ a) (T _ (.inr (eigenvector_separation fun y => ?_)) ?_ (.inl (eigenvector_separation fun y => ?_)) a)
  · rw [evaluated_family_in_kernel, trace_mul_comm, map_trace_matrix]
    simpa only [bounded_mat_mul, reduction_idempotent, complement_of_sum_fixed_by_sigma σ scaling_factor_existence, e, Matrix.mul_assoc] using this
  · obtain ⟨β, w⟩ : ∃ β : ℂ, left_mult_conjugation D.L (unit_conjugate i.x') * s.R'.π k = β • s.R'.π k := ⟨1 + 2 * (s.R'.α k (unit_conjugate i.x') * s.R'.α k (unit_conjugate i.x')), by
      rw [left_mult_conjugation, pow_two, add_mul, one_mul, smul_mul_assoc, mul_assoc, pi_k_right_eigenvalue s.R' k hx, mul_smul_comm, pi_k_right_eigenvalue s.R' k hx, add_smul,
        one_smul, mul_smul, mul_smul]⟩
    have := congrArg (HMul.hMul (left_mult_conjugation D.L (unit_conjugate i.x'))) w
    rw [← mul_assoc, L.left_mult_involution (L.ad_left_cubed_is_neg_self (connectedComponentIn_subset _ _ scaling_factor_existence.pt.1.1)), one_mul, mul_smul_comm, w] at this
    have : ((β - 1) * (β + 1)) • s.R'.π k = 0 := by
      rw [show (β - 1) * (β + 1) = β * β - 1 by ring, sub_smul, mul_smul, ← this, one_smul, sub_self]
    rw [w]
    obtain z | z := smul_eq_zero.1 this
    · exact (mul_eq_zero.1 z).imp (fun z => by rw [sub_eq_zero.1 z, one_smul]) fun z => by
        rw [eq_neg_of_add_eq_zero_left z, neg_smul, one_smul]
    · exact .inl (by rw [z, smul_zero])
  · simp only [← mulVec_mulVec]
    exact complement_projection_fixes_T s.R' (projection_preserves_T s.R' jp.e (complement_projection_maps_into_T s.R' y))
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_sum, sub_mul, mul_sub, sum_mul, mul_sum, one_mul, mul_one]
    simp only [ceil_t_pow]
  · rw [← mulVec_mulVec, left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec _ (ad _ _ _),
      (s.R'.span_covers_top _ hx).1 _ (complement_projection_maps_into_T s.R' y), mulVec_zero, smul_zero, add_zero]
theorem p_adic_norm_of_element (τ : auxiliary_data_weight_decomposition_proximity s) (l : e7_structure) : ‖(τ.N : ℚ_[l])‖ = if l ∈ τ.𝓛 then ((l.1 : ℝ) ^ τ.a l)⁻¹ else 1 := by
  rw [auxiliary_data_weight_decomposition_proximity.N, Nat.cast_prod, norm_prod, ← prod_ite_eq' τ.𝓛 l fun l' => ((l.1 : ℝ) ^ τ.a l')⁻¹]
  refine prod_congr rfl fun l' _ => ?_
  rw [p_adic_norm_formula l (pow_pos l'.2.pos _), l'.2.factorization_pow, Finsupp.single_apply]
  by_cases e : l' = l
  · rw [if_pos e, if_pos (show l'.1 = l.1 from e ▸ rfl)]
  · rw [if_neg e, if_neg fun z => e (Subtype.ext z), pow_zero, inv_one]
theorem lift_to_QD (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) (τ : auxiliary_data_weight_decomposition_proximity s) {A : sq_matrix D.n ℂ} (hA : matrix_entries_in_field_weight_decomposition_proximity i.F A) (h : ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0) (j : Fin s.R'.m) (hj : ad D.L ℂ (s.R'.z j) * i.e ≠ 0) :
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := by
  have scaling_factor_existence := s.scaling_factor_existence.2.1
  obtain ⟨w₁, w₂, w₃, w₄⟩ := τ.top_level_sigma_equals_base.w
  have matrix_conjugate : ∀ σ, is_vanishing_on_set i.F σ (.refl ℂ) → ∀ j k, (s.R'.π k).map σ = s.R'.π j → s.R'.π k * A * (1 - ∑ j, s.R'.π j) = 0 →
      s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := fun σ a j k e z => by
    rw [← e, ← map_sigma_eq_id_under_condition σ hA a, ← complement_of_sum_fixed_by_sigma σ scaling_factor_existence, ← bounded_mat_mul, ← bounded_mat_mul, z]; exact Matrix.map_zero _ (map_zero σ)
  obtain ⟨σ, hσ, w⟩ : ∃ σ, is_vanishing_on_set i.F σ (.refl ℂ) ∧ s.R'.α j (σ ∘ τ.hw) ≠ 0 := by
    by_contra! w
    exact hj (((mod_p_ring_hom _ _ D.L D'.L ℂ _ s.R' _ _ _ (L.M_nonsingular D.mem) (L.M_nonsingular D'.mem) s.determinant_nat_abs.2.2.1 s.determinant_nat_abs.2.2.2.2.1).2.2.2 j).2.1
      fun a m => Submodule.span_le (p := LinearMap.ker (s.R'.α j)).2 (by rintro _ ⟨σ, p, rfl⟩; exact w σ p)
        (s.hy.2.2.2.2.2.2.2.1 _ w₁ w₂ w₃ (fun z m => let ⟨k, e⟩ := spec w₄ m; ⟨k, by simpa using e⟩) a m))
  obtain ⟨k, e⟩ := (scaling_factor_existence.pr j).2.2.2.2.2 σ.symm
  replace e : (s.R'.π k).map σ = s.R'.π j := e ▸ Matrix.ext fun a b => σ.apply_symm_apply _
  refine matrix_conjugate σ hσ j k e ?_
  obtain ⟨m, hm⟩ := alpha_k_is_integer s.R' k w₁ w₄
  obtain l | rfl | l := lt_trichotomy m 0
  · refine matrix_conjugate starRingAut (fun z m => (s.fl.1.2 z m (.refl ℂ)).2) k (s.R'.star_pair_index k) ((scaling_factor_existence.pr _).2.2.2.2.1.trans (by rw [involution_is_involutive_spectral_height_and_semilinear_maps]))
      (h _ (wt_subset_lo (j := m) (by omega) (mem_wt_iff_eigenvalue.2 ?_)))
    rw [ad_negation_simultaneous_diagonalization_lie, neg_mulVec, ((s.R'.span_covers_top _ w₁).2 _).1, ((s.R'.span_covers_top _ w₁).2 _).2, hm, neg_smul, neg_neg]
  · have := congrArg (·.map σ) (pi_k_right_eigenvalue s.R' k w₁)
    simp only [bounded_mat_mul, map_ad_map, e, pi_k_right_eigenvalue s.R' j (map_le_map_mulVecLin σ w₁), hm, Int.cast_zero, zero_smul, Matrix.map_zero _ (map_zero σ)] at this
    exact absurd ((s.R'.existence_of_commuting_projection j).2.1.symm.trans (by rw [(smul_eq_zero.1 this).resolve_left w, zero_mulVec])) (s.R'.existence_of_commuting_projection j).1
  · refine h _ (wt_subset_lo (j := -m) (by omega) (mem_wt_iff_eigenvalue.2 ?_))
    rw [ad_negation_simultaneous_diagonalization_lie, neg_mulVec, ((s.R'.span_covers_top _ w₁).2 _).1, hm, Int.cast_neg, neg_smul]
end

theorem property_B_monotone_in_R (auxiliary_result_B : uniform_bounded_prime_existence) (conjunction_implies_target : trace_valuation_bound_weight_decomposition_proximity_3) (perturbed_matrix : trace_norm_inequality) (instance_algebraic_integer_cardinality_3 : product_formula_bound) (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) : hat_predicate := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := conjunction_implies_target c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta chain_tails_property hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta chain_tails_property
  have scaling_factor_existence := s.scaling_factor_existence.2.1
  have jp := relation_preserved_under_b κ.b s.determinant_nat_abs.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (lift_to_QD mod_p_ring_hom τ (module_tensor_product (module_tensor_product κ.b.rat.2.1 (rational_matrix_satisfies_predicate (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, complement_projection_fixes_T s.R' hy, zero_mulVec] using this
  have ar := fun σ => valuation_power_decay κ perturbed_matrix (a * a'⁻¹) (mul_mem ta.1 (inv_mem chain_tails_property.1)).1.1.1 σ j
  by_contra ne
  have x0 : evaluated_family_in_kernel κ j (a * a'⁻¹) ≠ 0 := fun z => ne (eigenvector_separation fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * map_ofReal_formula (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, projection_idempotent_on_subspace s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, complement_projection_fixes_T s.R' (projection_preserves_T s.R' jp.e (complement_projection_maps_into_T s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.quarter_min.2.1
  have p0 := ta.2.1
  have := s.scaling_factor_existence.1.pt.2.2.1
  have := scaling_factor_existence.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have h_matrix_proximity : ∀ j, matrix_entries_in_field_weight_decomposition_proximity (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((scaling_factor_existence.pr j).2.2.1 p r))
  have h_aux_5 : matrix_entries_in_field_weight_decomposition_proximity (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have substitution_preserves_property : matrix_entries_in_field_weight_decomposition_proximity (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = evaluated_family_in_kernel κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    module_tensor_product (module_tensor_product (module_tensor_product (module_tensor_product (module_tensor_product (module_tensor_product (module_tensor_product (h_matrix_proximity j) substitution_preserves_property) (rational_matrix_satisfies_predicate _)) h_aux_5) (predicate_one_minus_sum h_matrix_proximity)) substitution_preserves_property) (rational_matrix_satisfies_predicate _)) h_aux_5 p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have sign_eq_eval : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (evaluated_family_in_kernel κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have eigenvalue_condition_pullback : 1 ≤ q₁ + q₂ + H := by omega
  have := instance_algebraic_integer_cardinality_3 _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right eigenvalue_condition_pullback (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.scaling_factor_existence.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := gamma_in_level3_implies_L_property _ φ
    have := (ar σ).1.trans hH
    simp only [← e, sign_eq_eval, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : e7_structure, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (auxiliary_result_B 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, p_adic_norm_of_element]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, height_zero_real, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (height_one_inv_le_two l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.scaling_factor_existence.2.2
    refine finsupp_of_tuple _ _ s.scaling_factor_existence.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (evaluated_family_in_kernel κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [sign_eq_eval, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, sum_problem_instance_parameters⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (sum_problem_instance_parameters fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := gamma_in_level3_implies_L_property _ φ
    have embed_to_r_vector : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := embed_to_r_vector _ q0
    have sum_problem_instance_parameters := embed_to_r_vector _ p0
    have h_wronskian_pair := fun j => valuation_bound_of_mapped_matrix σ auxiliary_result_B (τ.v l).toVal (scaling_factor_existence.pr j).2.1 κ.num.1 q0
    have j_invariant_shifted_product := valuation_bound_of_mapped_matrix σ auxiliary_result_B (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have valuation_bound_11 := valuation_bound_of_mapped_matrix σ auxiliary_result_B (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have index_three := valuation_rank_identity_minus_sum ((one_le_inv₀ u₁).2 (n1 _)) h_wronskian_pair
    have G : ∀ a a', κ.structure_morphism_data q₂ a → κ.structure_morphism_data q₂ a' → lifting_condition_integrality_embedding_bounded (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (map_ofReal_formula (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← decomposition_kappa_map (τ.v l), map_mul, map_inv, valuation_of_natural_at_least_one_over_n]
        exact valuation_rank_map_preservation _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := main_convergence_result_torus_fourier_theta_series ((((((((h_wronskian_pair j).mul valuation_bound_11 (by positivity) (by positivity)).mul (G a a' ta chain_tails_property) (by positivity) (by positivity)).mul j_invariant_shifted_product
      (by positivity) (by positivity)).mul index_three (by positivity) (by positivity)).mul valuation_bound_11 (by positivity) (by positivity)).mul
      (G a' a chain_tails_property ta) (by positivity) (by positivity)).mul j_invariant_shifted_product (by positivity) (by positivity)) (by positivity)
    rw [← e, sign_eq_eval, mul_right_comm, map_mul, map_mul, evaluated_family_in_kernel, map_trace_matrix, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [bounded_mat_mul, reduction_idempotent, map_preserves_matrix_subtraction, one_matrix_degree_bound, map_finset_sum_matrix, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end almost_complex_lattice_automorphic.weight_decomposition_proximity.basis_good_condition
