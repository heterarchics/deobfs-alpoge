import Proofs.torus_galois_span

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.bounded_prime_existence
open Matrix Finset almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.A Polynomial
open filtration_structure_module_map_teichmuller_2 (is_maximal_toroidal_subalgebra)
open filtration_structure_module_map_teichmuller_2.H (exists_root_at_places mod_p_ring_hom probability_x)
open E (vector_field_and_frame_conditions)
section
variable {n m : ℕ} {R : Type} [Field R] [CharZero R] {L : structure_alt_jac n} {L' : structure_alt_jac m} {v : vec_2 n R}
abbrev mod_p_map (R : Type) [Field R] [CharZero R] (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) R := A.map (Rat.castHom R)
theorem pad_index_with_zeros (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ v = 0) : v = 0 :=
  _root_.funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
theorem map_mulVec_rational_matrix (φ : R →ₗ[ℚ] ℚ) (A : Matrix (Fin m) (Fin n) ℚ) (v : vec_2 n R) : φ ∘ (mod_p_map R A *ᵥ v) = A *ᵥ (φ ∘ v) := _root_.funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem linear_form_commutes_adjugate (φ : R →ₗ[ℚ] ℚ) (v : vec_2 n R) (a : vec_2 n ℚ) : φ ∘ (ad L R v *ᵥ smul_linear_map R a) = ad L ℚ (φ ∘ v) *ᵥ a := by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie _ a, ← map_mulVec_rational_matrix, mod_p_map, good_filter]
  exact _root_.funext fun _ => map_neg φ _
theorem lift_matvec_compat (A : Matrix (Fin m) (Fin n) ℚ) (a : vec_2 n ℚ) : mod_p_map R A *ᵥ smul_linear_map R a = smul_linear_map R (A *ᵥ a) := (matrix_vecMul_map_commutes (Rat.castHom R) A a).symm
theorem ext_evaluation_commutes {A B : Matrix (Fin m) (Fin n) R} (h : ∀ a, A *ᵥ smul_linear_map R a = B *ᵥ smul_linear_map R a) : A = B := Matrix.ext fun i j => by
  simpa [mulVec, dotProduct, smul_linear_map, Pi.single_apply, apply_ite] using congrFun (h (Pi.single j 1)) i
theorem lift_additive_local_solvability_and_orthogonality (a b : vec_2 n ℚ) : smul_linear_map R (a + b) = smul_linear_map R a + smul_linear_map R b := _root_.funext fun _ => Rat.cast_add _ _
theorem intertwining_lift {α : Matrix (Fin m) (Fin n) ℚ} (h : ∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) (v : vec_2 n R) :
    mod_p_map R α * ad L R v = ad L' R (mod_p_map R α *ᵥ v) * mod_p_map R α := ext_evaluation_commutes fun a => sub_eq_zero.1 (pad_index_with_zeros fun φ => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, lift_matvec_compat, show ∀ a b : vec_2 m R, φ ∘ (a - b) = φ ∘ a - φ ∘ b from fun _ _ =>
    _root_.funext fun _ => map_sub φ _ _, map_mulVec_rational_matrix, linear_form_commutes_adjugate, linear_form_commutes_adjugate, map_mulVec_rational_matrix, mulVec_mulVec, h, mulVec_mulVec, sub_self])
theorem eigenfunctional_existence (v : vec_2 n R) : ∃ ω : vec_2 n R →ₗ[R] R, v ≠ 0 → ∀ t s, ad L R t *ᵥ v = s • v → ω t = s := by
  by_cases h : v = 0
  · exact ⟨0, fun k => (k h).elim⟩
  obtain ⟨j, k⟩ := Function.ne_iff.1 h
  exact ⟨(v j)⁻¹ • LinearMap.proj j ∘ₗ (-(ad L R v).mulVecLin), fun _ t s e => by
    show (v j)⁻¹ * (-(ad L R v *ᵥ t)) j = s
    rw [← ad_antisymmetric_simultaneous_diagonalization_lie, e, Pi.smul_apply, smul_eq_mul, mul_comm, mul_inv_cancel_right₀ k]⟩
end
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {U V 𝔱 : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ} {δ : sq_matrix D.n ℚ} {v w : vec_2 D.n ℂ}
theorem orthogonal_symmetry (h : U ≤ D.exists_commute V) : V ≤ D.exists_commute U := fun a p => mem_iff_ad_zero.2 fun b q => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_iff_ad_zero.1 (h q) a p, neg_zero]
theorem orthogonal_sup (a : U ≤ D.exists_commute U) (b : V ≤ D.exists_commute V) (c : U ≤ D.exists_commute V) : U ⊔ V ≤ D.exists_commute (U ⊔ V) :=
  sup_le (orthogonal_symmetry (sup_le a (orthogonal_symmetry c))) (orthogonal_symmetry (sup_le c b))
theorem subset_of_avoidance_set : D.Sub (D.exists_commute U) := fun a p b q => mem_iff_ad_zero.2 fun c r => by
  rw [twisted_discriminant, mem_iff_ad_zero.1 p c r, mem_iff_ad_zero.1 q c r, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]
theorem orthogonal_antitone (h : U ≤ V) : cons_bit U ≤ cons_bit V := fun _ p => lie_algebra_galois_descent.2 fun φ => h (lie_algebra_galois_descent.1 p φ)
theorem image_of_element_in_subalgebra {a} (h : a ∈ U) : smul_linear_map ℂ a ∈ cons_bit U := Submodule.subset_span ⟨a, h, rfl⟩
theorem span_sup_distributive : cons_bit (U ⊔ V) ≤ cons_bit U ⊔ cons_bit V := span_le_iff fun _ h => by
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 h
  exact lift_additive_local_solvability_and_orthogonality (R := ℂ) a b ▸ Submodule.add_mem_sup (image_of_element_in_subalgebra p) (image_of_element_in_subalgebra q)
theorem ad_orthogonality_under_ordering (h : U ≤ D.exists_commute V) (a : v ∈ cons_bit V) (b : w ∈ cons_bit U) : ad D.L ℂ v *ᵥ w = 0 :=
  span_le_iff (W := LinearMap.ker (ad D.L ℂ v).mulVecLin) (fun c p => pad_index_with_zeros fun φ => (linear_form_commutes_adjugate φ v c).trans (mem_iff_ad_zero.1 (h p) _ (lie_algebra_galois_descent.1 a φ))) b
theorem commute_via_all_linear_maps (h : ad D.L ℂ v *ᵥ w = 0) : Commute (ad D.L ℂ v) (ad D.L ℂ w) := sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, h, ad_zero_simultaneous_diagonalization_lie])
theorem trivial_kernel_implies_ordering (h : D.shift_deriv U = ⊥) : U ≤ D.exists_commute U := fun a p => mem_iff_ad_zero.2 fun b q => h.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
theorem mt_implies (mt : is_maximal_toroidal_subalgebra D 𝔱 x) : D.matrix_entrywise_bounded_analytic x :=
  have l : D.minimal_sub_object x ≤ 𝔱 := sInf_le mt.1.2
  ⟨mt.1.1, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact (mt.2 b).1 (l q) a (l p))⟩
def bounded_coefficient_condition_bounded_growth_radical (x : vec_2 D.n ℝ) (W : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ) : Prop := W ≤ cons_bit (D.minimal_sub_object x) ∧ ∀ (ι : Type) [Fintype ι] (m : ι → ℚ) (w : ι → vec_2 D.n ℂ)
  (ω : ι → vec_2 D.n ℂ →ₗ[ℂ] ℂ), (∀ i, m i ≠ 0 → w i ≠ 0 ∧ ∀ z ∈ cons_bit (D.minimal_sub_object x), ad D.L ℂ z *ᵥ w i = ω i z • w i) →
    W ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i) → cons_bit (D.minimal_sub_object x) ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i)
theorem implies_local_solvability_and_orthogonality {W} (c : D.matrix_entrywise_bounded_analytic x) (h : eigenvector_linear_independence x W) : bounded_coefficient_condition_bounded_growth_radical x W := ⟨h.1, fun ι _ m w ω a b z p => by
  let e := (Fintype.equivFin {i // m i ≠ 0}).symm
  obtain ⟨d, A, -, d0, q, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_vectors (fun j => m (e j)) (fun j => m (e j))
  have k : ∀ z, ∑ j, A j * ω (e j) z = d * (∑ i, (m i : ℂ) • ω i) z := fun z => by
    rw [LinearMap.sum_apply, mul_sum]
    refine Fintype.sum_of_injective (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun i r => ?_) fun j => ?_
    · simp [show m i = 0 from by_contra fun s => r ⟨e.symm ⟨i, s⟩, by simp⟩]
    · have : (A j : ℂ) = d * m (e j) := by exact_mod_cast (congrFun q j : (A j : ℚ) = d * m (e j))
      rw [this, mul_assoc]; rfl
  have matrix_int_cast : twist_unit x = D.minimal_sub_object x := inf_eq_left.2 (trivial_kernel_implies_ordering c.2)
  have := h.2 _ A _ _ (fun j => matrix_int_cast ▸ a _ (e j).2) (fun z p => by
    rw [k, sup_le b (span_le_iff fun a r => by rw [c.2.le r]; exact (_root_.funext fun _ => Rat.cast_zero : smul_linear_map ℂ 0 = 0) ▸ zero_mem _) p.2, mul_zero]) z (matrix_int_cast ▸ p)
  exact (mul_eq_zero.1 ((k z).symm.trans this)).resolve_left (Nat.cast_ne_zero.2 d0.ne')⟩
theorem both {l : ℕ} [Fact l.Prime] (theta_log_map : p_adic_log_spectrum_bound) (P : transcendental_witness l) (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering) (fin : exists_torsion_bound) {C : D.galois_descent_data_approximation_admissibility} {C' : D'.galois_descent_data_approximation_admissibility} {k k' : vector_field_and_frame_conditions} {y'}
    (h : C.monotone_predicate_le k y) (h' : C'.monotone_predicate_le k' y') {W} (H : ∀ σ g X g' X', TransferData C y σ g X → TransferData C' y' σ g' X' → P.j ∘ X' ∈ h_nonzero C' k' y' P → P.j ∘ X ∈ W) :
    h_nonzero C k y P ≤ W := by
  obtain ⟨E, f, a, b⟩ := deep theta_log_map P opaque_implication_3 fin h'
  have := h.2.1
  rw [← independence_of_extension theta_log_map P (le_sup_left : k ≤ k ⊔ E)]
  refine span_le_iff_galois_condition.2 fun σ g X s r => ?_
  obtain ⟨g', X', r'⟩ := b σ fun c p => s c ((le_sup_right : E ≤ k ⊔ E) p)
  exact H σ g X g' X' r r' (span_le_iff_galois_condition.1 le_rfl σ g' X' (fun c p => s c ((le_sup_right : E ≤ k ⊔ E) (a p))) r')
def good_pair_structure_good_pair_approximation (π : sq_matrix D.n ℂ) : Prop := π * π = π ∧ ∀ σ : fixed_weight_structure, (π.map σ)ᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * (π.map σ).map (starRingEnd ℂ)
theorem param_matrix (sep : uniqueness_via_bilinear_form) (property_N : unit_eigenvalue_condition) (mt : is_maximal_toroidal_subalgebra D 𝔱 x) : ∃ (S : Finset ℂ) (f : ℂ → sq_matrix D.n ℂ) (ω : ℂ → vec_2 D.n ℂ →ₗ[ℂ] ℂ) (r : ℂ → ℕ),
    ∑ b ∈ S, f b = 1 ∧ (∀ b ∈ S, f b ≠ 0 ∧ 0 < r b ∧ (f b).trace = r b ∧ ∀ t ∈ cons_bit 𝔱, ad D.L ℂ t * f b = ω b t • f b ∧
      f b * ad D.L ℂ t = ω b t • f b) ∧ ∀ T ⊆ S, good_pair_structure_good_pair_approximation (∑ b ∈ T, f b) ∧ ∀ Z, (∀ b ∈ T, ∀ c ∈ S, c ∉ T → ∃ t ∈ cons_bit 𝔱, ω b t ≠ ω c t ∧
        Commute Z (ad D.L ℂ t)) → Commute (∑ b ∈ T, f b) Z := by
  obtain ⟨δ, sp, -⟩ := sep D 𝔱 x mt
  obtain ⟨ω, _, hω⟩ := tor mt sp
  have K := filtration_structure_module_map_teichmuller_2.H.complex_roots_split_minpoly sp.2.2.1
  have fx : ∀ (R : Type) [Field R] [CharZero R] (t : vec_2 D.n R), (∀ φ : R →ₗ[ℚ] ℚ, φ ∘ t ∈ 𝔱) → mod_p_map R δ *ᵥ t = t := fun R _ _ t p =>
    sub_eq_zero.1 (pad_index_with_zeros fun φ => (_root_.funext fun _ => map_sub φ _ _ : _ = φ ∘ _ - φ ∘ t).trans (by
      rw [map_mulVec_rational_matrix, sp.1.2.2 _ (p φ), sub_self]))
  have nm := (property_N D x mt.1.1 δ sp.1.1.1 sp.1.2.1 (fx ℝ x (toR_mem_span_toR.1 mt.1.2.2))).2.2.1
  have hm : parabolic_automorphism_structure D.L (mod_p_ring_hom ℂ δ) := intertwining_lift sp.1.1.1
  have e1 : ∀ b, mod_p_ring_hom ℂ δ * probability_x (exists_root_at_places δ) δ b = b • probability_x (exists_root_at_places δ) δ b := fun b => Matrix.ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, K.span_covers_top, smul_mulVec]
  have e2 : ∀ b ∈ exists_root_at_places δ, ∀ c ∈ exists_root_at_places δ, probability_x (exists_root_at_places δ) δ b * probability_x (exists_root_at_places δ) δ c = if b = c then probability_x (exists_root_at_places δ) δ c else 0 := fun b p c q =>
    Matrix.ext_iff_mulVec.2 fun v => by
      rw [← mulVec_mulVec]
      split_ifs with s
      · exact filtration_structure_module_map_teichmuller_2.H.lagrange_interp_eigenvalue_identity p (s ▸ K.span_covers_top _ v)
      · exact (filtration_structure_module_map_teichmuller_2.H.aeval_eigenvector_matrix_eigenvalue_integrality (K.span_covers_top c v) _).trans (by
          rw [coe_aeval_eq_eval, show eval c _ = 0 from Lagrange.eval_basis_of_ne (v := id) s q, zero_smul, zero_mulVec])
  have g_inverse_lipschitz : ∀ b ∈ exists_root_at_places δ, ∀ t ∈ cons_bit 𝔱, ad D.L ℂ t * probability_x (exists_root_at_places δ) δ b = ω b t • probability_x (exists_root_at_places δ) δ b ∧
      probability_x (exists_root_at_places δ) δ b * ad D.L ℂ t = ω b t • probability_x (exists_root_at_places δ) δ b := fun b p t q => by
    have c : Commute (ad D.L ℂ t) (probability_x (exists_root_at_places δ) δ b) := Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ _)
      ((hm t).trans (by rw [show mod_p_ring_hom ℂ δ *ᵥ t = t from fx ℂ t (lie_algebra_galois_descent.1 q)])).symm
    rw [← c.eq, and_self]
    exact Matrix.ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, (hω b p).1 t q _ (K.span_covers_top b v), smul_mulVec]
  have cut : ∀ {p q : ℂ → sq_matrix D.n ℂ} {Z : sq_matrix D.n ℂ}, ∑ b ∈ exists_root_at_places δ, p b = 1 → ∑ b ∈ exists_root_at_places δ, q b = 1 → ∀ T ⊆ exists_root_at_places δ,
      (∀ b ∈ T, ∀ c ∈ exists_root_at_places δ, c ∉ T → p b * Z * q c = 0 ∧ p c * Z * q b = 0) → (∑ b ∈ T, p b) * Z = Z * ∑ b ∈ T, q b :=
    fun {p q Z} a a' T s h => by
      rw [← mul_one (_ * Z), ← a', ← sum_sdiff s, mul_add, ← one_mul (Z * _), ← a, ← sum_sdiff s, add_mul, ← mul_assoc, ← mul_assoc,
        add_left_inj, sum_mul _ _ Z, sum_mul _ _ Z, sum_mul_sum, sum_mul_sum, sum_eq_zero fun b u => sum_eq_zero fun c w =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).1, sum_eq_zero fun c w => sum_eq_zero fun b u =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).2]
  have z0 : ∀ {a b : ℂ} {Y : sq_matrix D.n ℂ}, a ≠ b → a • Y = b • Y → Y = 0 := fun n e => by_contra fun h => n (smul_left_injective ℂ h e)
  refine ⟨exists_root_at_places δ, _, ω, fun b => Module.finrank ℂ (LinearMap.range (toLin' (probability_x (exists_root_at_places δ) δ b))), K.one_2, fun b p => ?_, fun T s =>
    ⟨⟨?_, fun σ => ?_⟩, fun Z h => cut K.one_2 K.one_2 T s fun b p c q n => ?_⟩⟩
  · obtain ⟨v, v0, e⟩ := filtration_structure_module_map_teichmuller_2.H.root_gives_eigenvector p
    have i := filtration_structure_module_map_teichmuller_2.H.lagrange_interp_eigenvalue_identity p e
    refine ⟨fun z => v0 (by rw [← i, z, zero_mulVec]), Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, v, i⟩, fun z =>
      v0 (congrArg Subtype.val z)⟩, ?_, g_inverse_lipschitz b p⟩
    rw [← trace_toLin'_eq]
    exact (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [e2 b p b p, if_pos rfl]))).trace
  · rw [sum_mul_sum]
    exact sum_congr rfl fun b p => (sum_congr rfl fun c q => e2 b (s p) c (s q)).trans (by rw [sum_ite_eq, if_pos p])
  · have mp : ∀ τ : ℂ →+* ℂ, ∑ b ∈ exists_root_at_places δ, τ.mapMatrix (probability_x (exists_root_at_places δ) δ b) = 1 ∧ ∀ b, mod_p_ring_hom ℂ δ * τ.mapMatrix (probability_x (exists_root_at_places δ) δ b) =
        τ b • τ.mapMatrix (probability_x (exists_root_at_places δ) δ b) := fun τ => ⟨by rw [← map_sum, K.one_2, map_one], fun b => by
      rw [← show τ.mapMatrix (mod_p_ring_hom ℂ δ) = mod_p_ring_hom ℂ δ from Matrix.ext fun _ _ => map_ratCast τ _, ← map_mul, e1]
      exact Matrix.ext fun _ _ => map_mul τ _ _⟩
    obtain ⟨a1, a2⟩ := mp σ
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := mp ((starRingEnd ℂ).comp σ)
    have o := hm.transpose_relation (g' := mod_p_ring_hom ℂ δ⁻¹) (by rw [← map_mul, mul_nonsing_inv _ sp.1.2.1.isUnit, map_one])
    have k : ∀ b, ∀ c ∈ exists_root_at_places δ, b ≠ c → ((σ : ℂ →+* ℂ).mapMatrix (probability_x (exists_root_at_places δ) δ b))ᵀ * transpose_relation D.L ℂ *
        ((starRingEnd ℂ).comp σ).mapMatrix (probability_x (exists_root_at_places δ) δ c) = 0 := fun b c q n => z0 (σ.injective.ne n) (by
      have u : σ c * starRingEnd ℂ (σ c) = 1 := by rw [Complex.mul_conj', nm _ (ring_equiv_preserves_roots σ (theta3_eq_iff_orbit.1 q))]; simp
      conv_rhs => rw [← o, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, a2, k_leq_R_bound, transpose_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [show σ c * ((starRingEnd ℂ).comp σ) c = 1 from u, one_smul, smul_mul_assoc]; rfl)
    have := cut (p := fun b => ((σ : ℂ →+* ℂ).mapMatrix (probability_x (exists_root_at_places δ) δ b))ᵀ) (by rw [← transpose_sum, a1, transpose_one]) bound_iterated T s
      fun b p c q n => ⟨k b c q fun e => n (e ▸ p), k c b (s p) fun e => n (e ▸ p)⟩
    rwa [← transpose_sum, ← map_sum, ← map_sum] at this
  · obtain ⟨t, m, d, z⟩ := h b p c q n
    have k : ∀ b ∈ exists_root_at_places δ, ∀ c ∈ exists_root_at_places δ, ω b t ≠ ω c t → probability_x (exists_root_at_places δ) δ b * Z * probability_x (exists_root_at_places δ) δ c = 0 := fun b p c q d => z0 d (by
      rw [← mul_smul_comm (ω c t), ← (g_inverse_lipschitz c q t m).1, ← mul_assoc, mul_assoc _ Z (ad D.L ℂ t), z.eq, ← mul_assoc, (g_inverse_lipschitz b p t m).2,
        smul_mul_assoc, smul_mul_assoc])
    exact ⟨k b (s p) c q d, k c q b (s p) d.symm⟩

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.bounded_prime_existence
