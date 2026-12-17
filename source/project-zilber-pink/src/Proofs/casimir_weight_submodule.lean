import Proofs.spectral_decomposition_triangular
import Proofs.exponential_sum_convexity
import Proofs.rational_span_characterization
import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core.auto_prop
open Matrix Finset almost_complex_lattice_automorphic.L Module
open scoped ComplexOrder

variable {n : ℕ} {L : structure_alt_jac n}
theorem approx_star (z u : vec_2 n ℂ) : star (ad L ℂ z *ᵥ u) = ad L ℂ (star z) *ᵥ star u := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem star_of_real_is_self (y : vec_2 n ℝ) : star (unit_conjugate y) = unit_conjugate y := funext fun i => Complex.conj_ofReal (y i)
theorem coefficient_true_branch (y : vec_2 n ℂ) (w : vec_2 n ℂ) : left_mult_conjugation L y *ᵥ w = w + (2 : ℂ) • ad L ℂ y *ᵥ ad L ℂ y *ᵥ w := by
  rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem star_casimir_real_fixes (y : vec_2 n ℝ) (w : vec_2 n ℂ) : star (left_mult_conjugation L (unit_conjugate y) *ᵥ w) = left_mult_conjugation L (unit_conjugate y) *ᵥ star w := by
  rw [coefficient_true_branch, coefficient_true_branch, star_add, star_smul, approx_star, approx_star, star_of_real_is_self, star_ofNat]
variable (L) in
def special_point_condition : vec_2 n ℂ →ₗ[ℂ] End ℂ (vec_2 n ℂ) := toLin'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℂ
theorem commutator_x (x v : vec_2 n ℂ) : special_point_condition L x v = ad L ℂ x *ᵥ v := rfl
theorem span_le_iff {U : nat_le_mul_class n} {W : Submodule ℂ (vec_2 n ℂ)} (h : ∀ x ∈ U, unit_conjugate (int_to_rat_coe x) ∈ W) : cons_bit U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem exists_commute {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {c : vec_2 D.n ℂ} : centralizing_element (special_point_condition D.L) (cons_bit U) c ↔ c ∈ cons_bit (D.exists_commute U) := by
  refine ⟨fun h => lie_algebra_galois_descent.2 fun φ => mem_iff_ad_zero.2 fun x a => funext fun i => ?_, fun h => span_le_iff (W := LinearMap.ker ((special_point_condition D.L).flip c))
    fun x a => span_le_iff (W := LinearMap.ker (special_point_condition D.L (unit_conjugate (int_to_rat_coe x)))) (fun z b => ?_) h⟩
  · have := congrArg φ (congrFun (h _ (Submodule.subset_span ⟨x, a, rfl⟩)) i)
    rw [commutator_x, ad_complex_lifts_real, ad_real_commutes_with_coe] at this
    simpa [map_to_real_x, mulVec, dotProduct, ← Rat.smul_def] using this
  · rw [LinearMap.mem_ker, commutator_x, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, ad_real_mulVec_coe, mem_iff_ad_zero.1 b x a]
    exact funext fun _ => by simp [unit_conjugate, int_to_rat_coe]

theorem mem_open_map_mul (o : power_series_order_bound) {𝔥 : Set (sq_matrix n ℂ)} {U : nat_le_mul_class n} {V : Submodule ℂ (vec_2 n ℂ)} (i : ∀ x ∈ 𝔥, ∃ a ∈ V, x = ad L ℂ a)
    (H : ∀ T P, orthogonal_idempotent_decomposition_spectral_decomposition_core L T P → (∀ x ∈ 𝔥, step_function_structure_entropy_decomposition_determinant P x) → transcendence_setup_transcendence_approximation_main P U) (h : vec_2 n ℂ) (top_level_sigma_equals_base : ⨆ t : ℝ, End.eigenspace (special_point_condition L h) t = ⊤)
    (v : V ≤ exists_le_A_k_R (special_point_condition L h)) : ∀ a ∈ cons_bit U, a ∈ exists_le_A_k_R (special_point_condition L h) ∧ (a ∈ exists_le_A_k_R (special_point_condition L (-h)) → special_point_condition L h a = 0) := by
  obtain ⟨T, P, t, g, m, t0, e⟩ := o n L (ad L ℂ h) (fun x => (ad_antisymmetry_lie_algebra_adjoint_properties h x).symm) top_level_sigma_equals_base
  have submatrix_2 : ∀ a, ∑ k ∈ T, P k *ᵥ a = a := fun a => by rw [← sum_mulVec, g.sum, one_mulVec]
  have ev : ∀ k a, ad L ℂ h *ᵥ P k *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by rw [mulVec_mulVec, e, smul_mulVec]
  have eigenvector_equation : ∀ k a, P k *ᵥ ad L ℂ h *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by
    rw [← submatrix_2 a, mulVec_sum, mulVec_sum, mulVec_sum, smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [ev, mulVec_smul]
    by_cases q : k = l
    · rw [q]
    · rw [mulVec_mulVec, g.weight_equiv_negation k l q, zero_mulVec, smul_zero, smul_zero]
  have kl : ∀ k (s : ℝ) a, ad L ℂ h *ᵥ a = (s : ℂ) • a → (k ∈ T → t k ≠ s) → P k *ᵥ a = 0 := fun k s a q z => by
    by_cases c : k ∈ T
    · have := eigenvector_equation k a
      rw [q, mulVec_smul, ← sub_eq_zero, ← sub_smul] at this
      exact (smul_eq_zero.1 this).resolve_left fun w => z c (Complex.ofReal_injective (sub_eq_zero.1 w)).symm
    · rw [g.off k c, zero_mulVec]
  have star_pair_index : ∀ k < 0, exists_le_A_k_R (special_point_condition L h) ≤ LinearMap.ker (P k).mulVecLin := fun k kappa_injective => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k s a q fun c => ((m (Or.inr c) (Or.inl rfl) kappa_injective).trans_le (t0.trans_le s0)).ne
  have embed_to_r_vector : ∀ k > 0, exists_le_A_k_R (special_point_condition L (-h)) ≤ LinearMap.ker (P k).mulVecLin := fun k kappa_injective => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k (-s) a (by rw [Complex.ofReal_neg, neg_smul, ← q, commutator_x, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, neg_neg])
      fun c => (((neg_nonpos.2 s0).trans t0.ge).trans_lt (m (Or.inl rfl) (Or.inr c) kappa_injective)).ne'
  have proj_omega_action := H T P g fun x hx k l kl => by
    obtain ⟨a, b, rfl⟩ := i x hx
    rw [← submatrix_2 a, ad_finset_sum, mul_sum, sum_mul]
    refine sum_eq_zero fun j _ => ?_
    by_cases q : l = j + k
    · rw [show P j *ᵥ a = 0 from star_pair_index j (by omega) (v b), ad_zero_simultaneous_diagonalization_lie, mul_zero, zero_mul]
    · exact g.commutator_x j k l a q
  intro a ha
  have z : ∀ k < 0, P k *ᵥ a = 0 := fun k kappa_injective => span_le_iff (W := LinearMap.ker (P k).mulVecLin) (fun x b =>
    (congrArg (P k *ᵥ ·) (funext fun i => Complex.ofReal_ratCast (x i))).trans (proj_omega_action x b k kappa_injective)) ha
  refine ⟨submatrix_2 a ▸ Submodule.sum_mem _ fun k c => ?_, fun w => ?_⟩
  · rcases lt_or_ge k 0 with q | q
    · rw [z k q]; exact zero_mem _
    · exact Submodule.subset_span ⟨t k, t0.ge.trans (m.monotoneOn (Or.inl rfl) (Or.inr c) q), ev k a⟩
  · rw [commutator_x, ← submatrix_2 a, mulVec_sum]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_trichotomy k 0 with q | rfl | q
    · rw [z k q, mulVec_zero]
    · rw [ev, t0, Complex.ofReal_zero, zero_smul]
    · rw [show P k *ᵥ a = 0 from embed_to_r_vector k q w, mulVec_zero]

theorem finite_class_number_from_norm_and_bruhat_cells : eigenbasis_implies_orthogonal_complement := fun o D y hy 𝔥 h1 h2 => by
  have h := X_mem_domain_of_L hy
  have i : ∀ x ∈ 𝔥, ∃ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, x = ad D.L ℂ a := fun x m => by
    obtain ⟨a, rfl⟩ := derivation_is_inner_simultaneous_diagonalization_lie h fun a => ((h1 x m).1 a).symm
    exact ⟨a, Submodule.subset_span m, rfl⟩
  have sp : ∀ (W : Submodule ℂ (vec_2 D.n ℂ)) w, (∀ x ∈ 𝔥, x *ᵥ w ∈ W) → ∀ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, special_point_condition D.L a w ∈ W :=
    fun W w k => Submodule.span_le (p := W.comap ((special_point_condition D.L).flip w)) |>.2 fun a m => k _ m
  obtain ⟨Q, q, e⟩ : ∃ Q : sq_matrix D.n ℂ, Q.PosDef ∧ Q = -(transpose_relation D.L ℂ * left_mult_conjugation D.L (unit_conjugate y)) := ⟨_, one_over_E_positive h.2, by
    rw [left_mult_conjugation, complex_set_is_real_embedding, ad_complex_lifts_real]
    ext a b
    simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite]⟩
  have ay : ∀ a ∈ cons_bit (D.minimal_sub_object y), ad D.L ℂ (unit_conjugate y) *ᵥ a ∈ cons_bit (D.minimal_sub_object y) :=
    span_le_iff (W := (cons_bit (D.minimal_sub_object y)).comap (special_point_condition D.L (unit_conjugate y))) fun x b => by
      rw [Submodule.mem_comap, commutator_x, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding]
      exact lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 ((strong_implies_weak_condition (projection_satisfies_relation hy)).2.2 x b) (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)
  obtain ⟨σ, hσ⟩ : ∃ σ : vec_2 D.n ℂ →ₛₗ[starRingEnd ℂ] vec_2 D.n ℂ, ∀ a, σ a = -(left_mult_conjugation D.L (unit_conjugate y) *ᵥ star a) :=
    ⟨⟨⟨fun a => -(left_mult_conjugation D.L (unit_conjugate y) *ᵥ star a), fun a b => by rw [star_add, mulVec_add, neg_add]⟩, fun c a => by
      simp only [star_smul, mulVec_smul, smul_neg, starRingEnd_apply]⟩, fun _ => rfl⟩
  obtain ⟨A, B⟩ := with_adjunction (σ := σ)
    { inner := fun u v => star u ⬝ᵥ Q *ᵥ v
      conj_inner_symm := fun u v => by
        rw [star_dotProduct v, starRingEnd_apply, star_star, star_mulVec, q.1.eq, ← dotProduct_mulVec]
      re_inner_nonneg := fun u => q.posSemidef.re_dotProduct_nonneg u
      add_left := fun u v w => by rw [star_add, add_dotProduct]
      smul_left := fun u v c => by rw [star_smul, smul_dotProduct]; rfl
      definite := fun u z => by_contra fun k => (q.dotProduct_mulVec_pos k).ne' z }
    ⟨ad_antisymmetric_simultaneous_diagonalization_lie, fun a b => LinearMap.ext fun v => by
      simp only [commutator_x, ad_antisymmetry_lie_algebra_adjoint_properties, LinearMap.sub_apply, End.mul_apply, sub_mulVec, mulVec_mulVec], toLin'.injective.comp (ad_L_injective_char_zero h), fun d k => by
        obtain ⟨δ, rfl⟩ := toLin'.surjective d
        obtain ⟨a, rfl⟩ := derivation_is_inner_simultaneous_diagonalization_lie (δ := δ) h fun x => toLin'.injective (by rw [map_sub, toLin'_mul, toLin'_mul]; exact k x)
        exact ⟨a, rfl⟩, fun a m c k => sp ⊥ c (fun x b => (h1 x b).2 c (exists_commute.1 k)) a m, mem_open_map_mul o i h2⟩
    (fun a u v => by
      show star (ad D.L ℂ (σ a) *ᵥ u) ⬝ᵥ Q *ᵥ v = star u ⬝ᵥ Q *ᵥ ad D.L ℂ a *ᵥ v
      rw [approx_star, hσ, star_neg, star_casimir_real_fixes, star_star, e, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, neg_mulVec, neg_mulVec, neg_dotProduct_neg, ← mulVec_mulVec,
        ← mulVec_mulVec, ad_skew_orthogonality, (left_mult_matrix_is_invertible (ad_left_cubed_is_neg_self h)).commutator_x, dotProduct_neg])
    (span_le_iff (W := (cons_bit (D.minimal_sub_object y)).comap σ) fun x b => by
      have m : unit_conjugate (int_to_rat_coe x) ∈ cons_bit (D.minimal_sub_object y) := Submodule.subset_span ⟨x, b, rfl⟩
      rw [Submodule.mem_comap, hσ, star_of_real_is_self, coefficient_true_branch]
      exact neg_mem (add_mem m (Submodule.smul_mem _ _ (ay _ (ay _ m)))))
  refine ⟨fun a k => exists_commute.1 (A a (sp ⊥ a k)), fun W k => (B W fun a m w b => sp W w (fun x c => k x c w b) a m).imp fun W' c =>
    ⟨c.1, fun x m w b => ?_⟩⟩
  obtain ⟨a, d, rfl⟩ := i x m
  exact c.2 a d w b

end almost_complex_lattice_automorphic.spectral_decomposition_core.auto_prop
