import Proofs.nilpotency_trace_criterion

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Module
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {N V Q : Submodule K (vec_2 n K)} {z : vec_2 n K}

theorem ad_mul_vec_mem_iff : ad_action_span L N V ≤ Q ↔ ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ Q :=
  Submodule.span_le.trans ⟨fun h x a v b => h ⟨x, a, v, b, rfl⟩, fun h _ ⟨x, a, v, b, e⟩ => e ▸ h x a v b⟩
theorem ad_iterate_step_membership (k : ℕ) : ∀ x ∈ N, ∀ v ∈ (ad_action_span L N)^[k] V, ad L K x *ᵥ v ∈ (ad_action_span L N)^[k + 1] V :=
  ad_mul_vec_mem_iff.1 (Function.iterate_succ_apply' _ k V).ge
theorem ad_preserves_iterate (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ v ∈ V, ad L K z *ᵥ v ∈ V) (k : ℕ) :
    ∀ v ∈ (ad_action_span L N)^[k] V, ad L K z *ᵥ v ∈ (ad_action_span L N)^[k] V := by
  induction k with
  | zero => exact h'
  | succ k ih =>
    exact fun v c => (ad_mul_vec_mem_iff (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a w b => (congrArg (· ∈ _)
      (twisted_discriminant z x w)).mpr (add_mem (ad_iterate_step_membership k _ (h x a) w b) (ad_iterate_step_membership k x a _ (ih w b))))
      ((Function.iterate_succ_apply' _ k V).le c)
theorem ad_iterate_antitone (h : ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ V) : Antitone fun k => (ad_action_span L N)^[k] V :=
  Monotone.antitone_iterate_of_map_le (fun _ _ l => ad_mul_vec_mem_iff.2 fun x a v b => ad_mul_vec_mem_iff.1 le_rfl x a v (l b)) (ad_mul_vec_mem_iff.2 h)

section
variable {R : Type} [Field R] [Algebra K R]
theorem linear_map_commutes_matrix_vec (φ : R →ₗ[K] K) (A : sq_matrix n K) (w : vec_2 n R) : φ ∘ (A.map (algebraMap K R) *ᵥ w) = A *ᵥ (φ ∘ w) :=
  funext fun i => by simp [mulVec, dotProduct, ← Algebra.smul_def]
theorem ad_commutes_algebra_map (x : vec_2 n K) : ad L R (algebraMap K R ∘ x) = (ad L K x).map (algebraMap K R) :=
  Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
theorem F_equivalence_transfer {y : vec_2 n R} (h : y ∈ Submodule.span R ((algebraMap K R ∘ ·) '' (N : Set (vec_2 n K)))) :
    ∀ φ : R →ₗ[K] K, φ ∘ y ∈ N := by
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨x, h, rfl⟩ := h
    exact fun φ => (congrArg (· ∈ N) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
      (congrArg φ (Algebra.algebraMap_eq_smul_one _).symm))).mp (N.smul_mem (φ 1) h)
  | zero => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_zero)).mpr N.zero_mem
  | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_add _ _)).mpr (N.add_mem (hy φ) (hz φ))
  | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft K c)
end

variable [CharZero K] {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
include left_kernel_of_one_minus_eps
theorem ad_nilpotent_from_orthogonality (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ w, (∀ x ∈ N, ad L K w *ᵥ x ∈ N) → w ⬝ᵥ transpose_relation L K *ᵥ z = 0) :
    IsNilpotent (ad L K z) := by
  obtain ⟨R, _, _, _, _⟩ : ∃ (R : Type) (_ : Field R) (_ : Algebra K R), IsAlgClosed R ∧ CharZero R :=
    ⟨AlgebraicClosure K, _, inferInstance, inferInstance, inferInstance⟩
  refine (IsNilpotent.map_iff (f := (algebraMap K R).mapMatrix) (map_injective (algebraMap K R).injective)).1
    ((congrArg IsNilpotent (ad_commutes_algebra_map z)).mp (nilpotent_via_trace_criterion _ ((Submodule.span R ((algebraMap K R ∘ ·) ''
      (N : Set (vec_2 n K)))).map (ad_linear_map_simultaneous_diagonalization_lie L R)) ?_ fun y k => ?_))
  · rintro _ ⟨x, a, rfl⟩
    refine ⟨_, ?_, ad_antisymmetry_lie_algebra_adjoint_properties _ x⟩
    rw [SetLike.mem_coe, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ a
    rintro _ ⟨x', a', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, ad_commutes_algebra_map]
    exact Submodule.subset_span ⟨_, h x' a', funext fun i => (algebraMap K R).map_mulVec _ x' i⟩
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := exists_trace_pairing_element left_kernel_of_one_minus_eps y
  rw [← w_of_EE_identity]
  refine (forall_dual_apply_eq_zero_iff K _).1 fun φ => Eq.trans ?_ ((dot_product_symmetry _ _).trans (h' (φ ∘ w) fun x a => ?_))
  · rw [← linear_map_commutes_matrix_vec, show transpose_relation L R = (transpose_relation L K).map (algebraMap K R) from Matrix.ext fun i j => by simp [transpose_relation]]
    simp [dotProduct, ← Algebra.smul_def]
  · obtain ⟨v, v1, v2⟩ := k _ ⟨_, Submodule.subset_span ⟨x, a, rfl⟩, rfl⟩
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff, ← linear_map_commutes_matrix_vec, ← ad_commutes_algebra_map, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (M_nonsingular (R := R) left_kernel_of_one_minus_eps).isUnit) (dotProduct_eq _ _ fun u => (dotProduct_comm _ _).trans ((w_of_WEx_identity _ u).trans
        ((congrArg (fun A => (A * ad L R u).trace) v2.symm).trans (((dot_product_symmetry u v).trans (ad_trace_bilinear_form v u)).symm.trans
          (dotProduct_comm _ _)))))]
    exact F_equivalence_transfer (neg_mem v1) φ

theorem nilpotent_eigenspace_decomposition_simultaneous_diagonalization_lie {m : ℕ} (e : (ad_action_span L N)^[m] N = ⊥) (h : ∀ x ∈ N, ∀ z ∈ N, x ⬝ᵥ transpose_relation L K *ᵥ z = 0)
    (h' : ∀ z, (∀ x ∈ N, x ⬝ᵥ transpose_relation L K *ᵥ z = 0) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N) : ∃ h : vec_2 n K,
    ⨆ k : ℤ, End.eigenspace (ad L K h).mulVecLin k = ⊤ ∧ N = ⨆ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k := by
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := exists_orthogonal_complement_involution (K := K) left_kernel_of_one_minus_eps
  obtain ⟨G, g1, g2⟩ : ∃ G : ℤ → Submodule K (vec_2 n K), (∀ k : ℕ, G (k + 1) = (ad_action_span L N)^[k] N) ∧
      ∀ k : ℕ, G (-k) = o ((ad_action_span L N)^[k] N) :=
    ⟨fun j => if 0 < j then (ad_action_span L N)^[(j - 1).toNat] N else o ((ad_action_span L N)^[(-j).toNat] N), fun k => by
      simp [show (0 : ℤ) < k + 1 by omega], fun k => by simp⟩
  have cs : ∀ j : ℤ, (∃ k : ℕ, j = k + 1) ∨ j = -(0 : ℕ) ∨ ∃ k : ℕ, j = -(k + 1 : ℕ) := fun j => by
    rcases lt_trichotomy j 0 with c | c | c
    exacts [.inr (.inr ⟨(-j - 1).toNat, by omega⟩), .inr (.inl c), .inl ⟨(j - 1).toNat, by omega⟩]
  have eta2_over_eta3_cubed : ∀ k : ℕ, G (-(k + 1 : ℕ) + 1) = o ((ad_action_span L N)^[k] N) := fun k => (congrArg G (by omega)).trans (g2 k)
  have analytic_zeta_polynomial_dependence_result : ∀ k : ℕ, G (k + 1 + 1) = (ad_action_span L N)^[k + 1] N := fun k => g1 (k + 1)
  have integer_null_vector_existence_result : G (-(0 : ℕ) + 1) = N := g1 0
  have d : ∀ i, G (i + 1) = o (G (-i)) := fun i => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [(analytic_zeta_polynomial_dependence_result k).trans ((congrArg o (g2 (k + 1))).trans (one_le_two_pow_nat _)).symm, integer_null_vector_existence_result.trans ((congrArg o (g2 0)).trans (one_le_two_pow_nat _)).symm,
      (eta2_over_eta3_cubed k).trans (congrArg o ((congrArg G (by omega)).trans (g1 k)).symm)]
  have analytic := ad_iterate_antitone fun z a => h' z fun x b => h x b z a
  have a : Antitone G := antitone_int_of_succ_le fun j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [analytic_zeta_polynomial_dependence_result, g1]
      exact analytic k.le_succ
    · rw [integer_null_vector_existence_result, g2]
      exact fun z a => (one_le_I_one _ z).2 fun x b => h x b z a
    · rw [eta2_over_eta3_cubed, g2]
      exact fun z a => (one_le_I_one _ z).2 fun x b => (one_le_I_one _ z).1 a x (analytic k.le_succ b)
  have s : ∀ x ∈ N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + 1) := fun x a j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [analytic_zeta_polynomial_dependence_result, g1]
      exact ad_iterate_step_membership k x a
    · rw [integer_null_vector_existence_result, g2]
      exact fun z b => ad_antisymmetric_simultaneous_diagonalization_lie x z ▸ neg_mem (h' z ((one_le_I_one _ z).1 b) x a)
    · rw [eta2_over_eta3_cubed, g2]
      exact fun z b => (one_le_I_one _ _).2 fun v c => neg_eq_zero.1 ((ad_skew_orthogonality x v z).symm.trans ((one_le_I_one _ z).1 b _ (ad_iterate_step_membership k x a v c)))
  have p : ∀ k : ℕ, ∀ x ∈ (ad_action_span L N)^[k] N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + (k + 1)) := fun k => by
    induction k with
    | zero => exact s
    | succ k ih =>
      intro x c j z t
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff]
      refine (ad_mul_vec_mem_iff (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a v b => ?_)
        ((Function.iterate_succ_apply' _ k N).le c)
      rw [Submodule.mem_comap, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff, eq_sub_of_add_eq (twisted_discriminant x v z).symm]
      exact sub_mem ((congrArg G (by omega)).le (s x a _ _ (ih v b j z t)))
        ((congrArg G (by omega)).le (ih v b _ _ (s x a j z t)))
  replace p : ∀ i, 0 < i → ∀ x ∈ G i, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + i) := fun i c => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [g1 k ▸ p k, by omega, by omega]
  have t : G (-m) = ⊤ := (g2 m).trans (eq_top_iff.2 fun z _ => (one_le_I_one _ z).2 fun x a =>
    (congrArg (· ⬝ᵥ _) (e.le a)).trans (zero_dotProduct _))
  obtain ⟨y, hy⟩ := graded_decomposition_eigenspaces left_kernel_of_one_minus_eps G m a t ((g1 m).trans e) (fun i j x b z c => by
    rcases lt_or_ge 0 i with k | k
    · exact add_comm j i ▸ p i k x b j z c
    rcases lt_or_ge 0 j with k' | k'
    · exact ad_antisymmetric_simultaneous_diagonalization_lie x z ▸ neg_mem (p j k' z c i x b)
    rw [← sub_add_cancel (i + j) 1, d, one_le_I_one]
    intro u v
    rw [← neg_eq_zero, ← ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, neg_eq_zero]
    exact (one_le_I_one _ z).1 ((d (j - 1)).le ((congrArg G (by omega)).le c)) _ ((congrArg G (by omega)).le
      (p _ (by omega) u v i x b))) fun i z c => (d i).ge ((one_le_I_one _ z).2 c)
  exact ⟨y, eq_top_iff.2 (((t.symm.trans (congrArg G (by omega))).trans (hy (-m - 1))).trans_le
    (iSup₂_le_iSup _ _)), (g1 0).symm.trans (hy 0)⟩

omit left_kernel_of_one_minus_eps
theorem lie_structure_instance : Lie.auxiliary_system_transfer := by
  rintro n L K _ _ ⟨J, left_kernel_of_one_minus_eps⟩ U s - u
  obtain ⟨N, ⟨n1, shift_two, degree_triple, square_cubic_bound⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := (wellFounded_gt (α := Submodule K (vec_2 n K))).has_min {N | U ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ g, Lie.is_good_transform L g → U.map (mulVecLin g) = U → N.map (mulVecLin g) = N}
    ⟨U, le_rfl, s, u, fun _ _ => id⟩
  obtain ⟨m, e⟩ := nilpotent_ad_implies_engel_range shift_two degree_triple
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := exists_orthogonal_complement_involution (K := K) left_kernel_of_one_minus_eps
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := exists_normalizer_submodule L N
  have l1 : N ≤ Q := fun x a => (pm_identity x).2 (shift_two x a)
  have choice_q_H_pi_bound : N ≤ o Q := fun x a => (one_le_I_one _ x).2 fun z b => (ad_trace_bilinear_form _ _).trans (trace_zero_from_flag (fun k => (ad_action_span L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact ad_preserves_iterate ((pm_identity z).1 b) (fun _ _ => Submodule.mem_top) _ _ (ad_iterate_step_membership k x a v c))
  have m_divisible_by_three : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (one_le_I_one _ _).2 fun w c =>
    neg_eq_zero.1 ((ad_skew_orthogonality z w x).symm.trans ((one_le_I_one _ x).1 b _ (q_bracket_bound z a w c)))
  have choice_cp_log_q_bound : Q ⊓ o Q = N := ((le_inf l1 choice_q_H_pi_bound).eq_of_not_lt (max_bound_bounded_arithmetic_instances_3_2 _ ⟨n1.trans (le_inf l1 choice_q_H_pi_bound), fun x a z b =>
    ⟨q_bracket_bound x a.1 z b.1, m_divisible_by_three x a.1 z b.2⟩, fun x a => ad_nilpotent_from_orthogonality left_kernel_of_one_minus_eps ((pm_identity x).1 a.1) fun w c => (one_le_I_one _ x).1 a.2 w ((pm_identity w).2 c),
    fun g a b => by
      obtain ⟨g', e'⟩ := a.1.exists_right_inv
      have i : Function.Injective (mulVecLin g) := mulVec_injective_iff_isUnit.2 a.1
      have k : ∀ V : Submodule K (vec_2 n K), (∀ x ∈ V, g *ᵥ x ∈ V) → V.map (mulVecLin g) = V := fun V c =>
        Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 c)
          (Submodule.equivMapOfInjective _ i V).finrank_eq.symm
      have matrix_right_inverse := k Q fun z c => (pm_identity _).2 fun x t => by
        obtain ⟨x', t', rfl⟩ := (square_cubic_bound g a b).ge t
        exact (square_cubic_bound g a b).le ⟨_, (pm_identity z).1 c x' t', parabolic_automorphism_structure.commutator_x a.2 z x'⟩
      rw [Submodule.map_inf _ i, matrix_right_inverse, k _ fun x c => (one_le_I_one _ _).2 fun z t => ?_]
      obtain ⟨z', t', rfl⟩ := matrix_right_inverse.ge t
      rw [mulVecLin_apply, ← vecMul_transpose g z', ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, parabolic_automorphism_structure.transpose_relation a.2 e']
      exact (one_le_I_one _ x).1 c z' t'⟩)).symm
  have le_H_plus_one_times_pi : ∀ k, (ad_action_span L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => choice_cp_log_q_bound.le ⟨(pm_identity v).2 fun x b => ad_antisymmetric_simultaneous_diagonalization_lie v x ▸ neg_mem (c (ad_iterate_step_membership k x b v a)),
        ad_iterate_antitone (fun x b => m_divisible_by_three x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := nilpotent_eigenspace_decomposition_simultaneous_diagonalization_lie left_kernel_of_one_minus_eps (e N) (fun x a z b => (one_le_I_one _ z).1 (choice_q_H_pi_bound b) x (l1 a)) fun z c =>
    (pm_identity z).1 ((one_le_two_pow_nat Q).le ((one_le_I_one _ z).2 fun x a => c x (le_H_plus_one_times_pi m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun g a b => h2 ▸ square_cubic_bound g a b⟩

end almost_complex_lattice_automorphic.L
