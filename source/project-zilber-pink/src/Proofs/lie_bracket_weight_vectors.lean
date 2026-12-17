import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie LieAlgebra LieModule LieSubalgebra

section
variable {n : ℕ} (L : structure_alt_jac n) (R : Type) [Field R] [CharZero R]
@[reducible] def left_right_mul : LieRing (vec_2 n R) where
  toAddCommGroup := Pi.addCommGroup
  bracket x y := almost_complex_lattice_automorphic.ad L R x *ᵥ y
  add_lie x y z := (congrArg (· *ᵥ z) (ad_additive_adjoint_structure_constants x y)).trans (add_mulVec _ _ _)
  lie_add _ _ _ := mulVec_add _ _ _
  lie_self := ad_self_zero
  leibniz_lie := twisted_discriminant
@[reducible] def la : letI := left_right_mul L R; LieAlgebra R (vec_2 n R) :=
  letI := left_right_mul L R
  { toModule := Pi.Function.module (Fin n) R R
    lie_smul := fun _ _ _ => mulVec_smul _ _ _ }
theorem bracket_of_function_space_elements (x y : vec_2 n R) : letI := left_right_mul L R; letI := la L R; killingForm R (vec_2 n R) x y = x ⬝ᵥ transpose_relation L R *ᵥ y := by
  letI := left_right_mul L R; letI := la L R
  rw [killingForm_apply_apply, ad_trace_bilinear_form, ← trace_toLin'_eq, toLin'_mul]
  rfl
theorem membership_implies_lie_property {J : vec_2 n ℝ} (h : J ∈ special_mu_set L) : letI := left_right_mul L R; letI := la L R; IsKilling R (vec_2 n R) := by
  letI := left_right_mul L R; letI := la L R
  refine ⟨eq_bot_iff.2 fun x a => eq_zero_of_mulVec_eq_zero (M_nonsingular (R := R) h) (funext fun i => ?_)⟩
  have := (bracket_of_function_space_elements L R _ x).symm.trans ((LieIdeal.mem_killingCompl R _ _).1 a (Pi.single i 1) trivial)
  rwa [single_dotProduct, one_mul] at this
end

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {ι : Type} [Fintype ι]
  (b : Basis ι H)
theorem bracket_of_orthogonal_root_vectors_vanishes {i j : ι} (d : i ≠ j) (z : b.A i j = 0) : ⁅b.e j, b.e i⁆ = 0 := by
  by_contra n
  obtain ⟨k, hk⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := (b.sl2 j).symm) (μ := (-2 : ℂ)) ⟨n, by
    rw [neg_lie, leibniz_lie, (b.sl2 j).lie_h_e_nsmul, b.lie_h_e, z, zero_smul, lie_zero, add_zero, two_smul, add_lie,
      neg_smul, two_smul], by
    rw [leibniz_lie, ← lie_skew (b.f j), (b.sl2 j).lie_e_f, ← lie_skew (b.f j), b.lie_e_f_ne i j d, neg_lie, b.lie_h_e, z]
    simp⟩
  have : (-2 : ℤ) = k := by exact_mod_cast hk
  omega
theorem lie_span_closed_under_bracket {S : Set ι} (c : ∀ i ∈ S, ∀ j, b.A i j ≠ 0 → j ∈ S) (x : 𝔤) :
    ∀ y ∈ lieSpan ℂ 𝔤 (b.e '' S ∪ b.f '' S), ⁅x, y⁆ ∈ lieSpan ℂ 𝔤 (b.e '' S ∪ b.f '' S) := by
  refine (mem_normalizer_iff _ x).1 (lieSpan_le.2 (fun x a => (mem_normalizer_iff _ x).2 fun y m => ?_) (b.span_ef.ge trivial))
  by_cases q : x ∈ b.e '' S ∪ b.f '' S
  · exact lie_mem _ (subset_lieSpan q) m
  induction m using lieSpan_induction with
  | zero => rw [lie_zero]; exact zero_mem _
  | add _ _ _ _ u v => rw [lie_add]; exact add_mem u v
  | smul _ _ _ u => rw [lie_smul]; exact LieSubalgebra.smul_mem _ _ u
  | lie _ _ s t u v => rw [leibniz_lie]; exact add_mem (lie_mem _ u t) (lie_mem _ s v)
  | mem y m =>
    obtain ⟨j, n, a⟩ : ∃ j ∉ S, x = b.e j ∨ x = b.f j := by
      rcases a with ⟨j, rfl⟩ | ⟨j, rfl⟩
      exacts [⟨j, fun k => q (.inl ⟨j, k, rfl⟩), .inl rfl⟩, ⟨j, fun k => q (.inr ⟨j, k, rfl⟩), .inr rfl⟩]
    refine Set.mem_of_eq_of_mem ?_ (zero_mem _)
    rcases m with ⟨i, m, rfl⟩ | ⟨i, m, rfl⟩ <;> have d : i ≠ j := fun e => n (e ▸ m) <;> rcases a with rfl | rfl
    exacts [bracket_of_orthogonal_root_vectors_vanishes b d (by_contra fun z => n (c i m j z)), b.symm.lie_e_f_ne j i d.symm, b.lie_e_f_ne j i d.symm,
      bracket_of_orthogonal_root_vectors_vanishes b.symm d (by_contra fun z => n (c i m j z))]
variable [IsKilling ℂ 𝔤]
theorem weight_vector_is_scalar_multiple_of_root_vector {i : ι} {y : 𝔤} (h : ∀ x : H, ⁅x.1, y⁆ = b.baseSupp i x • y) : ∃ c : ℂ, c • b.e i = y := by
  let := b.isCartanSubalgebra
  have k : ∀ y, (∀ x : H, ⁅x.1, y⁆ = b.baseSupp i x • y) → y ∈ rootSpace H (b.baseSupp i) := fun y h =>
    (mem_genWeightSpace _ _ _).2 fun x => ⟨1, by simpa [sub_eq_zero] using h x⟩
  exact Submodule.mem_span_singleton.1 ((IsKilling.toSubmodule_rootSpace_eq_span (b.baseSupp' i).1 (H.isNonZero_coe_root _) _
    (b.sl2 i).e_ne_zero (k _ fun x => (b.baseSupp_apply_smul_e i x).symm)).le (k y h))
theorem existence_of_weight_vector_from_null_vector {κ : Type} [Fintype κ] [DecidableEq κ] (g : κ → ι) {v : κ → ℤ} (h : local_solution_data_group_action_analytic_solution (b.A.submatrix g g) v) :
    ∃ y : 𝔤, y ≠ 0 ∧ ∀ x : H, ⁅x.1, y⁆ = (∑ k, v k * b.baseSupp (g k) x) • y := by
  let := b.isCartanSubalgebra
  obtain ⟨i, m, o, rfl⟩ := h
  suffices ∃ β : Weight ℂ H 𝔤, ∀ x, β x = ∑ k, (Pi.single i 1 - m : κ → ℤ) k * b.baseSupp (g k) x by
    obtain ⟨β, e⟩ := this
    obtain ⟨y, a, n⟩ := β.exists_ne_zero
    exact ⟨y, n, fun x => e x ▸ IsKilling.lie_eq_smul_of_mem_rootSpace a x⟩
  induction o with
  | z => exact ⟨(b.baseSupp' (g i)).1, fun x => by simp [Pi.single_apply]; rfl⟩
  | s m j _ ih =>
    obtain ⟨β, e⟩ := ih
    refine ⟨IsKilling.reflectRoot (b.baseSupportEquiv (g j)) β, fun x => ?_⟩
    change β x - β (IsKilling.coroot _) * b.baseSupp (g j) x = _
    rw [b.coroot_eq_h', e, e]
    simp [Pi.single_apply, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, vecMul, dotProduct]
    ring
theorem cartan_matrix_negative_offdiag_and_positive_definite [DecidableEq ι] : (∀ i j, i ≠ j → b.A i j ≤ 0) ∧ ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (b.A * diagonal d).PosDef := by
  classical
  let := b.isCartanSubalgebra
  have e : ∀ i j, b.A i j = b.base.cartanMatrix (b.baseSupportEquiv i) (b.baseSupportEquiv j) := fun i j => by
    rw [b.cartanMatrix_base_eq, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨d, d1, d2⟩ := b.base.exists_cartanMatrix_mul_diagaonal_posDef
  refine ⟨fun i j n => e i j ▸ b.base.cartanMatrix_le_zero_of_ne _ _ (b.baseSupportEquiv.injective.ne n), _,
    fun i => d1 (b.baseSupportEquiv i), ?_⟩
  convert d2.submatrix b.baseSupportEquiv.injective using 1
  ext i j
  rw [submatrix_apply, mul_diagonal, mul_diagonal, e]
theorem semisimple_lie_algebra_classification [Nontrivial 𝔤] (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → 𝔤) (α : Fin r → 𝔤 →ₗ[ℂ] ℂ) (s : Set 𝔤), (finite_type_cartan_matrix A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ⁅e i, f i⁆ ∈ H ∧ (∀ x ∈ H, ⁅x, e i⁆ = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ⁅x, y⁆ = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ⁅x, y⁆ = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ⁅⁅e j, f j⁆, e i⁆ = A i j • e i ∧ (i ≠ j → ⁅e i, f j⁆ = 0)) ∧ (∀ x : 𝔤, ∀ y ∈ s, ⁅x, y⁆ ∈ s) ∧
      (∀ W : Submodule ℂ 𝔤, (∀ x ∈ W, ∀ y ∈ W, ⁅x, y⁆ ∈ W) → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, local_solution_data_group_action_analytic_solution A v → ∃ y : 𝔤, y ≠ 0 ∧ ∀ x ∈ H, ⁅x, y⁆ = (∑ k, v k * α k x) • y := by
  classical
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => a' y fun x k =>
    a x k _ ((mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι H) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨S, ⟨s1, s2⟩, cancellation_mod_three⟩ := (wellFounded_lt (α := Set ι)).has_min {S | S.Nonempty ∧ ∀ i ∈ S, ∀ j, b.A i j ≠ 0 → j ∈ S}
    ⟨Set.univ, Set.nonempty_iff_univ_nonempty.1 (not_isEmpty_iff.1 fun _ => by
      obtain ⟨x, n⟩ := exists_ne (0 : 𝔤)
      exact n (by simpa [Set.range_eq_empty] using b.span_ef.ge (mem_top x))), fun _ _ _ _ => trivial⟩
  obtain ⟨r, g, g1, rfl⟩ := S.toFinite.fin_param
  choose α e using fun i => LinearMap.exists_extend (p := H.toSubmodule) (b.baseSupp i)
  replace e : ∀ i (x : H), b.baseSupp i x = α i x := fun i x => (LinearMap.congr_fun (e i) x).symm
  obtain ⟨p1, d, p2, two_pow_le_ack_three⟩ := cartan_matrix_negative_offdiag_and_positive_definite b
  refine ⟨r, b.A.submatrix g g, b.e ∘ g, b.f ∘ g, α ∘ g, lieSpan ℂ 𝔤 (b.e '' Set.range g ∪ b.f '' Set.range g),
    ⟨⟨fun i => b.A_diag_eq_two _, fun i j n => p1 _ _ (g1.ne n), ⟨d ∘ g, fun i => p2 _, ?_⟩, fun T t1 t2 =>
      g1.image_injective (((Set.image_subset_range g T).eq_of_not_ssubset (cancellation_mod_three _ ⟨t1.image g, ?_⟩)).trans Set.image_univ.symm)⟩,
      Fin.pos_iff_nonempty.2 (Set.range_nonempty_iff_nonempty.1 s1)⟩, fun i => ⟨(b.sl2 _).e_ne_zero,
      subset_lieSpan (.inl ⟨_, ⟨i, rfl⟩, rfl⟩), (b.sl2 (g i)).lie_e_f.symm ▸ (b.h' _).2, fun x m =>
      (b.baseSupp_apply_smul_e _ ⟨x, m⟩).symm.trans (congrArg (· • _) (e _ _)), fun y k => weight_vector_is_scalar_multiple_of_root_vector b fun x => e _ x ▸ k x x.2,
      fun y k => weight_vector_is_scalar_multiple_of_root_vector b.symm fun x => by simpa [e] using k x x.2⟩, fun i j => ⟨(congrArg (⁅·, _⁆)
      (b.sl2 (g j)).lie_e_f).trans (b.lie_h_e _ _), fun n => b.lie_e_f_ne _ _ (g1.ne n)⟩, lie_span_closed_under_bracket b s2, fun W w_of_EE_identity w_of_WEx_identity =>
      (lieSpan_le (K := ⟨W, fun u v => w_of_EE_identity _ u _ v⟩)).2 ?_, fun v k => (existence_of_weight_vector_from_null_vector b g k).imp fun y u =>
      ⟨u.1, fun x m => by simpa only [e, Function.comp_apply] using u.2 ⟨x, m⟩⟩⟩
  · convert two_pow_le_ack_three.submatrix g1 using 1
    ext i j
    rw [submatrix_apply, mul_diagonal, mul_diagonal]; rfl
  · rintro _ ⟨i, m, rfl⟩ j z
    obtain ⟨j, rfl⟩ := s2 _ ⟨i, rfl⟩ j z
    exact ⟨j, t2 i m j z, rfl⟩
  · rintro _ (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    exacts [(w_of_WEx_identity i).1, (w_of_WEx_identity i).2]

end almost_complex_lattice_automorphic.LT
