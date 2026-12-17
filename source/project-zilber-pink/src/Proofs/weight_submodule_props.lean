import Proofs.unipotent_weight_pairing
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
variable {K : Type} [Field K] {S S' S'' : Set ℤ} {h y v : vec_2 n K}

variable (H h) in
def set_indicator_representation (S : Set ℤ) : Submodule K (vec_2 n K) := .span K {v | ∃ j ∈ S, ad H.L K h *ᵥ v = (j : K) • v}
theorem rel_exists_ev {j} (a : j ∈ S) (b : ad H.L K h *ᵥ v = (j : K) • v) : v ∈ set_indicator_representation H h S := Submodule.subset_span ⟨j, a, b⟩
theorem eigenvalue_bound_integer_matrix {W : Submodule K (vec_2 n K)} (e : ∀ j ∈ S, ∀ v, ad H.L K h *ᵥ v = (j : K) • v → v ∈ W) : set_indicator_representation H h S ≤ W :=
  Submodule.span_le.2 fun v ⟨j, a, b⟩ => e j a v b
theorem evaluation_mono (e : S ⊆ S') : set_indicator_representation H h S ≤ set_indicator_representation H h S' := Submodule.span_mono fun _ ⟨j, a, b⟩ => ⟨j, e a, b⟩
theorem eval_bind1_rename_product {M : Type} [AddCommGroup M] [Module K M] (f : vec_2 n K →ₗ[K] vec_2 n K →ₗ[K] M) {W : Submodule K M}
    (e : ∀ i ∈ S, ∀ j ∈ S', ∀ y v, ad H.L K h *ᵥ y = (i : K) • y → ad H.L K h *ᵥ v = (j : K) • v → f y v ∈ W)
    (hy : y ∈ set_indicator_representation H h S) (boolean_component_weight : v ∈ set_indicator_representation H h S') : f y v ∈ W :=
  eigenvalue_bound_integer_matrix (W := W.comap (f.flip v)) (fun i a y b => eigenvalue_bound_integer_matrix (W := W.comap (f y)) (fun j c v d => e i a j c y v b d) boolean_component_weight) hy
theorem ev_teichmuller_is_identity (e : ∀ i ∈ S, ∀ j ∈ S', i + j ∈ S'') (hy : y ∈ set_indicator_representation H h S) (boolean_component_weight : v ∈ set_indicator_representation H h S') : ad H.L K y *ᵥ v ∈ set_indicator_representation H h S'' :=
  eval_bind1_rename_product (mulVecBilin K K ∘ₗ ad_linear_map_simultaneous_diagonalization_lie H.L K) (fun i a j b y v c d => rel_exists_ev (e i a j b) (by
    have := congrArg (· *ᵥ v) (ad_antisymmetry_lie_algebra_adjoint_properties (L := H.L) h y)
    simp only [c, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, sub_mulVec, ← mulVec_mulVec, d, mulVec_smul] at this
    show ad H.L K h *ᵥ ad H.L K y *ᵥ v = _ • ad H.L K y *ᵥ v
    rw [Int.cast_add, add_smul, this, sub_add_cancel])) hy boolean_component_weight
variable [CharZero K]
theorem weight_submodule_orthogonality (e : ∀ i ∈ S, ∀ j ∈ S', i + j ≠ 0) (hy : y ∈ set_indicator_representation H h S) (boolean_component_weight : v ∈ set_indicator_representation H h S') : y ⬝ᵥ transpose_relation H.L K *ᵥ v = 0 :=
  (toLinearMap₂'_apply' _ y v).symm.trans (eval_bind1_rename_product (toLinearMap₂' K (transpose_relation H.L K)) (W := ⊥) (fun i a j b y v c d => by
    have := ad_skew_orthogonality (L := H.L) h y v
    rw [c, d, mulVec_smul, smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, ← Int.cast_add] at this
    exact (toLinearMap₂'_apply' _ y v).trans ((smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (e i a j b)))) hy boolean_component_weight)
theorem weight_submodule_bounded_support : ∃ N : ℕ, ∀ S, set_indicator_representation H h S ≤ set_indicator_representation H h (S ∩ Set.Ioo (-N) N) := by
  obtain ⟨N, hN⟩ := (((Module.End.finite_hasEigenvalue (toLin' (ad H.L K h))).preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  refine ⟨N + 1, fun S => eigenvalue_bound_integer_matrix fun j a v b => (em (v = 0)).elim (fun e => e ▸ zero_mem _) fun e => ?_⟩
  have := hN ⟨j, Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 b, e⟩, rfl⟩
  exact rel_exists_ev ⟨a, by push_cast; omega, by push_cast; omega⟩ b
theorem unit_separated_ring.multiplicative_map_preserves_nilpotent (γ : unit_separated_ring H K) (t : ∀ v, v ∈ set_indicator_representation H h Set.univ) :
    ∃ k ∈ G H ⊤ (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K) := by
  obtain ⟨N, hN⟩ := weight_submodule_bounded_support (H := H) (h := h)
  have lo : ∀ v, v ∈ set_indicator_representation H h (Set.Ici (-N)) := fun v => evaluation_mono (fun _ a => a.2.1.le) (hN _ (t v))
  have hi : ∀ j : ℤ, N ≤ j → ∀ v ∈ set_indicator_representation H h (Set.Ici j), v = 0 := fun j a v b =>
    eigenvalue_bound_integer_matrix (W := ⊥) (fun _ c _ _ => (c.2.2.not_ge (a.trans c.1)).elim) (hN _ b)
  have up : ∀ {z j v}, z ∈ set_indicator_representation H h (Set.Ici 1) → v ∈ set_indicator_representation H h (Set.Ici j) → ad H.L K z *ᵥ v ∈ set_indicator_representation H h (Set.Ici (j + 1)) :=
    ev_teichmuller_is_identity fun i a e b => by rw [Set.mem_Ici] at *; omega
  have coordinate_cell : ∀ z ∈ set_indicator_representation H h (Set.Ici 1), IsNilpotent (ad H.L K z) := fun z a => ⟨N + N, Matrix.ext_of_mulVec_single fun b => by
    have : ∀ m : ℕ, ad H.L K z ^ m *ᵥ Pi.single b 1 ∈ set_indicator_representation H h (Set.Ici (-N + m)) := fun m => by
      induction m with
      | zero => simpa using lo _
      | succ m ih => rw [pow_succ', ← mulVec_mulVec, Nat.cast_succ, ← add_assoc]; exact up a ih
    rw [zero_mulVec]; exact hi _ (by push_cast; omega) _ (this _)⟩
  have sp : ∀ (j : ℤ) v, ∃ p ∈ set_indicator_representation H h (Set.Ici j), ∃ q ∈ set_indicator_representation H h (Set.Iio j), p + q = v := fun j v => Submodule.mem_sup.1
    (eigenvalue_bound_integer_matrix (fun i _ v b => (le_or_gt j i).elim (fun c => Submodule.mem_sup_left (rel_exists_ev (S := Set.Ici j) c b))
      fun c => Submodule.mem_sup_right (rel_exists_ev (S := Set.Iio j) c b)) (t v))
  have st : ∀ (j : ℤ), ∀ v ∈ set_indicator_representation H h (Set.Ici j), ad H.L K h *ᵥ v - (j : K) • v ∈ set_indicator_representation H h (Set.Ici (j + 1)) := fun j v a => by
    have := eigenvalue_bound_integer_matrix (W := (set_indicator_representation H h (Set.Ici (j + 1))).comap (ad H.L K h - (j : K) • 1).mulVecLin) (fun i b v c => by
      rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, c, ← sub_smul]
      exact (eq_or_lt_of_le (Set.mem_Ici.1 b)).elim (fun e => by simp [e]) fun e =>
        Submodule.smul_mem _ _ (rel_exists_ev (Set.mem_Ici.2 (Int.add_one_le_of_lt e)) c)) a
    rwa [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec] at this
  obtain ⟨h0, d, hd, c0, d1, -⟩ := γ.at_4
  have r := differential_order.all_ones_satisfies_weight_condition (Λ := ⊤) γ.constant_direction_field
  obtain ⟨y, one_le_y_x, y2⟩ := γ.decompose_into_nilpotent_orthogonal r coordinate_cell (P := set_indicator_representation H h (Set.Ici 0)) (fun v a => by
    obtain ⟨p, p1, q, q_bracket_bound, rfl⟩ := sp 0 v
    rwa [mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.transpose_relation) (a₁ := q) (a₂ := 0) (funext fun b => by
      obtain ⟨s, s1, z, integer_matrix_one, e⟩ := sp 1 (Pi.single b 1)
      have := a s s1
      rw [mulVec_add, dotProduct_add, weight_submodule_orthogonality (fun i c j f => by have : 1 ≤ i := c; have : 0 ≤ j := f; omega) s1 p1, zero_add] at this
      rw [mulVec_zero, ← single_one_dotProduct b (_ *ᵥ _), ← e, add_dotProduct, this,
        weight_submodule_orthogonality (fun i c j f => by have : i < 1 := c; have : j < 0 := f; omega) integer_matrix_one q_bracket_bound, zero_add, Pi.zero_apply]), add_zero]) c0
  obtain ⟨u, u1, double_submodule_via_product⟩ := γ.galois_image_membership (Λ := ⊤) (ν := 1) hd c0 (fun a f => d1 a (filtration_element_nonzero_algebraic_group_decomposition f)) fun a f => one_le_y_x a fun b => f ⟨trivial, b⟩
  obtain ⟨u', -, triple_product_of_t_minus_one_is_zero, u4⟩ := γ.U_has_inverses u1
  have m := (γ.up_positive_definite_criterion.1 u1).1
  have proj_second_component : ∀ v, ad H.L K y *ᵥ v = 0 → u *ᵥ v ∈ vanishing_submodule_algebraic_group_decomposition H K {0} := fun v a b c => (d1 b c).mul_right_eq_zero.1 (by
    rw [← mulVec_diagonal, ← hd, ← double_submodule_via_product, ← m.commutator_x, a, mulVec_zero, Pi.zero_apply])
  have s1 : ∀ v ∈ set_indicator_representation H h (Set.Ici 1), (ad H.L K y).mulVecLin v ∈ set_indicator_representation H h (Set.Ici 1) := fun v =>
    ev_teichmuller_is_identity (fun i a e b => by rw [Set.mem_Ici] at *; omega) y2
  obtain ⟨⟨z, integer_matrix_one⟩, total_scale⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L K y).mulVecLin.restrict s1)).2
    fun v a => Subtype.ext (by
      rw [← one_mulVec v.1, ← u4, ← mulVec_mulVec, γ.nilpotent_ad_zero_weight_implies_zero (proj_second_component v.1 (congrArg Subtype.val a)) (group_action_preserves_nilpotent_ad m triple_product_of_t_minus_one_is_zero (coordinate_cell _ v.2)), mulVec_zero]; rfl))
    ⟨ad H.L K y *ᵥ h, by rw [ad_antisymmetric_simultaneous_diagonalization_lie]; simpa using st 0 y y2⟩
  have c1 := proj_second_component (h - z) (by rw [mulVec_sub, sub_eq_zero]; exact (congrArg Subtype.val total_scale).symm)
  obtain ⟨s, hs⟩ := γ.constant_direction_field.admissible_decomposition c1
  have q : ∀ (i : ℕ) (j : ℤ), N ≤ j + i → ∀ v ∈ set_indicator_representation H h (Set.Ici j), ∀ a, (u *ᵥ v) a ≠ 0 → ∃ e : ℤ, j ≤ e ∧ (fun k => (H.wt a k : K)) ⬝ᵥ s = e := fun i => by
    induction i with
    | zero => exact fun j a v b c e => (e (by simp [hi j (by simpa using a) v b])).elim
    | succ i ih =>
      refine fun j a v b c e => (em _).elim (fun f => ⟨j, le_rfl, f⟩) fun f =>
        (ih (j + 1) (by push_cast at a; omega) _ (sub_mem (st j v b) (up integer_matrix_one b)) c ?_).imp fun _ p => ⟨by omega, p.2⟩
      rw [sub_right_comm, ← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, mulVec_sub, m.commutator_x, hs, digit_weighted_with_piecewise_gamma, mulVec_smul, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.2 f) e
  choose b hb using γ.constant_direction_field.base.1
  choose ν _ hν using fun k => q (N + N) (-N) (by push_cast; omega) _ (lo (u' *ᵥ Pi.single (b k) 1)) (b k) (by simp [mulVec_mulVec, triple_product_of_t_minus_one_is_zero, -mulVec_single])
  have e : ∀ a, (fun k => (H.wt a k : K)) ⬝ᵥ s = (H.wt a ⬝ᵥ ν : ℤ) := fun a => by simp [dotProduct, ← hν, hb, Pi.single_apply]
  simp only [digit_weighted_with_piecewise_gamma, e] at hs q
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := γ.galois_image_membership (Λ := ⊤) (ν := ν) (y := u *ᵥ h) hs c1 (fun a f => (Int.cast_ne_zero.2 f.2.ne').isUnit) fun a f => by
    rw [← mulVec_sub, sub_sub_cancel]
    exact by_contra fun p => let ⟨_, p1, p2⟩ := q N 1 (by omega) z integer_matrix_one a p; f ⟨trivial, p1.trans_eq (Int.cast_injective p2).symm⟩
  exact ⟨_, mul_mem (mem_G_of_mem_G_prime w_of_EE_identity) (mem_G_of_mem_G_prime u1), ν, by rw [← mulVec_mulVec, w_of_WEx_identity, hs]⟩
theorem diagonalization_by_weight_action_algebraic_group_decomposition_2 : diagonalization_by_weight_action_algebraic_group_decomposition_3 := fun n l H σ => ⟨1, one_pos, fun _ K _ _ h t => by
  obtain ⟨c, -, -, hc⟩ := σ.H_satisfies_conditions
  have γ := hc c le_rfl K (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  rw [K_equals_G_when_two_is_unit γ.two]
  exact γ.multiplicative_map_preserves_nilpotent fun v => (iSup_le fun j v a => rel_exists_ev (Set.mem_univ j) (Module.End.mem_eigenspace_iff.1 a) : _ ≤ set_indicator_representation H h _)
    (t.ge Submodule.mem_top)⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition
