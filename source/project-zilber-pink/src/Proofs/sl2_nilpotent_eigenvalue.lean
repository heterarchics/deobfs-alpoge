import Proofs.lie_sl2_triple_existence
import Proofs.good_pair_p_adic_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition.to_real_block_matrix Polynomial
open IsNilpotent (exp)
variable {K : Type} [Field K] [CharZero K]
theorem nilpotent_from_commutator_relation {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] {H F : A} (h : H * F = F * H - (2 : K) • F) :
    IsNilpotent F := by
  have k : ∀ m : ℕ, H * F ^ m - F ^ m * H = (-2 * m : K) • F ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, eq_add_of_sub_eq ih, add_mul, mul_assoc _ H, h, mul_sub, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
      push_cast
      module
  by_contra a
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (-2 * m : K)) (fun i j e => by simpa using e) (fun m => ?_)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (k m), fun e => a ⟨m, e⟩⟩
theorem injectivity_on_weight_set {V : Type} [AddCommGroup V] [Module K V] {E F H : Module.End K V} (h1 : ∀ v, E (F v) = F (E v) + H v)
    (h2 : ∀ v, E (H v) = H (E v) - (2 : K) • E v) (h3 : ∀ v, H (F v) = F (H v) - (2 : K) • F v) (n : IsNilpotent F) {W : Set V}
    (w : ∀ v ∈ W, ∀ i : ℕ, H v - (i : K) • v ∈ W ∧ (H v = (i : K) • v → v = 0)) : ∀ v ∈ W, E v = 0 → v = 0 := by
  have a : ∀ (i : ℕ) v, H ((F ^ i) v) = (F ^ i) (H v) - (2 * i : K) • (F ^ i) v := fun i v => by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ', Module.End.mul_apply, h3, ih, map_sub, map_smul]
      push_cast
      module
  have b : ∀ (i : ℕ) v, E v = 0 → E ((F ^ (i + 1)) v) = (i + 1 : K) • (F ^ i) (H v - (i : K) • v) := fun i v e => by
    induction i with
    | zero => simp [h1, e]
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, h1, ih, a]
      simp only [pow_succ', Module.End.mul_apply, map_sub, map_smul]
      push_cast
      module
  have c : ∀ m : ℕ, ∀ v ∈ W, E v = 0 → (F ^ m) v = 0 → v = 0 := fun m => by
    induction m with
    | zero => exact fun _ _ _ e => e
    | succ m ih =>
      refine fun v s e f => (w v s m).2 (sub_eq_zero.1 (ih _ (w v s m).1 (by simp [h2, e]) ?_))
      have := b m v e
      rw [f, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero m)
  obtain ⟨m, hm⟩ := n
  exact fun v s e => c m v s e (by rw [hm]; rfl)
variable {n : ℕ} {L : structure_alt_jac n}
omit [CharZero K] in
theorem minpoly_preserved_under_linalg_equiv (g : sq_matrix n K) : minpoly K (toLinAlgEquiv' g) = minpoly K g := minpoly.algEquiv_eq toLinAlgEquiv' g
theorem semisimple_iff_linalg_semisimple {g : sq_matrix n K} : separable_element g ↔ Module.End.IsSemisimple (toLinAlgEquiv' g) :=
  ⟨fun h => Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.squarefree (minpoly_preserved_under_linalg_equiv g ▸ minpoly.aeval _ _),
    fun h => PerfectField.separable_iff_squarefree.2 (minpoly_preserved_under_linalg_equiv g ▸ h.minpoly_squarefree)⟩
theorem separable_element.e_is_idempotent {g : sq_matrix n K} (h : separable_element g) (c : K) {N : sq_matrix n K} (coordinate_cell : IsNilpotent N) (k : Commute g N) {v : vec_2 n K}
    (e : g *ᵥ v - c • v = N *ᵥ v) : g *ᵥ v = c • v :=
  sub_eq_zero.1 (b_jacobi_identity (D := toLinAlgEquiv' g - algebraMap K _ c) (M := toLinAlgEquiv' N)
    (Module.End.isSemisimple_sub_algebraMap_iff.2 (semisimple_iff_linalg_semisimple.1 h)) (coordinate_cell.map toLinAlgEquiv')
    ((k.map toLinAlgEquiv').sub_left (Algebra.commutes c _)) (β := v) (by simpa using e) :)
theorem separable_element.iterate_R_ge_two {g : sq_matrix n K} (h : separable_element g) (c : K) {v : vec_2 n K} (e : g *ᵥ (g *ᵥ v - c • v) = c • (g *ᵥ v - c • v)) :
    g *ᵥ v = c • v := by
  obtain ⟨q, a, b, d⟩ := semisimple_invariant_submodule (semisimple_iff_linalg_semisimple.1 h) (toLinAlgEquiv' g - algebraMap K (Module.End K (vec_2 n K)) c :) fun v e => by
    simpa [mulVec_sub, mulVec_smul] using congrArg (g *ᵥ ·) e
  obtain ⟨w, m, k⟩ := d v
  refine sub_eq_zero.1 (b (g *ᵥ v - c • v) ?_ (by simpa [sub_eq_zero, -map_sub] using e))
  exact (show _ = g *ᵥ v - c • v from k) ▸ q.sub_mem (a w m) (q.smul_mem c m)
theorem jordan_decomposition_ad (u : (transpose_relation L K).det ≠ 0) (h : vec_2 n K) : ∃ (s : vec_2 n K) (N : sq_matrix n K), separable_element (ad L K s) ∧ IsNilpotent N ∧
    ad L K h = ad L K s + N ∧ ∀ x, Commute x (ad L K h) → Commute x N := by
  obtain ⟨m, m1, s, -, double_poly_map, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K h))
  obtain ⟨N, rfl⟩ := toLinAlgEquiv'.surjective m
  obtain ⟨S, rfl⟩ := toLinAlgEquiv'.surjective s
  have c : ∀ x, Commute x (ad L K h) → Commute x N := fun x a => toLinAlgEquiv'.injective (by
    rw [map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute m1 (a.map toLinAlgEquiv'))
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq, add_comm] at e
  have n : IsNilpotent N := (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 double_poly_map
  have k : Commute S N := by
    rw [eq_sub_of_add_eq e.symm]
    exact (c _ (Commute.refl _)).sub_left (Commute.refl N)
  have q := (semisimple_iff_linalg_semisimple.2 s2).squarefree
  have z := minpoly.aeval K S
  obtain ⟨s, rfl⟩ := ad_surjective u (δ := S) fun x => by
    have := b_jacobi_identity (D := action_end S + right_mul_end S - left_mul_end S) (M := left_mul_end N - (action_end N + right_mul_end N)) (β := ad_linear_map_simultaneous_diagonalization_lie L K)
      (Module.End.IsSemisimple.sub_of_commute ((left_mul_commutes_action S S).add_right (left_mul_commutes_right_mul_lie_exp_nilpotent_decomposition S S)).symm
        (Module.End.IsSemisimple.add_of_commute (action_commutes_right_mul S S) (left_comp_is_lie_hom.at_5 q z) (right_mul_is_lie_hom.at_5 q z)) (left_mul_is_lie_hom.at_5 q z))
      (((left_mul_commutes_action N N).add_right (left_mul_commutes_right_mul_lie_exp_nilpotent_decomposition N N)).isNilpotent_sub (left_mul_is_lie_hom.multiplicative_map_preserves_nilpotent n) ((action_commutes_right_mul N N).isNilpotent_add (left_comp_is_lie_hom.multiplicative_map_preserves_nilpotent n) (right_mul_is_lie_hom.multiplicative_map_preserves_nilpotent n)))
      ((((left_mul_commutes_action N S).symm.sub_right ((left_comp_is_lie_hom.special_perm_commutes_with_product k).add_right (action_commutes_right_mul S N))).add_left
        ((left_mul_commutes_right_mul_lie_exp_nilpotent_decomposition N S).symm.sub_right ((action_commutes_right_mul N S).symm.add_right (right_mul_is_lie_hom.special_perm_commutes_with_product k)))).sub_left
        ((left_mul_is_lie_hom.special_perm_commutes_with_product k).sub_right ((left_mul_commutes_action S N).add_right (left_mul_commutes_right_mul_lie_exp_nilpotent_decomposition S N)))) (LinearMap.ext fun x => by
        have := ad_antisymmetry_lie_algebra_adjoint_properties (L := L) h x
        rw [e, add_mulVec, ad_additive_adjoint_structure_constants] at this
        simp only [LinearMap.sub_apply, LinearMap.add_apply, left_mul_apply_lie_exp_nilpotent_decomposition, action_apply, right_mul_apply_lie_exp_nilpotent_decomposition, ← ad_eq_linear_map]
        rw [eq_sub_of_add_eq this]
        noncomm_ring)
    have := LinearMap.congr_fun this x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, left_mul_apply_lie_exp_nilpotent_decomposition, action_apply, right_mul_apply_lie_exp_nilpotent_decomposition, ← ad_eq_linear_map, LinearMap.zero_apply] at this
    exact eq_sub_of_add_eq (sub_eq_zero.1 this)
  exact ⟨s, N, semisimple_iff_linalg_semisimple.2 s2, n, e, c⟩
theorem commute_with_exp_nilpotent {A : Type} [Ring A] [Algebra ℚ A] {x y : A} (a : IsNilpotent x) (k : Commute y (exp x)) : Commute y x := by
  obtain ⟨m, hm⟩ := a.isNilpotent_exp_sub_one
  obtain ⟨N, n1, shift_two, degree_triple⟩ := log_of_nilpotent m (exp x - 1) (by rw [pow_succ, hm, zero_mul])
  have c := degree_triple x ((commute_exp (Commute.refl x)).sub_right (Commute.one_right x))
  have z := c.neg_left.isNilpotent_add a.neg n1
  obtain ⟨d, d1, d2⟩ := exp_le_two_pow z
  rw [IsNilpotent.exp_add_of_commute c.neg_left a.neg n1, shift_two, add_sub_cancel, IsNilpotent.exp_neg_mul_exp_self a, add_assoc,
    left_eq_add, mul_assoc, ← mul_one_add, ((d2 _ (Commute.refl _)).isNilpotent_mul_right z).isUnit_one_add.mul_left_eq_zero,
    neg_add_eq_zero] at d1
  exact d1 ▸ degree_triple y (k.sub_right (Commute.one_right y))
theorem sup_top_implies_existence {S : sq_matrix n K} (h : ∀ v, (∀ i : ℤ, ∃ w, v = S *ᵥ w - (i : K) • w) → v = 0) :
    ∃ s : Finset ℤ, aeval S (∏ i ∈ s, (X - C i : ℤ[X])) = 0 := by
  classical
  have f := (Module.End.finite_hasEigenvalue (toLinAlgEquiv' S)).preimage (f := Int.cast) Int.cast_injective.injOn
  refine ⟨f.toFinset, mulVec_injective (funext fun v => (h _ fun i => ?_).trans (zero_mulVec v).symm)⟩
  by_cases m : i ∈ f.toFinset
  · refine ⟨aeval S (∏ j ∈ f.toFinset.erase i, (X - C j : ℤ[X])) *ᵥ v, ?_⟩
    rw [← Finset.mul_prod_erase _ _ m, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  · obtain ⟨w, e⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero
      (toLinAlgEquiv' S - algebraMap K (Module.End K (vec_2 n K)) i :)).2 fun w e => by_contra fun z => m (f.mem_toFinset.2
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 e), z⟩))) _
    exact ⟨w, e.symm⟩
theorem det_nonzero_over_Q_implies_K (u : (transpose_relation L ℚ).det ≠ 0) : (transpose_relation L K).det ≠ 0 := by
  rw [show transpose_relation L K = (Rat.castHom K).mapMatrix (transpose_relation L ℚ) from Matrix.ext fun i j => by simp [transpose_relation], ← RingHom.map_det]
  exact (_root_.map_ne_zero _).2 u
theorem lie_element_decomposition (u : (transpose_relation L ℚ).det ≠ 0) {g : sq_matrix n K} (a : Lie.is_good_transform L g) : ∃ (s : sq_matrix n K) (e h : vec_2 n K),
    (∃ t : Finset ℤ, aeval (ad L K h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) ∧ ad L K h *ᵥ e = (2 : K) • e ∧ IsNilpotent (ad L K e) ∧
    g = s * exp (ad L K e) ∧ Commute s (ad L K h) ∧ Commute s (ad L K e) ∧ (e = 0 → separable_element g) ∧
    (∀ x, Commute x g → Commute x (ad L K e)) ∧
    ∀ x (k : ℤ), k < 0 → Commute x (ad L K e) → ad L K h * x - x * ad L K h = (k : K) • x → x = 0 := by
  obtain ⟨s, e, h, f, s1, s2, cancellation_mod_three, coordinate_cell, e1, e2, g_inverse_lipschitz, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := algebraic_group_decomposition.to_real_block_matrix.lie_closure_instance _ L K u g a
  obtain ⟨h', N, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := jordan_decomposition_ad (det_nonzero_over_Q_implies_K u) h
  simp only [Lie.commutator_x] at bound_iterated k_leq_R_bound card_le_two_pow_T
  have cN : Commute (ad L K h') N := by
    rw [eq_sub_of_add_eq sum_bounded_by_next_growth.symm]
    exact (opaque_implication_3 _ (Commute.refl _)).sub_left (Commute.refl N)
  have sq : ∀ (c : K) v, ad L K h *ᵥ v = c • v → ad L K h' *ᵥ v = c • v := fun c v e => t1.e_is_idempotent c t2.neg cN.neg_right (by
    rw [← e, sum_bounded_by_next_growth, add_mulVec, neg_mulVec, sub_add_cancel_left])
  have r1 : ad L K e * ad L K f = ad L K f * ad L K e + ad L K h := by rw [← bound_iterated, ad_antisymmetry_lie_algebra_adjoint_properties, add_sub_cancel]
  have r2 : ∀ {h}, ad L K h *ᵥ e = (2 : K) • e → ad L K e * ad L K h = ad L K h * ad L K e - (2 : K) • ad L K e := fun b => by
    rw [← ad_smul_linear_bilinear_symplectic_bounds, ← b, ad_antisymmetry_lie_algebra_adjoint_properties, sub_sub_cancel]
  have minimum_exponential_sum_implies_zero_derivative : ad L K h * ad L K f = ad L K f * ad L K h - (2 : K) • ad L K f := by
    rw [← ad_smul_linear_bilinear_symplectic_bounds, sub_eq_add_neg, ← ad_negation_simultaneous_diagonalization_lie, ← card_le_two_pow_T, ad_antisymmetry_lie_algebra_adjoint_properties, add_sub_cancel]
  have cs : ∀ {x}, s *ᵥ x = x → Commute s (ad L K x) := fun {x} b => (s1.2 x).trans (by rw [b])
  have ch : Commute s (ad L K h) := cs (by rw [← bound_iterated, parabolic_automorphism_structure.commutator_x s1.2, e2, g_inverse_lipschitz])
  have cH : Commute (ad L K h') (ad L K h) := sum_bounded_by_next_growth ▸ (Commute.refl _).add_right cN
  refine ⟨s, e, h', sup_top_implies_existence fun v w => ?_, sq _ _ k_leq_R_bound, coordinate_cell, e1, ?_, cs e2, fun z => ?_, fun x c => commute_with_exp_nilpotent coordinate_cell ?_, fun x k kappa_injective c d => ?_⟩
  · let W := {v | ∀ i : ℤ, ∃ w, v = ad L K h' *ᵥ w - (i : K) • w}
    have p := injectivity_on_weight_set (W := W) (E := toLin' (ad L K e)) (F := toLin' (ad L K f)) (H := toLin' (ad L K h))
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, r1, add_mulVec])
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, r2 k_leq_R_bound, sub_mulVec, smul_mulVec])
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, minimum_exponential_sum_implies_zero_derivative, sub_mulVec, smul_mulVec]) ((nilpotent_from_commutator_relation minimum_exponential_sum_implies_zero_derivative).map toLinAlgEquiv')
      fun v m i => ⟨fun j => (m j).elim fun w b => ⟨ad L K h *ᵥ w - (i : K) • w, by
        simp only [b, toLin'_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, cH.eq]
        module⟩, fun b => by
        obtain ⟨w, rfl⟩ := m i
        exact sub_eq_zero.2 (t1.iterate_R_ge_two _ (by simpa using sq _ _ b))⟩
    obtain ⟨m, hm⟩ := coordinate_cell
    suffices ∀ m : ℕ, ∀ v ∈ W, ad L K e ^ m *ᵥ v = 0 → v = 0 from this m v w (by rw [hm, zero_mulVec])
    intro m
    induction m with
    | zero => exact fun v _ b => by simpa using b
    | succ m ih =>
      refine fun v w b => p v w (ih _ (fun i => (w (i - 2)).elim fun w b => ⟨ad L K e *ᵥ w, ?_⟩)
        (by rwa [toLin'_apply, mulVec_mulVec, ← pow_succ]))
      simp only [b, toLin'_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, r2 (sq _ _ k_leq_R_bound), sub_mulVec, smul_mulVec]
      push_cast
      module
  · rw [eq_sub_of_add_eq sum_bounded_by_next_growth.symm]
    exact ch.sub_right (opaque_implication_3 s ch)
  · rw [e1, z, ad_zero_simultaneous_diagonalization_lie, IsNilpotent.exp_zero, mul_one]
    exact semisimple_iff_linalg_semisimple.2 s2
  · obtain ⟨s, rfl⟩ := s1.1
    rw [← Units.inv_mul_eq_iff_eq_mul] at e1
    exact e1 ▸ (Algebra.commute_of_mem_adjoin_singleton_of_commute cancellation_mod_three c).units_inv_right.mul_right c
  · let A : sq_matrix n K → Module.End K (sq_matrix n K) := fun y => LinearMap.mulLeft K y - LinearMap.mulRight K y
    have A1 : ∀ y z, A y z = y * z - z * y := fun _ _ => rfl
    have matrix_entrywise_analytic_complex_structure_analytic_matrices : ∀ {y}, IsNilpotent y → IsNilpotent (A y) := fun {y} b => (LinearMap.commute_mulLeft_right y y).isNilpotent_sub
      ((LinearMap.isNilpotent_mulLeft_iff K y).2 b) ((LinearMap.isNilpotent_mulRight_iff K y).2 b)
    have A2 : ∀ {a b c : sq_matrix n K}, a * b = b * a + c → ∀ v, A a (A b v) = A b (A a v) + A c v := fun {a b c} r v => by
      simp only [A1, eq_sub_of_add_eq' r.symm]
      noncomm_ring
    have coeff_map_ideal_image : ∀ {a b c : sq_matrix n K}, a * b = b * a - (2 : K) • c → ∀ v, A a (A b v) = A b (A a v) - (2 : K) • A c v :=
      fun {a b c} r v => by
        rw [A2 (r.trans (sub_eq_add_neg _ _)), A1 (-_), A1 c, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_sub]
        abel
    refine injectivity_on_weight_set (W := {x | A (ad L K h') x = (k : K) • x}) (A2 r1) (coeff_map_ideal_image (r2 k_leq_R_bound)) (coeff_map_ideal_image minimum_exponential_sum_implies_zero_derivative) (matrix_entrywise_analytic_complex_structure_analytic_matrices (nilpotent_from_commutator_relation minimum_exponential_sum_implies_zero_derivative))
      (fun v (m : _ = _) i => ⟨?_, fun b => ?_⟩) x d (sub_eq_zero.2 c.eq.symm)
    · show _ = _
      rw [map_sub, A2 (c := 0) (cH.eq.trans (add_zero _).symm), m, map_smul, map_smul, m, A1 0]
      simp only [zero_mul, mul_zero, sub_zero, add_zero]
      module
    · have := b_jacobi_identity (D := algebraMap K _ ((i : K) - k)) (M := A N) (β := v) (Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id) (matrix_entrywise_analytic_complex_structure_analytic_matrices t2)
        (Algebra.commutes _ _) (by
          rw [Module.algebraMap_end_apply, sub_smul, ← b, ← m, sum_bounded_by_next_growth, A1, A1, A1]
          noncomm_ring)
      exact (smul_eq_zero.1 (show ((i : K) - k) • v = 0 from this)).resolve_left (sub_ne_zero.2 fun z => by
        have : (i : ℤ) = k := by exact_mod_cast z
        omega)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
