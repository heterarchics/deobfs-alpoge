import Proofs.hensel_lifting_deformation
import Proofs.lie_sl2_triple_existence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.unipotent_submonoid_and_eigenvector_separation
open Matrix Polynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition.to_real_block_matrix
open IsNilpotent (exp)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {A X Y : sq_matrix n K} {x e h t : vec_2 n K} {a : K}

theorem aeval_intertwining (h : A * X = Y * A) (x : IsNilpotent X) (y : IsNilpotent Y) : A * exp X = exp Y * A := by
  obtain ⟨k, hk⟩ := x
  obtain ⟨l, hl⟩ := y
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left k l) hk),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right k l) hl), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h i).eq]
theorem exp_ad_mem_set (h : IsNilpotent (ad L K x)) : parabolic_automorphism_structure L (exp (ad L K x)) := fun y => by
  have c1 : Commute (left_mul_end (ad L K x)) (right_mul_end (ad L K x)) := end_ext fun _ _ => (mul_assoc _ _ _).symm
  have c2 : Commute (left_mul_end (ad L K x)) (action_end (ad L K x)) := end_ext fun _ _ => rfl
  have abs_le_one_cases : Commute (right_mul_end (ad L K x)) (action_end (ad L K x)) := end_ext fun _ _ => rfl
  have n1 := abs_le_one_cases.isNilpotent_add (right_mul_is_lie_hom.multiplicative_map_preserves_nilpotent h) (left_comp_is_lie_hom.multiplicative_map_preserves_nilpotent h)
  have shift_two := (c1.add_right c2).isNilpotent_sub (left_mul_is_lie_hom.multiplicative_map_preserves_nilpotent h) n1
  have z : exp (left_mul_end (ad L K x) - (right_mul_end (ad L K x) + action_end (ad L K x))) (ad_linear_map_simultaneous_diagonalization_lie L K) = ad_linear_map_simultaneous_diagonalization_lie L K :=
    (IsNilpotent.exp_smul_eq_sum (k := 1) (m := ad_linear_map_simultaneous_diagonalization_lie L K) (by
      rw [pow_one]
      exact LinearMap.ext fun y => sub_eq_zero.2 (eq_add_of_sub_eq' ((ad_antisymmetry_lie_algebra_adjoint_properties x y).symm.trans (action_apply _ (ad_linear_map_simultaneous_diagonalization_lie L K) y).symm))) shift_two).trans
      (by simp)
  have := IsNilpotent.exp_add_of_commute (((c1.add_right c2).symm).sub_right (.refl _)) n1 shift_two
  rw [add_sub_cancel, IsNilpotent.exp_add_of_commute abs_le_one_cases (right_mul_is_lie_hom.multiplicative_map_preserves_nilpotent h) (left_comp_is_lie_hom.multiplicative_map_preserves_nilpotent h), ← left_mul_is_lie_hom.exp h, ← right_mul_is_lie_hom.exp h, ← left_comp_is_lie_hom.exp h] at this
  have := LinearMap.congr_fun (LinearMap.congr_fun this (ad_linear_map_simultaneous_diagonalization_lie L K)) y
  rwa [Module.End.mul_apply, z, Module.End.mul_apply, left_mul_apply_lie_exp_nilpotent_decomposition, right_mul_apply_lie_exp_nilpotent_decomposition, action_apply] at this
theorem exp_truncated_series (h : IsNilpotent A) (z : A *ᵥ A *ᵥ A *ᵥ x = 0) : exp A *ᵥ x = x + A *ᵥ x + (2 : K)⁻¹ • A *ᵥ A *ᵥ x := by
  have := IsNilpotent.exp_smul_eq_sum (a := toLin' A) (k := 3) (m := x) (by simpa [pow_succ] using z) (h.map toLinAlgEquiv')
  rw [← toLin'_apply, show toLin' (exp A) = exp (toLin' A) from IsNilpotent.map_exp h toLinAlgEquiv']
  refine this.trans ?_
  simp [Finset.sum_range_succ, pow_succ, ← Rat.cast_smul_eq_qsmul K]
omit [CharZero K] in
theorem ev (h : A *ᵥ x = a • x) (P : K[X]) : aeval A P *ᵥ x = P.eval a • x := by
  have : ∀ k, A ^ k *ᵥ x = a ^ k • x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  rw [aeval_eq_sum_range, eval_eq_sum_range, sum_mulVec, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, this, smul_smul]
omit [CharZero K] in
theorem property_B_monotone_in_R (h : A * X = Y * A) (P : K[X]) : A * aeval X P = aeval Y P * A := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h i).eq]

variable (L K) in
def U : Submonoid (sq_matrix n K) := .closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = exp (ad L K x)}
theorem unipotent_element_properties (h : A ∈ U L K) : parabolic_automorphism_structure L A ∧ (∃ B ∈ U L K, A * B = 1) ∧ ∀ g g', parabolic_automorphism_structure L g → g * g' = 1 → g * A * g' ∈ U L K := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨x, h, rfl⟩ := h
    refine ⟨exp_ad_mem_set h, ⟨_, Submonoid.subset_closure ⟨-x, ad_negation_simultaneous_diagonalization_lie (L := L) x ▸ h.neg, rfl⟩, ad_negation_simultaneous_diagonalization_lie (L := L) x ▸ h.exp_mul_exp_neg_self⟩,
      fun g g' a i => ?_⟩
    have m : IsNilpotent (ad L K (g *ᵥ x)) := h.imp fun k e => by
      rw [← mul_one (_ ^ k), ← i, ← mul_assoc, ← (SemiconjBy.pow_right (a x) k).eq, e, mul_zero, zero_mul]
    exact Submonoid.subset_closure ⟨_, m, by rw [aeval_intertwining (a x) h m, mul_assoc, i, mul_one]⟩
  | one => exact ⟨fun x => by simp, ⟨1, one_mem _, mul_one 1⟩, fun g g' _ i => by rw [mul_one, i]; exact one_mem _⟩
  | mul A B _ _ a b =>
    obtain ⟨A', a1, a2⟩ := a.2.1
    obtain ⟨B', bound_iterated, k_leq_R_bound⟩ := b.2.1
    refine ⟨a.1.mul b.1, ⟨_, mul_mem bound_iterated a1, by rw [mul_assoc, ← mul_assoc B, k_leq_R_bound, one_mul, a2]⟩, fun g g' c i => ?_⟩
    have := mul_mem (a.2.2 g g' c i) (b.2.2 g g' c i)
    rwa [mul_assoc _ g', ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 i, one_mul, ← mul_assoc, mul_assoc g] at this

variable {s : Finset ℤ} {O : Finset (vec_2 n K)} {χ ψ : vec_2 n K → ℤ}
variable (L s) in
def integral_matrix (t : vec_2 n K) : Prop := aeval (ad L K t) (Lagrange.nodal s (Int.cast : ℤ → K)) = 0
variable (L O) in
def p_adic_condition (χ : vec_2 n K → ℤ) (x : vec_2 n K) : Prop := ∀ t ∈ O, ad L K t *ᵥ x = (χ t : K) • x
variable (L s) in
def A_factorial_bound (φ : ℤ → K) (t : vec_2 n K) : sq_matrix n K := aeval (ad L K t) (Lagrange.interpolate s Int.cast φ)
theorem integral_matrix.lift_zero_mem (h : integral_matrix L s t) {i : ℤ} (e : ad L K t *ᵥ x = (i : K) • x) (x0 : x ≠ 0) : i ∈ s := by
  have := ev e (Lagrange.nodal s (Int.cast : ℤ → K))
  rw [h, zero_mulVec, Lagrange.eval_nodal] at this
  obtain ⟨j, m, z⟩ := Finset.prod_eq_zero_iff.1 ((smul_eq_zero.1 this.symm).resolve_right x0)
  rwa [Int.cast_injective (sub_eq_zero.1 z)]
theorem integral_matrix.A_factorial_bound (h : integral_matrix L s t) {i : ℤ} (e : ad L K t *ᵥ x = (i : K) • x) (φ : ℤ → K) : A_factorial_bound L s φ t *ᵥ x = φ i • x := by
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [unipotent_submonoid_and_eigenvector_separation.A_factorial_bound, ev e, Lagrange.eval_interpolate_at_node _ Int.cast_injective.injOn (h.lift_zero_mem e x0)]
omit [CharZero K] in
theorem p_adic_condition.commutator_x {y : vec_2 n K} (h : p_adic_condition L O χ x) (k : p_adic_condition L O ψ y) : p_adic_condition L O (χ + ψ) (ad L K x *ᵥ y) := fun t m => by
  rw [twisted_discriminant, h t m, k t m, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, Pi.add_apply, Int.cast_add, add_smul]
theorem matrix_image (i : ∀ t ∈ O, integral_matrix L s t) (c : ∀ t ∈ O, p_adic_condition L O 0 t) (N : Submodule K (vec_2 n K)) (h : ∀ χ x, p_adic_condition L O χ x → x ∈ N)
    (x : vec_2 n K) : x ∈ N := by
  classical
  induction O using Finset.induction generalizing x with
  | empty => exact h 0 x (by simp [p_adic_condition])
  | insert t O m ih =>
    have inverse_right_mul_eq_one := @Finset.mem_insert_of_mem _ _ O
    have it := i t (Finset.mem_insert_self _ _)
    refine ih (fun t m => i t (inverse_right_mul_eq_one m)) (fun t m u m' => c t (inverse_right_mul_eq_one m) u (inverse_right_mul_eq_one m')) (fun χ x w => ?_) x
    obtain rfl | ne := s.eq_empty_or_nonempty
    · rw [integral_matrix, Lagrange.nodal_empty, map_one] at it
      rw [← one_mulVec x, it, zero_mulVec]
      exact zero_mem N
    rw [← one_mulVec x, ← map_one (aeval (R := K) (ad L K t)), ← Lagrange.sum_basis (Int.cast_injective (α := K)).injOn ne, map_sum,
      sum_mulVec]
    refine sum_mem fun j hj => h (Function.update χ t j) _ fun u m' => ?_
    obtain rfl | m' := Finset.mem_insert.1 m'
    · have : aeval (ad L K u) ((Polynomial.X - C (j : K)) * Lagrange.basis s Int.cast j) = 0 := by
        rw [Lagrange.basis, Finset.prod_congr rfl fun _ _ => Lagrange.basisDivisor.eq_1 _ _, Finset.prod_mul_distrib, mul_left_comm,
          Finset.mul_prod_erase s (fun i : ℤ => Polynomial.X - C (i : K)) hj, map_mul]
        exact mul_eq_zero_of_right _ it
      rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at this
      rw [Function.update_self, mulVec_mulVec, this, smul_mulVec]
    · have : ad L K u * ad L K t = ad L K t * ad L K u := by
        rw [← sub_eq_zero, ← ad_antisymmetry_lie_algebra_adjoint_properties, c t (Finset.mem_insert_self _ _) u (inverse_right_mul_eq_one m')]
        simp [ad_zero_simultaneous_diagonalization_lie]
      rw [Function.update_of_ne (ne_of_mem_of_not_mem m' m), mulVec_mulVec, property_B_monotone_in_R this, ← mulVec_mulVec, w u m', mulVec_smul]
theorem eigenvector_separation (i : ∀ t ∈ O, integral_matrix L s t) (c : ∀ t ∈ O, p_adic_condition L O 0 t) (h : ∀ χ x, p_adic_condition L O χ x → X *ᵥ x = Y *ᵥ x) : X = Y :=
  mulVec_injective (funext (matrix_image i c (LinearMap.eqLocus X.mulVecLin Y.mulVecLin) h))
omit [CharZero K] in
theorem height_prod_le (S : Submonoid (sq_matrix n K)) (φ : vec_2 n K → (vec_2 n K → ℤ) → K) (T : Finset (vec_2 n K))
    (h : ∀ t ∈ T, ∃ M ∈ S, ∀ χ x, p_adic_condition L O χ x → M *ᵥ x = φ t χ • x) : ∃ M ∈ S, ∀ χ x, p_adic_condition L O χ x → M *ᵥ x = (∏ t ∈ T, φ t χ) • x := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert t T m ih =>
    obtain ⟨M, a, b⟩ := ih fun t m => h t (Finset.mem_insert_of_mem m)
    obtain ⟨M', c, d⟩ := h t (Finset.mem_insert_self _ _)
    exact ⟨_, mul_mem a c, fun χ x w => by rw [← mulVec_mulVec, d χ x w, mulVec_smul, b χ x w, smul_smul, Finset.prod_insert m]⟩
theorem p_adic_condition.multiplicative_map_preserves_nilpotent (i : ∀ t ∈ O, integral_matrix L s t) (c : ∀ t ∈ O, p_adic_condition L O 0 t) (w : p_adic_condition L O χ e) (m : t ∈ O) (z : χ t ≠ 0) :
    IsNilpotent (ad L K e) := ⟨2 * s.sup Int.natAbs + 1, eigenvector_separation i c fun ψ x v => by
  have : ∀ k : ℕ, p_adic_condition L O (k • χ + ψ) (ad L K e ^ k *ᵥ x) := fun k => by
    induction k with
    | zero => simpa using v
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, succ_nsmul', add_assoc]; exact w.commutator_x ih
  rw [zero_mulVec]
  by_contra n
  have a := Finset.le_sup (f := Int.natAbs) ((i t m).lift_zero_mem (this _ t m) n)
  have b := Finset.le_sup (f := Int.natAbs) ((i t m).lift_zero_mem (v t m) fun e => n (by rw [e, mulVec_zero]))
  generalize s.sup Int.natAbs = B at a b
  have := Nat.le_mul_of_pos_right (2 * B + 1) (Int.natAbs_pos.2 z)
  rw [← Int.natAbs_natCast (2 * B + 1), ← Int.natAbs_mul, Int.natAbs_natCast] at this
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at a
  omega⟩

theorem identity_2 (u : (transpose_relation L K).det ≠ 0) (i : ∀ t ∈ O, integral_matrix L s t) (c : ∀ t ∈ O, p_adic_condition L O 0 t) (w : p_adic_condition L O χ e) (m : t ∈ O) (z : χ t ≠ 0) :
    ∃ r ∈ U L K, ∃ k, p_adic_condition L O 0 k ∧ ad L K k *ᵥ e = (2 : K) • e ∧ ∀ t ∈ O, r *ᵥ t = t - (χ t : K) • k := by
  classical
  have pair_index_with_even_embedding := w.multiplicative_map_preserves_nilpotent i c m z
  have pr : ∀ χ : vec_2 n K → ℤ, ∃ M : sq_matrix n K, ∀ ψ x, p_adic_condition L O ψ x → M *ᵥ x = if ∀ t ∈ O, ψ t = χ t then x else 0 := fun χ =>
    (height_prod_le (L := L) (O := O) ⊤ (fun t ψ => if ψ t = χ t then 1 else 0) O fun t m => ⟨_, trivial, fun ψ x v =>
      (i t m).A_factorial_bound (v t m) fun j => if j = χ t then 1 else 0⟩).imp fun M h ψ x v => by
        rw [h.2 ψ x v, Finset.prod_boole]
        split_ifs <;> simp
  let W : Submodule K (vec_2 n K) := ⨅ t ∈ O, LinearMap.eqLocus (ad L K t).mulVecLin (((-χ) t : K) • LinearMap.id)
  have mem_sup_iff_sub_mul : ∀ x, x ∈ W ↔ p_adic_condition L O (-χ) x := fun x => by simp only [W, Submodule.mem_iInf]; rfl
  obtain ⟨f, wf, hf⟩ : ∃ f, p_adic_condition L O (-χ) f ∧ ad L K (ad L K e *ᵥ f) *ᵥ e = (2 : K) • e := by
    obtain ⟨y, hy⟩ := nilpotent_adjoint_preimage u pair_index_with_even_embedding
    obtain ⟨P, hP⟩ := pr χ
    obtain ⟨Q, hQ⟩ := pr (-χ)
    have : ad L K e * ad L K e * Q = P * (ad L K e * ad L K e) := eigenvector_separation i c fun ψ x v => by
      simp only [← mulVec_mulVec]
      rw [hQ ψ x v, hP _ _ (w.commutator_x (w.commutator_x v)), apply_ite (ad L K e *ᵥ ad L K e *ᵥ ·), mulVec_zero, mulVec_zero]
      exact if_congr (forall₂_congr fun t _ => by simp only [Pi.add_apply, Pi.neg_apply]; omega) rfl rfl
    refine ⟨Q *ᵥ (-2 : K) • y, (mem_sup_iff_sub_mul _).1 (matrix_image i c (W.comap Q.mulVecLin) (fun ψ x v => (mem_sup_iff_sub_mul _).2 fun t m => ?_) _), ?_⟩
    · rw [mulVecLin_apply, hQ ψ x v]
      split_ifs with q
      exacts [q t m ▸ v t m, by simp]
    · rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, mulVec_mulVec, this, mulVec_smul, ← mulVec_mulVec, hy, hP χ e w, if_pos fun _ _ => rfl, neg_smul,
        neg_neg]
  have option_degree_weight : p_adic_condition L O 0 (ad L K e *ᵥ f) := add_neg_cancel χ ▸ w.commutator_x wf
  have s1 := eq_add_of_sub_eq' (ad_antisymmetry_lie_algebra_adjoint_properties (L := L) e f).symm
  generalize hk : ad L K e *ᵥ f = k at hf option_degree_weight s1
  have s2 : ad L K e * ad L K k = ad L K k * ad L K e - (2 : K) • ad L K e := by rw [← ad_smul_linear_bilinear_symplectic_bounds, ← hf, ad_antisymmetry_lie_algebra_adjoint_properties, sub_sub_cancel]
  have st : ∀ x ∈ W ⊓ LinearMap.ker (ad L K e).mulVecLin, ((ad L K k).mulVecLin + (2 : K) • LinearMap.id : Module.End K _) x ∈
      W ⊓ LinearMap.ker (ad L K e).mulVecLin := fun x hx => add_mem ⟨(mem_sup_iff_sub_mul _).2 (zero_add (-χ) ▸ option_degree_weight.commutator_x ((mem_sup_iff_sub_mul x).1 hx.1)),
    show ad L K e *ᵥ ad L K k *ᵥ x = 0 by
      rw [mulVec_mulVec, s2, sub_mulVec, smul_mulVec, ← mulVec_mulVec, show ad L K e *ᵥ x = 0 from hx.2]; simp⟩
      (Submodule.smul_mem _ _ hx)
  obtain ⟨⟨y, one_le_y_x, y2⟩, hy⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (LinearMap.restrict _ st)).2
    fun ⟨x, _, c0_prime_bound⟩ e0 => Subtype.ext (by
      replace e0 : ad L K k *ᵥ x = -((2 : K) • x) := eq_neg_of_add_eq_zero_left (congrArg Subtype.val e0)
      have : ∀ j, ∃ y, ad L K e ^ j *ᵥ y = x := fun j => by
        induction j with
        | zero => exact ⟨x, by simp⟩
        | succ j ih =>
          obtain ⟨y, hy⟩ := ih
          have n1 : (j + 1 : K) ≠ 0 := by exact_mod_cast j.succ_ne_zero
          have shift_two : (j + 2 : K) ≠ 0 := by exact_mod_cast (j + 1).succ_ne_zero
          refine ⟨(-((j + 1) * (j + 2)) : K)⁻¹ • ad L K f *ᵥ y, ?_⟩
          rw [mulVec_smul, mulVec_mulVec, power_commutator_identity s1 s2, inv_smul_eq_iff₀ (neg_ne_zero.2 (mul_ne_zero n1 shift_two)), pow_succ']
          simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, hy, e0, show ad L K e *ᵥ x = 0 from c0_prime_bound, mulVec_zero]
          module
      obtain ⟨j, hj⟩ := pair_index_with_even_embedding
      obtain ⟨y, rfl⟩ := this j
      exact (congrArg (· *ᵥ y) hj).trans (zero_mulVec y))) ⟨ad L K k *ᵥ f + (2 : K) • f,
    add_mem ((mem_sup_iff_sub_mul _).2 (zero_add (-χ) ▸ option_degree_weight.commutator_x wf)) (Submodule.smul_mem _ _ ((mem_sup_iff_sub_mul _).2 wf)), show ad L K e *ᵥ _ = 0 by
      rw [mulVec_add, mulVec_mulVec, s2, sub_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_smul, hk, ad_self_zero]; simp⟩
  replace hy : ad L K k *ᵥ y + (2 : K) • y = _ := congrArg Subtype.val hy
  obtain ⟨g, specialized_vector, g1, g2⟩ : ∃ g, p_adic_condition L O (-χ) g ∧ ad L K g *ᵥ e = k ∧ ad L K g *ᵥ k = (2 : K) • g :=
    ⟨y - f, (mem_sup_iff_sub_mul _).1 (sub_mem one_le_y_x ((mem_sup_iff_sub_mul _).2 wf)), by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_sub, hk, show ad L K e *ᵥ y = 0 from y2]; simp, by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_sub, eq_sub_of_add_eq hy]; module⟩
  have norm_squared_bound := specialized_vector.multiplicative_map_preserves_nilpotent i c m (neg_ne_zero.2 z)
  have e1 : ad L K e *ᵥ k = -((2 : K) • e) := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, hf]
  have E_in_algebra : exp (ad L K e) ∈ U L K := Submonoid.subset_closure ⟨e, pair_index_with_even_embedding, rfl⟩
  refine ⟨_, mul_mem E_in_algebra (mul_mem (Submonoid.subset_closure ⟨g, norm_squared_bound, rfl⟩) E_in_algebra), k, option_degree_weight, hf, fun t m => ?_⟩
  have t1 : ad L K e *ᵥ t = -((χ t : K) • e) := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, w t m]
  have t2 : ad L K g *ᵥ t = (χ t : K) • g := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, specialized_vector t m]; simp
  rw [← mulVec_mulVec, ← mulVec_mulVec, exp_truncated_series pair_index_with_even_embedding (x := t), exp_truncated_series norm_squared_bound, exp_truncated_series pair_index_with_even_embedding] <;>
    simp only [mulVec_add, mulVec_neg, mulVec_smul, t1, t2, g1, g2, e1, ad_self_zero, ad_antisymmetric_simultaneous_diagonalization_lie e g, mulVec_zero] <;> module

theorem bound (u : (transpose_relation L K).det ≠ 0) (i : ∀ t ∈ O, integral_matrix L s t) (c : ∀ t ∈ O, p_adic_condition L O 0 t) (o : ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t) :
    O.card ≤ (n + 1) ^ n := by
  classical
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := exists_linearIndependent K {x | ∃ χ, p_adic_condition L O χ x}
  have := card_le_two_pow_T.setFinite.fintype
  choose χ hχ using fun x : b => bound_iterated x.2
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : b => (ad L K h).charpoly.roots.toFinset)
    (fun t x => (χ x t : K)) (fun t m => Fintype.mem_piFinset.2 fun x => ?_) fun t m t' m' e => ?_).trans ?_
  · obtain ⟨w, w_of_EE_identity, rfl⟩ := o t m
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := unipotent_element_properties w_of_EE_identity
    rw [Multiset.mem_toFinset, mem_roots (charpoly_monic _).ne_zero, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    refine ⟨w' *ᵥ x, fun z => card_le_two_pow_T.ne_zero x (by rw [← one_mulVec x.1, ← j, ← mulVec_mulVec, z, mulVec_zero]), ?_⟩
    have := a.action_preserves_membership j (w *ᵥ h)
    rw [mulVec_mulVec, mul_eq_one_comm.1 j, one_mulVec] at this
    rw [sub_mulVec, mulVec_mulVec _ (ad L K h), ← this, ← mulVec_mulVec, hχ x _ m, mulVec_smul, scalar_apply, ← smul_one_eq_diagonal,
      smul_mulVec, one_mulVec, sub_self]
  · refine sub_eq_zero.1 (ad_compat_cast u (by
      rw [ad_subtractive_simultaneous_diagonalization_lie, sub_eq_zero]
      refine eigenvector_separation i c fun ψ x v => Submodule.span_le (p := LinearMap.eqLocus (ad L K t).mulVecLin (ad L K t').mulVecLin).2
        (fun y hy => ?_) (k_leq_R_bound.ge (Submodule.subset_span ⟨ψ, v⟩))
      exact (hχ ⟨y, hy⟩ t m).trans ((congrArg (· • y) (congrFun e ⟨y, hy⟩)).trans (hχ ⟨y, hy⟩ t' m').symm)))
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
  exact (Nat.pow_le_pow_left ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by simp))) _).trans
    (Nat.pow_le_pow_right n.succ_pos (by simpa using card_le_two_pow_T.fintype_card_le_finrank))

theorem matrix_block_embedding : combined_implications := by
  refine fun n L u => ⟨_, Nat.factorial_pos ((n + 1) ^ n), fun K _ _ h z z0 ⟨s, hs⟩ => ?_⟩
  classical
  replace u : (transpose_relation L K).det ≠ 0 := by
    rw [show transpose_relation L K = (Rat.castHom K).mapMatrix (transpose_relation L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 u
  replace hs : integral_matrix L s h := by
    rw [← aeval_map_algebraMap K] at hs
    simpa [integral_matrix, Lagrange.nodal, Polynomial.map_prod] using hs
  have it : ∀ t, (∃ w ∈ U L K, w *ᵥ h = t) → integral_matrix L s t := by
    rintro _ ⟨w, w_of_EE_identity, rfl⟩
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := unipotent_element_properties w_of_EE_identity
    rw [integral_matrix, ← mul_one (aeval _ _), ← j, ← mul_assoc, ← property_B_monotone_in_R (a h), hs, mul_zero, zero_mul]
  obtain ⟨O, ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := Set.Finite.exists_maximalFor' Finset.card
    {O : Finset (vec_2 n K) | h ∈ O ∧ (∀ t ∈ O, p_adic_condition L O 0 t) ∧ ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t}
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun O m => bound u (fun t a => it t (m.2.2 t a)) m.2.1 m.2.2))
    ⟨{h}, by simp, by simp [p_adic_condition, ad_self_zero], by simpa using ⟨1, one_mem _, one_mulVec h⟩⟩
  have i := fun t a => it t (positive_definite_preserved_by t a)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Finset.card_pos.2 ⟨h, one_le_I_one⟩) (bound u i one_le_two_pow_nat positive_definite_preserved_by)
  have D : ∀ (j : ℤ) χ x, p_adic_condition L O χ x → ∀ t ∈ O, A_factorial_bound L s (fun i => z ^ (j * i)) t *ᵥ x = z ^ (j * χ t) • x :=
    fun j χ x v t m => (i t m).A_factorial_bound (v t m) _
  have submatrix_2 : ∀ χ x, p_adic_condition L O χ x → x ≠ 0 → ∑ t ∈ O, χ t = 0 := fun χ x v x0 => by_contra fun ne => by
    obtain ⟨t, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r, r1, k, matrix_right_inverse, matrix_left_inverse, r2⟩ := identity_2 u i one_le_two_pow_nat v m z
    obtain ⟨-, ⟨r', -, j⟩, -⟩ := unipotent_element_properties r1
    have st : ∀ t ∈ O, r *ᵥ t ∈ O := fun t m => by_contra fun n => by
      have c : ∀ t' ∈ O, ad L K t' *ᵥ r *ᵥ t = 0 := fun t' m' => by
        rw [r2 t m, mulVec_sub, mulVec_smul, one_le_two_pow_nat t m t' m', matrix_right_inverse t' m']
        simp
      have := max_bound_bounded_arithmetic_instances_3_2 (j := insert (r *ᵥ t) O) ⟨Finset.mem_insert_of_mem one_le_I_one, by
        simp only [p_adic_condition, Finset.forall_mem_insert, Pi.zero_apply, Int.cast_zero, zero_smul] at one_le_two_pow_nat ⊢
        exact ⟨⟨ad_self_zero _, c⟩, fun t' m' => ⟨by rw [ad_antisymmetric_simultaneous_diagonalization_lie, c t' m', neg_zero], one_le_two_pow_nat t' m'⟩⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨(positive_definite_preserved_by t m).elim fun w e => ⟨_, mul_mem r1 e.1, by rw [← mulVec_mulVec, e.2]⟩, positive_definite_preserved_by⟩⟩
        (Finset.card_le_card (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have inj : Function.Injective r.mulVec := mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j)
    have := Finset.sum_image (s := O) (f := id) inj.injOn
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 st) (Finset.card_image_of_injective _ inj).ge,
      Finset.sum_congr rfl (show ∀ t ∈ O, id (r *ᵥ t) = id t - _ from r2), Finset.sum_sub_distrib, ← Finset.sum_smul, eq_comm,
      sub_eq_self, ← Int.cast_sum] at this
    rw [(smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 ne), ad_zero_simultaneous_diagonalization_lie, zero_mulVec] at matrix_left_inverse
    exact smul_ne_zero two_ne_zero x0 matrix_left_inverse.symm
  have aut : parabolic_automorphism_structure L (A_factorial_bound L s (fun i => z ^ (q * i)) h) := matrix_image i one_le_two_pow_nat (LinearMap.eqLocus (left_mul_end _ (ad_linear_map_simultaneous_diagonalization_lie L K)) (right_mul_end _ (action_end _ (ad_linear_map_simultaneous_diagonalization_lie L K))))
    fun χ x v => eigenvector_separation i one_le_two_pow_nat fun ψ y v' => by
      rw [left_mul_apply_lie_exp_nilpotent_decomposition, right_mul_apply_lie_exp_nilpotent_decomposition, action_apply, ← ad_eq_linear_map, ← ad_eq_linear_map, ← mulVec_mulVec, ← mulVec_mulVec, D _ _ _ (v.commutator_x v') h one_le_I_one, D _ _ _ v h one_le_I_one,
        D _ _ _ v' h one_le_I_one, ad_smul_linear_bilinear_symplectic_bounds, mulVec_smul, smul_mulVec, smul_smul, Pi.add_apply, mul_add, zpow_add₀ z0, mul_comm]
  obtain ⟨τ, t1, t2⟩ := height_prod_le (L := L) (O := O) (U L K) (fun t χ => z ^ (-q * χ t) * z ^ (q * χ h)) O fun t m => by
    obtain ⟨w, w_of_EE_identity, rfl⟩ := positive_definite_preserved_by t m
    obtain ⟨a, ⟨w', w_of_WEx_identity, j⟩, c⟩ := unipotent_element_properties w_of_EE_identity
    refine ⟨_, mul_mem (c _ (A_factorial_bound L s (fun i => z ^ (-q * i)) h) aut (eigenvector_separation i one_le_two_pow_nat fun χ x v => ?_)) w_of_WEx_identity, fun χ x v => ?_⟩
    · rw [← mulVec_mulVec, D _ _ _ v h one_le_I_one, mulVec_smul, D _ _ _ v h one_le_I_one, smul_smul, ← zpow_add₀ z0]
      simp
    · rw [mul_assoc _ w, show w * A_factorial_bound L s _ h = A_factorial_bound L s _ (w *ᵥ h) * w from property_B_monotone_in_R (a h) _, mul_assoc, mul_assoc, j, mul_one,
        ← mulVec_mulVec, D _ _ _ v _ m, mulVec_smul, D _ _ _ v h one_le_I_one, smul_smul]
  refine ⟨τ, t1, fun x j e => ?_⟩
  rw [show τ = A_factorial_bound L s (fun i => z ^ ((O.card * q : ℕ) * i)) h from eigenvector_separation i one_le_two_pow_nat fun χ x v => ?_, hq]
  · exact hs.A_factorial_bound e _
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [t2 χ x v, D _ _ _ v h one_le_I_one, Finset.prod_mul_distrib, Finset.prod_const, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    show ∏ t ∈ O, z ^ (-q * χ t) = z ^ ∑ t ∈ O, -q * χ t from ?_, ← Finset.mul_sum, submatrix_2 χ x v x0, mul_zero, zpow_zero, one_mul,
    Nat.cast_mul, mul_comm _ (O.card : ℤ), mul_assoc]
  exact O.induction_on (by simp) fun a T m ih => by rw [Finset.prod_insert m, Finset.sum_insert m, zpow_add₀ z0, ih]

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.unipotent_submonoid_and_eigenvector_separation
