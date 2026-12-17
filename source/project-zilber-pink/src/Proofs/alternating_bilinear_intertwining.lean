import Proofs.idempotent_matrix_determinant
import Proofs.lie_sl2_triple_existence
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.filtration_structure_filtration_weight_decomposition
open Matrix Set almost_complex_lattice_automorphic.algebraic_group_decomposition.to_real_block_matrix
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : analytic_continuation_data n K} {g g' : sq_matrix n K} {x y : vec_2 n K} {d : Fin n → ℤ} {S S' S'' : Set ℤ}
variable (A) in
structure alternating_form_structure : Prop where
  alt : ∀ x y, A x *ᵥ y = -(A y *ᵥ x)
  commutator_x : ∀ x y, A (A x *ᵥ y) = A x * A y - A y * A x
  nd : ∀ y, (∀ x, (A x * A y).trace = 0) → y = 0
variable (A) in
def parabolic_automorphism_structure (g : sq_matrix n K) : Prop := ∀ x, g * A x = A (g *ᵥ x) * g
variable (A) in
def isomorphism_data_affine_map_intertwining : sq_matrix n K := of fun a b => (A (Pi.single a 1) * A (Pi.single b 1)).trace
theorem linear_expansion_of_A (y : vec_2 n K) : A y = ∑ i, y i • A (Pi.single i 1) := (congrArg A (pi_eq_sum_univ' y)).trans (by simp only [map_sum, map_smul])
theorem trace_form_component (y : vec_2 n K) (a) : (isomorphism_data_affine_map_intertwining A *ᵥ y) a = (A (Pi.single a 1) * A y).trace := by
  rw [linear_expansion_of_A y, Finset.mul_sum, trace_sum]
  simp only [mul_smul_comm, trace_smul, smul_eq_mul, mul_comm (y _)]; rfl
theorem germ_ring_hom_apply (x y : vec_2 n K) : x ⬝ᵥ isomorphism_data_affine_map_intertwining A *ᵥ y = (A x * A y).trace := by
  rw [linear_expansion_of_A x, Finset.sum_mul, trace_sum]
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, ← trace_form_component]; rfl
theorem parabolic_automorphism_structure.commutator_x (h : parabolic_automorphism_structure A g) (x y) : g *ᵥ A x *ᵥ y = A (g *ᵥ x) *ᵥ g *ᵥ y := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem parabolic_automorphism_structure.mul (h : parabolic_automorphism_structure A g) (h' : parabolic_automorphism_structure A g') : parabolic_automorphism_structure A (g * g') := fun x => by rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem parabolic_automorphism_structure.action_preserves_membership (h : parabolic_automorphism_structure A g) (e : g * g' = 1) : parabolic_automorphism_structure A g' := fun x => by
  have := h (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc (A x), ← this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem parabolic_automorphism_structure.transpose_2 (h : parabolic_automorphism_structure A g) (e : g * g' = 1) (x y) : (A x * A (g *ᵥ y)).trace = (A y * A (g' *ᵥ x)).trace := by
  rw [← mul_one (A (g *ᵥ y)), ← e, ← mul_assoc _ g, ← h, ← mul_assoc, trace_mul_comm, ← mul_assoc, h.action_preserves_membership e, mul_assoc, ← mul_assoc g',
    mul_eq_one_comm.1 e, one_mul, trace_mul_comm]
theorem parabolic_automorphism_structure.multiplicative_map_preserves_nilpotent (h : parabolic_automorphism_structure A g) (e : g * g' = 1) {k : ℕ} (z : A x ^ k = 0) : A (g *ᵥ x) ^ k = 0 := by
  rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (h x) k).eq, z, mul_zero, zero_mul]
theorem parabolic_automorphism_structure.cexp (h : parabolic_automorphism_structure A g) (e : g * g' = 1) (z : IsNilpotent (A x)) : g * exp (A x) = exp (A (g *ᵥ x)) * g := by
  obtain ⟨k, z⟩ := z
  rw [IsNilpotent.exp_eq_sum z, IsNilpotent.exp_eq_sum (h.multiplicative_map_preserves_nilpotent e z), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right (h x) i).eq]
theorem of_commute_condition (h : ∀ i b, g *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (g *ᵥ Pi.single i 1) *ᵥ g *ᵥ Pi.single b 1) : parabolic_automorphism_structure A g := fun y => by
  conv_rhs => rw [pi_eq_sum_univ' y, mulVec_sum, map_sum, Finset.sum_mul]
  rw [linear_expansion_of_A, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mulVec_smul, map_smul, mul_smul_comm, smul_mul_assoc, Matrix.ext_of_mulVec_single (M := g * A (Pi.single i 1))
      (N := A (g *ᵥ Pi.single i 1) * g) fun b => by rw [← mulVec_mulVec, h, mulVec_mulVec]]
section
variable (l : alternating_form_structure A)
include l
theorem alternating_form_structure.lift_mul_invariance : IsUnit (isomorphism_data_affine_map_intertwining A).det := isUnit_iff_ne_zero.2 fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  exact a (l.nd v fun x => by rw [← germ_ring_hom_apply, b, dotProduct_zero])
theorem alternating_form_structure.rep (φ : vec_2 n K →ₗ[K] K) : ∃ y, ∀ x, (A x * A y).trace = φ x := ⟨(isomorphism_data_affine_map_intertwining A)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [← germ_ring_hom_apply, mulVec_mulVec, mul_nonsing_inv _ l.lift_mul_invariance, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem alternating_form_structure.inj (h : A y = 0) : y = 0 := l.nd y fun x => by rw [h, mul_zero, trace_zero]
theorem alternating_form_structure.action_preserves_membership (x y z) : (A (A x *ᵥ y) * A z).trace = -(A y * A (A x *ᵥ z)).trace := by
  rw [l.commutator_x, l.commutator_x, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (A y) (A z)]
theorem alternating_form_structure.ad_surjective {δ : sq_matrix n K} (h : ∀ x, A (δ *ᵥ x) = δ * A x - A x * δ) : ∃ y, δ = A y := by
  obtain ⟨y, e⟩ := l.rep (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ A)
  refine ⟨y, Matrix.ext_of_mulVec_single fun b => sub_eq_zero.1 (l.nd _ fun a => ?_)⟩
  have : _ = (A (A (Pi.single b 1) *ᵥ a) * δ).trace := e (A (Pi.single b 1) *ᵥ a)
  rw [l.commutator_x] at this
  rw [map_sub, h, l.commutator_x]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (A a) _ (A (Pi.single b 1))] at this ⊢
  exact sub_eq_zero.2 this.symm
theorem alternating_form_structure.e_is_idempotent (h : IsNilpotent (A x)) : ∃ z, A x *ᵥ A x *ᵥ z = x := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (A x * A x).mulVecLin) (x := x)
    (fun ⟨z, e⟩ => f ⟨z, (mulVec_mulVec _ _ _).trans e⟩) inferInstance
  obtain ⟨y, hy⟩ := l.rep φ
  have z : A x *ᵥ A x *ᵥ y = 0 := l.nd _ fun v => by
    have : φ ((A x * A x) *ᵥ v) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, l.action_preserves_membership, l.action_preserves_membership, neg_neg] at this
  refine p ?_
  rw [← hy, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (nilpotent_XE_from_commutator K (Y := A (A x *ᵥ y)) h (by rw [l.commutator_x, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← l.commutator_x, z, map_zero])))).eq_zero
theorem alternating_form_structure.exp_nilpotent_intertiner (h : IsNilpotent (A x)) : parabolic_automorphism_structure A (exp (A x)) := fun y => by
  have n1 := (action_commutes_right_mul _ _).isNilpotent_add (left_comp_is_lie_hom.multiplicative_map_preserves_nilpotent h) (right_mul_is_lie_hom.multiplicative_map_preserves_nilpotent h)
  have c1 := (left_mul_commutes_action (A x) (A x)).add_right (left_mul_commutes_right_mul_lie_exp_nilpotent_decomposition (A x) (A x))
  have shift_two := c1.isNilpotent_sub (left_mul_is_lie_hom.multiplicative_map_preserves_nilpotent h) n1
  obtain ⟨c, e, f⟩ := exp_le_two_pow shift_two
  have z : (left_mul_end (A x) - (action_end (A x) + right_mul_end (A x))) A = 0 := LinearMap.ext fun v => by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, left_mul_apply_lie_exp_nilpotent_decomposition, action_apply, right_mul_apply_lie_exp_nilpotent_decomposition, l.commutator_x, sub_add_cancel, sub_self, LinearMap.zero_apply]
  have := IsNilpotent.exp_add_of_commute (c1.sub_left rfl).symm n1 shift_two
  rw [add_sub_cancel, e, mul_assoc, (f _ rfl).eq, IsNilpotent.exp_add_of_commute (action_commutes_right_mul _ _) (left_comp_is_lie_hom.multiplicative_map_preserves_nilpotent h) (right_mul_is_lie_hom.multiplicative_map_preserves_nilpotent h), ← left_mul_is_lie_hom.exp h, ← left_comp_is_lie_hom.exp h,
    ← right_mul_is_lie_hom.exp h] at this
  have := LinearMap.congr_fun (LinearMap.congr_fun this A) y
  simpa only [Module.End.mul_apply, LinearMap.add_apply, z, map_zero, add_zero, Module.End.one_apply, left_mul_apply_lie_exp_nilpotent_decomposition, action_apply, right_mul_apply_lie_exp_nilpotent_decomposition] using this
theorem alternating_form_structure.approx_log (h : parabolic_automorphism_structure A g) (u : IsNilpotent (g - 1)) : ∃ z, IsNilpotent (A z) ∧ g = exp (A z) := by
  obtain ⟨k, u⟩ := u
  obtain ⟨N, n1, shift_two, -⟩ := log_of_nilpotent k (g - 1) (by rw [pow_succ, u, zero_mul])
  rw [add_sub_cancel] at shift_two
  have := (rho_decomposition_unique (left_mul_is_lie_hom (n := n) (K := K)) left_comp_is_lie_hom right_mul_is_lie_hom left_mul_commutes_action left_mul_commutes_right_mul_lie_exp_nilpotent_decomposition action_commutes_right_mul (one_mul 1) (one_mul 1) (.one_left N) n1
    (Polynomial.irreducible_X_sub_C (1 : K)).squarefree (by simp) (β := A) (LinearMap.ext fun x => by
      rw [one_mul, shift_two, Module.End.mul_apply, left_mul_apply_lie_exp_nilpotent_decomposition, action_apply, right_mul_apply_lie_exp_nilpotent_decomposition]; exact h x)).2
  obtain ⟨z, rfl⟩ := l.ad_surjective (δ := N) fun x => eq_sub_of_add_eq (by
    have := (LinearMap.congr_fun this x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, left_mul_apply_lie_exp_nilpotent_decomposition, action_apply, right_mul_apply_lie_exp_nilpotent_decomposition] at this)
  exact ⟨z, n1, shift_two.symm⟩
end
variable (K) in
def mk_derivative_from_leibniz (d : Fin n → ℤ) : sq_matrix n K := diagonal fun a => (d a : K)
theorem diagonal_neg_2 : mk_derivative_from_leibniz K (-d) = -mk_derivative_from_leibniz K d := by simp [mk_derivative_from_leibniz]
variable (A) in
def jacobian_criterion_structure (d : Fin n → ℤ) : Prop := ∀ i a b, A (Pi.single i 1) a b ≠ 0 → d a = d i + d b
theorem diagonal_mul_single_eq_smul (v : Fin n → K) (i) : diagonal v *ᵥ Pi.single i 1 = v i • (Pi.single i 1 : vec_2 n K) := by
  ext a; by_cases e : a = i <;> simp [e]
theorem matrix_eq_entrywise (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem alternating_form_structure.height_data_distance (l : alternating_form_structure A) (h : A x = mk_derivative_from_leibniz K d) : jacobian_criterion_structure A d := fun i a b z => by
  have := l.commutator_x x (Pi.single i 1)
  rw [h, mk_derivative_from_leibniz, diagonal_mul_single_eq_smul, map_smul] at this
  have := matrix_eq_entrywise this a b
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at this
  exact Int.cast_injective (α := K) (mul_right_cancel₀ z (by push_cast; linear_combination -this))
variable (K d S) in
def vector_weight_support : Submodule K (vec_2 n K) where
  carrier := {y | ∀ a, d a ∉ S → y a = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (K d S) in
def theta_function_properties_trace_identities_and_valuation_bounds : Submodule K (sq_matrix n K) where
  carrier := {g | ∀ a b, d a - d b ∉ S → g a b = 0}
  add_mem' := fun a b i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ a i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
theorem matrix_vec_mul_filtration (h : g ∈ theta_function_properties_trace_identities_and_valuation_bounds K d S) (h' : y ∈ vector_weight_support K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g *ᵥ y ∈ vector_weight_support K d S'' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => by
    by_cases c : d b ∈ S'
    · rw [h a b fun z => f (sub_add_cancel (d a) _ ▸ k _ z _ c), zero_mul]
    · rw [h' b c, mul_zero]
theorem strong_pred_mul_left (h : g ∈ theta_function_properties_trace_identities_and_valuation_bounds K d S) (h' : g' ∈ theta_function_properties_trace_identities_and_valuation_bounds K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g * g' ∈ theta_function_properties_trace_identities_and_valuation_bounds K d S'' := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases c : d s - d b ∈ S'
    · rw [h a s fun z => f (sub_add_sub_cancel (d a) _ _ ▸ k _ z _ c), zero_mul]
    · rw [h' s b c, mul_zero])
theorem adjugate_maps_filtration (r : jacobian_criterion_structure A d) (h : y ∈ vector_weight_support K d S) : A y ∈ theta_function_properties_trace_identities_and_valuation_bounds K d S := linear_expansion_of_A (A := A) y ▸ sum_mem fun i _ => by
  by_cases c : d i ∈ S
  · exact Submodule.smul_mem _ _ fun a b f => by_contra fun z => f (by rwa [r i a b z, add_sub_cancel_right])
  · rw [h i c, zero_smul]; exact zero_mem _
theorem single_in_vanishing_submodule {b} (h : d b ∈ S) : (Pi.single b 1 : vec_2 n K) ∈ vector_weight_support K d S := fun _ f => Pi.single_eq_of_ne (fun z => f (by rwa [z])) _
theorem negative_degree_matrix_nilpotent (h : g ∈ theta_function_properties_trace_identities_and_valuation_bounds K d (Iio 0)) : IsNilpotent g := by
  have : ∀ k : ℕ, g ^ (k + 1) ∈ theta_function_properties_trace_identities_and_valuation_bounds K d (Iio (-k)) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ]; exact strong_pred_mul_left ih h fun s a t b => by simp only [mem_Iio] at *; omega
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => (d p.2 - d p.1).toNat
  exact ⟨B + 1, Matrix.ext fun a b => this B a b (by have := hB (a, b); simp only [mem_Iio] at *; omega)⟩
theorem single_column_nilpotent (r : jacobian_criterion_structure A d) {j} (h : d j ≠ 0) : IsNilpotent (A (Pi.single j 1)) := h.lt_or_gt.elim (fun c => negative_degree_matrix_nilpotent (adjugate_maps_filtration r (single_in_vanishing_submodule c))) fun c =>
  negative_degree_matrix_nilpotent (d := -d) (adjugate_maps_filtration (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) (single_in_vanishing_submodule (neg_neg_of_pos c)))
theorem unipotent_upper_triangular_zero (h : g - 1 ∈ theta_function_properties_trace_identities_and_valuation_bounds K d (Iio 0)) (a b) (e : d b < d a) : g a b = 0 := by
  have := h a b (by simp only [mem_Iio]; omega)
  rwa [Matrix.sub_apply, one_apply_ne fun z => by simp [z] at e, sub_zero] at this
theorem inverse_bound_explicit (h : ∀ a b, d a < d b → g a b = 0) (e : g * g' = 1) (a b) (f : d a < d b) : g' a b = 0 := by
  haveI := invertibleOfRightInverse _ _ e
  rw [← inv_eq_right_inv e]
  exact blockTriangular_inv_of_blockTriangular (b := -d) (fun a b c => h a b (neg_lt_neg_iff.1 c)) (neg_lt_neg f)
theorem unit_factor_two (r : jacobian_criterion_structure A d) (h : parabolic_automorphism_structure A g) (p : ∀ c, prime_span_is_prime (lift_equiv K fun a => c ≤ d a) g ≠ 0) :
    ∃ Y u', parabolic_automorphism_structure A (g * Y) ∧ g * Y - 1 ∈ theta_function_properties_trace_identities_and_valuation_bounds K d (Iio 0) ∧ g * Y * u' = 1 ∧ ∀ a b, d a < d b → Y a b = 0 := by
  have inv_apply_2 : ∀ c (y : vec_2 n K) a, ((lift_equiv K fun a => c ≤ d a) *ᵥ y) a = if c ≤ d a then y a else 0 := fun c y a => by
    simp [lift_equiv, mulVec_diagonal]
  have inj : ∀ c, ∀ y ∈ vector_weight_support K d (Ici c), g *ᵥ y ∈ vector_weight_support K d (Iio c) → y = 0 := fun c y a b => eq_zero_of_mulVec_eq_zero (p c) (by
    have : (lift_equiv K fun a => c ≤ d a) *ᵥ y = y := funext fun s => by rw [inv_apply_2]; split_ifs with f; exacts [rfl, (a s f).symm]
    rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, one_mulVec, sub_self, add_zero]
    funext s; rw [inv_apply_2]; split_ifs with f; exacts [b s f.not_gt, rfl])
  have surjectivity_alpha : ∀ b, ∃ y ∈ vector_weight_support K d (Ici (d b)), g *ᵥ y - Pi.single b 1 ∈ vector_weight_support K d (Iio (d b)) := fun b => by
    obtain ⟨y, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (p (d b)).isUnit) (Pi.single b 1)
    refine ⟨(lift_equiv K fun a => d b ≤ d a) *ᵥ y, fun a f => (inv_apply_2 _ _ _).trans (if_neg f), fun a f => ?_⟩
    rw [← e, add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.sub_apply, inv_apply_2, inv_apply_2,
      if_pos (not_lt.1 f), if_pos (not_lt.1 f), sub_self, add_zero, sub_self]
  choose y one_le_y_x y2 using surjectivity_alpha
  have c : ∀ b, (g * (of y)ᵀ) *ᵥ Pi.single b 1 = g *ᵥ y b := fun b => by rw [← mulVec_mulVec, mulVec_single_one]; rfl
  have s0 : (of y)ᵀ ∈ theta_function_properties_trace_identities_and_valuation_bounds K d (Ici 0) := fun a b f => one_le_y_x b a fun z => f (mem_Ici.2 (sub_nonneg.2 (mem_Ici.1 z)))
  have s1 : g * (of y)ᵀ - 1 ∈ theta_function_properties_trace_identities_and_valuation_bounds K d (Iio 0) := fun a b f => by
    have := y2 b a fun z => f (mem_Iio.2 (sub_neg.2 (mem_Iio.1 z)))
    rw [← c, ← one_mulVec (Pi.single b (1 : K)), mulVec_mulVec, mul_one, ← sub_mulVec] at this
    simpa using this
  obtain ⟨u', hu⟩ := (negative_degree_matrix_nilpotent s1).isUnit_add_one.exists_right_inv
  refine ⟨_, u', of_commute_condition fun i b => ?_, s1, by rwa [sub_add_cancel] at hu, fun a b f => s0 a b (sub_neg.2 f).not_ge⟩
  have w : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ vector_weight_support K d {d i + d b} := matrix_vec_mul_filtration (adjugate_maps_filtration r (single_in_vanishing_submodule (S := {d i}) rfl)) (single_in_vanishing_submodule (S := {d b}) rfl)
    (by rintro _ rfl _ rfl; rfl)
  have := inj (d i + d b) _ (sub_mem (matrix_vec_mul_filtration s0 w (by rintro s a _ rfl; simpa using a)) (matrix_vec_mul_filtration (adjugate_maps_filtration r (one_le_y_x i)) (one_le_y_x b) fun _ a _ b =>
      mem_Ici.2 (add_le_add (mem_Ici.1 a) (mem_Ici.1 b)))) (by
    convert sub_mem (matrix_vec_mul_filtration s1 w (S'' := Iio (d i + d b)) (by rintro s a _ rfl; simpa using a)) (add_mem (add_mem
      (matrix_vec_mul_filtration (adjugate_maps_filtration r (y2 i)) (y2 b) fun _ a _ b => mem_Iio.2 (add_lt_add (mem_Iio.1 a) (mem_Iio.1 b))) (matrix_vec_mul_filtration (adjugate_maps_filtration r (y2 i)) (single_in_vanishing_submodule (S := {d b}) rfl)
        (by rintro s a _ rfl; simpa using a))) (matrix_vec_mul_filtration (adjugate_maps_filtration r (single_in_vanishing_submodule (S := {d i}) rfl)) (y2 b) (by rintro _ rfl s a; simpa using a))) using 1
    simp only [mulVec_sub, h.commutator_x, sub_mulVec, map_sub, one_mulVec, ← mulVec_mulVec]
    abel)
  rw [c, c, ← h.commutator_x, ← mulVec_mulVec, sub_eq_zero.1 this]
variable (A d) in
structure big_bruhat_decomposition_data (g u u' m v v' : sq_matrix n K) : Prop where
  hu : parabolic_automorphism_structure A u ∧ u - 1 ∈ theta_function_properties_trace_identities_and_valuation_bounds K d (Iio 0) ∧ u * u' = 1
  boolean_component_weight : parabolic_automorphism_structure A v ∧ v - 1 ∈ theta_function_properties_trace_identities_and_valuation_bounds K (-d) (Iio 0) ∧ v * v' = 1
  hm : ∀ a b, d a ≠ d b → m a b = 0
  eq : g = u * m * v'
theorem div_nat_map (r : jacobian_criterion_structure A d) (h : parabolic_automorphism_structure A g) (e : g * g' = 1) (p : ∀ c, prime_span_is_prime (lift_equiv K fun a => c ≤ d a) g ≠ 0) : ∃ u u' m v v', big_bruhat_decomposition_data A d g u u' m v v' := by
  obtain ⟨Y, u', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := unit_factor_two r h p
  have e1 : u' * g * Y = 1 := by rw [mul_assoc, mul_eq_one_comm.1 a3]
  have e2 := mul_eq_one_comm.1 e1
  obtain ⟨m, v', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := unit_factor_two (d := -d) (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add])
    (((a1.action_preserves_membership a3).mul h).action_preserves_membership e1) fun c => left_ne_zero_of_mul (by
      rw [← det_pgpg_one_minus_p_mul indicator_diagonal_idempotent (Or.inl (indicator_diagonal_left_absorb fun a b s t => a_le_t_minus_invR_times_J_with_Q a b (by simp only [Pi.neg_apply] at s t; omega))), e2, det_pgpg_one_minus_p_one indicator_diagonal_idempotent]
      exact one_ne_zero)
  refine ⟨_, u', m, _, v', ⟨a1, a2, a3⟩, ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩, fun a b f => f.lt_or_gt.elim (fun c => ?_) fun c => block_matrix_assembly a b (neg_lt_neg c),
    by rw [mul_assoc g, mul_assoc g, card_le_two_pow_T, mul_one]⟩
  rw [← one_mul m, ← e1, mul_assoc]
  exact strong_pred_mul_left (d := d) (S := Ici 0) (S' := Ici 0) (S'' := Ici 0) (fun a b f => inverse_bound_explicit a_le_t_minus_invR_times_J_with_Q e2 a b (sub_neg.1 (not_le.1 f)))
    (fun a b f => unipotent_upper_triangular_zero k_leq_R_bound a b (neg_lt_neg (sub_neg.1 (not_le.1 f)))) (fun _ a _ b => mem_Ici.2 (add_nonneg (mem_Ici.1 a) (mem_Ici.1 b)))
      a b (sub_neg.2 c).not_ge
end

variable {K : Type} [NormedField K] [CharZero K] {A : analytic_continuation_data n K} {d : Fin n → ℤ} {ι : Type} {u u' : ι → sq_matrix n K} {h : vec_2 n K}
theorem alternating_form_structure.unit_inverse_preserves_property (l : alternating_form_structure A) (a : ∀ i, parabolic_automorphism_structure A (u i)) (e : ∀ i, u i * u' i = 1) (b : measurable_bounded_measurable_bounded_integrals u) : measurable_bounded_measurable_bounded_integrals u' := by
  convert (measurable_bounded_measurable_bounded_integrals.const (isomorphism_data_affine_map_intertwining A)⁻¹).mul ((measurable_bounded_measurable_bounded_integrals.const (isomorphism_data_affine_map_intertwining A)).mul b).transpose_2 using 2 with i
  rw [← nonsing_inv_mul_cancel_left _ (u' i) l.lift_mul_invariance]
  congr 1
  ext s t
  have := (a i).transpose_2 (e i) (Pi.single t 1) (Pi.single s 1)
  rw [← trace_form_component, ← trace_form_component, mulVec_mulVec, mulVec_mulVec] at this
  simpa using this.symm
theorem alternating_form_structure.property_C_monotone (l : alternating_form_structure A) (hh : A h = mk_derivative_from_leibniz K d) (a : ∀ i, parabolic_automorphism_structure A (u i) ∧ u i - 1 ∈ theta_function_properties_trace_identities_and_valuation_bounds K d (Iio 0) ∧ u i * u' i = 1)
    (b : ∀ j, d j ≠ 0 → (fun i => (mk_derivative_from_leibniz K d * A (u' i *ᵥ Pi.single j 1)).trace) ∈ class_preserves_equivalence K ι) : measurable_bounded_measurable_bounded_integrals u := by
  have r := l.height_data_distance hh
  have h0 : h ∈ vector_weight_support K d {0} := fun s f => by
    have := congrFun (l.alt h h) s
    rw [hh, Pi.neg_apply, mk_derivative_from_leibniz, mulVec_diagonal, self_eq_neg] at this
    exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 f)
  have one_le_y_x : ∀ i, A ((u i - 1) *ᵥ h) ∈ theta_function_properties_trace_identities_and_valuation_bounds K d (Iio 0) := fun i => adjugate_maps_filtration r (matrix_vec_mul_filtration (a i).2.1 h0 (by rintro s p _ rfl; simpa using p))
  have y2 : ∀ j, (fun i => (isomorphism_data_affine_map_intertwining A *ᵥ (u i - 1) *ᵥ h) j) ∈ class_preserves_equivalence K ι := fun j => by
    by_cases c : d j = 0
    · convert zero_mem (class_preserves_equivalence K ι) using 1
      funext i
      exact (trace_form_component _ _).trans (Finset.sum_eq_zero fun s _ => strong_pred_mul_left (S'' := Iio 0) (adjugate_maps_filtration r (single_in_vanishing_submodule (S := {0}) c)) (one_le_y_x i)
        (by rintro _ rfl s p; simpa using p) s s (by simp))
    · convert sub_mem (b j c) (constant_function_is_bounded_eigenspace_valuation_conjugation ((isomorphism_data_affine_map_intertwining A *ᵥ h) j)) using 1
      funext i
      rw [sub_mulVec, one_mulVec, mulVec_sub, Pi.sub_apply, trace_form_component, (a i).1.transpose_2 (a i).2.2, hh]; rfl
  have h_zero_set_cover : measurable_bounded_measurable_bounded_integrals fun i => A ((u i - 1) *ᵥ h) := fun s t => by
    convert monomial_power_basis_sum_decomposition Finset.univ fun k _ => product_closed_in_function_space (monomial_power_basis_sum_decomposition Finset.univ fun j _ => product_closed_in_function_space (constant_function_is_bounded_eigenspace_valuation_conjugation ((isomorphism_data_affine_map_intertwining A)⁻¹ k j)) (y2 j))
      (constant_function_is_bounded_eigenspace_valuation_conjugation (A (Pi.single k 1) s t)) using 2 with i
    beta_reduce
    rw [linear_expansion_of_A, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => congrArg (· * A (Pi.single k 1) s t) ?_
    generalize (u i - 1) *ᵥ h = w
    conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ l.lift_mul_invariance, ← mulVec_mulVec]
    rfl
  intro s t
  by_contra f
  obtain ⟨s, p, q⟩ := exists_max_image {s | (fun i => u i s t) ∉ class_preserves_equivalence K ι} d (toFinite _) ⟨s, f⟩
  refine p ?_
  by_cases c : d s < d t
  · have z : (d t - d s : K) ≠ 0 := by exact_mod_cast sub_ne_zero.2 c.ne'
    convert product_closed_in_function_space (monomial_power_basis_sum_decomposition Finset.univ (f := fun k i => A ((u i - 1) *ᵥ h) s k * u i k t) fun k _ => ?_) (constant_function_is_bounded_eigenspace_valuation_conjugation (d t - d s : K)⁻¹)
      using 2 with i
    · rw [← Matrix.mul_apply, sub_mulVec, one_mulVec, map_sub, sub_mul, ← (a i).1, hh, mk_derivative_from_leibniz, Matrix.sub_apply, mul_diagonal, diagonal_mul]
      field_simp
    by_cases e : d s < d k
    · exact product_closed_in_function_space (h_zero_set_cover s k) (by_contra fun z => e.not_ge (q k z))
    · convert zero_mem (class_preserves_equivalence K ι) using 1
      funext i
      exact mul_eq_zero_of_left (one_le_y_x i s k fun z => e (sub_neg.1 (mem_Iio.1 z))) _
  · convert constant_function_is_bounded_eigenspace_valuation_conjugation ((1 : sq_matrix n K) s t) using 2 with i
    exact sub_eq_zero.1 ((a i).2.1 s t fun z => c (sub_neg.1 (mem_Iio.1 z)))
theorem alternating_form_structure.tower_one_lower_bound (l : alternating_form_structure A) (hh : A h = mk_derivative_from_leibniz K d) (G : Subgroup (sq_matrix n K)ˣ) (g1 : ∀ g ∈ G, parabolic_automorphism_structure A g.1)
    (g2 : ∀ j, d j ≠ 0 → ∀ s : K, ∃ g ∈ G, g.1 = exp (A (s • Pi.single j 1))) : ∃ (p : G → G × G) (u u' m v v' : G → sq_matrix n K),
      (range p).Finite ∧ measurable_bounded_measurable_bounded_integrals u ∧ measurable_bounded_measurable_bounded_integrals v ∧ ∀ g, big_bruhat_decomposition_data A d ((p g).1 * g * (p g).2).1.1 (u g) (u' g) (m g) (v g) (v' g) := by
  have r := l.height_data_distance hh
  obtain ⟨B, hB⟩ := Finite.exists_le fun a => |d a|
  obtain ⟨s, p, s1, p1, p2, two_pow_le_ack_three⟩ := affine_set (mul_triple_in_range (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) (fun q : G × G => q.1.1.1) (fun q => q.2.1.1)
    fun g : G => g.1.1) fun y => ⟨(1, y⁻¹), by simp [triangular_det_product_one]⟩
  choose u u' m v v' c using fun g : G => div_nat_map r (g1 _ ((p g).1 * g * (p g).2).2) (Units.mul_inv _) fun c => by
    convert Finset.prod_ne_zero_iff.1 (p2 g) (max (-|B|) (min c (|B| + 1))) (Finset.mem_Icc.2 (by have := abs_nonneg B; omega)) using 4 with a
    have := abs_le.1 ((hB a).trans (le_abs_self B))
    omega
  have key : ∀ {w w' : G → sq_matrix n K} j, d j ≠ 0 → (∀ g, parabolic_automorphism_structure A (w g) ∧ w g * w' g = 1) → (∀ t : K, ∃ F : G × G → G × G, ∀ g,
      bounded_valuation_data d (Finset.Icc (-|B|) (|B| + 1)) ((F (p g)).1.1.1 * g.1.1 * (F (p g)).2.1.1) = bounded_valuation_data d (Finset.Icc (-|B|) (|B| + 1))
        (exp (A (w' g *ᵥ t • Pi.single j 1))) * bounded_valuation_data d (Finset.Icc (-|B|) (|B| + 1)) ((p g).1 * g * (p g).2).1.1) →
      (fun g => (mk_derivative_from_leibniz K d * A (w' g *ᵥ Pi.single j 1)).trace) ∈ class_preserves_equivalence K G := fun {w w'} j e a b => by
    obtain ⟨N, z⟩ := single_column_nilpotent r e
    have z' := fun g => ((a g).1.action_preserves_membership (a g).2).multiplicative_map_preserves_nilpotent (mul_eq_one_comm.1 (a g).2) z
    convert sc_bound_coefficient (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) z' fun t => ?_ using 2 with g
    · refine (add_eq_left.2 (mul_eq_zero_of_right ((|B| + 1 : ℤ) : K) (isNilpotent_trace_of_isNilpotent ⟨N, z' g⟩).eq_zero)).symm.trans ?_
      rw [Finset.sum_comm, trace, trace, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := abs_le.1 ((hB a).trans (le_abs_self B))
      rw [← Finset.sum_filter, Finset.sum_const, show (Finset.Icc (-|B|) (|B| + 1)).filter (· ≤ d a) = Finset.Icc (-|B|) (d a) from
        Finset.ext fun c => by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Int.card_Icc, nsmul_eq_mul, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega), diag_apply, diag_apply, mk_derivative_from_leibniz, diagonal_mul]
      push_cast; ring
    obtain ⟨F, f⟩ := b t
    convert bounded_composition_with_map s1 p1 fun q _ => two_pow_le_ack_three (F q) using 2 with g
    rw [← map_smul, ← mulVec_smul]
    exact eq_div_of_mul_eq (p2 g) (f g).symm
  have coordinate_cell : ∀ {j}, d j ≠ 0 → ∀ t : K, IsNilpotent (A (t • Pi.single j 1)) := fun e t => by rw [map_smul]; exact (single_column_nilpotent r e).smul t
  have coprime_integer_valuation_unit : ∀ g a b, d a < d b → v' g a b = 0 := fun g => inverse_bound_explicit (fun a b f => unipotent_upper_triangular_zero (c g).boolean_component_weight.2.1 a b (neg_lt_neg f)) (c g).boolean_component_weight.2.2
  have ul := fun g => unipotent_upper_triangular_zero (c g).hu.2.1
  have weight_div_mul_left : ∀ g a b, d b < d a → m g a b = 0 := fun g a b f => (c g).hm a b f.ne'
  have mu : ∀ g a b, d a < d b → m g a b = 0 := fun g a b f => (c g).hm a b f.ne
  refine ⟨p, u, u', m, v, v', s1.subset (range_subset_iff.2 p1), l.property_C_monotone hh (fun g => (c g).hu) fun j e => key j e
    (fun g => ⟨(c g).hu.1, (c g).hu.2.2⟩) fun t => ?_, l.property_C_monotone (h := -h) (by rw [map_neg, hh, diagonal_neg_2]) (fun g => (c g).boolean_component_weight) fun j e => ?_, c⟩
  · obtain ⟨x, x1, c0_prime_bound⟩ := g2 j e t
    refine ⟨fun q => (⟨x, x1⟩ * q.1, q.2), fun g => ?_⟩
    have := ((c g).hu.1.action_preserves_membership (c g).hu.2.2).cexp (mul_eq_one_comm.1 (c g).hu.2.2) (coordinate_cell e t)
    rw [show ((⟨x, x1⟩ * (p g).1 : G).1.1 * g.1.1 * (p g).2.1.1) = x.1 * ((p g).1 * g * (p g).2).1.1 by simp [mul_assoc], (c g).eq, c0_prime_bound,
      ← one_mul (exp _), ← (c g).hu.2.2, mul_assoc (u g) (u' g), this, ← mul_assoc, ← mul_assoc, mul_assoc (u g), mul_assoc _ (u' g),
      mul_eq_one_comm.1 (c g).hu.2.2, mul_one, triangular_det_product_mul (Or.inr (coprime_integer_valuation_unit g)), triangular_det_product_mul (Or.inr (mu g)), triangular_det_product_mul (Or.inl (ul g)),
      triangular_det_product_mul (Or.inr (coprime_integer_valuation_unit g)), triangular_det_product_mul (Or.inr (mu g))]
    ring
  have e : d j ≠ 0 := neg_ne_zero.1 e
  convert neg_mem (key j e (fun g => ⟨(c g).boolean_component_weight.1, (c g).boolean_component_weight.2.2⟩) fun t => ?_) using 2 with g
  · rw [diagonal_neg_2, neg_mul, trace_neg]; rfl
  obtain ⟨x, x1, c0_prime_bound⟩ := g2 j e t
  refine ⟨fun q => (q.1, q.2 * ⟨x, x1⟩), fun g => ?_⟩
  have := ((c g).boolean_component_weight.1.action_preserves_membership (c g).boolean_component_weight.2.2).cexp (mul_eq_one_comm.1 (c g).boolean_component_weight.2.2) (coordinate_cell e t)
  rw [show ((p g).1.1.1 * g.1.1 * ((p g).2 * ⟨x, x1⟩ : G).1.1) = ((p g).1 * g * (p g).2).1.1 * x.1 by simp [mul_assoc], (c g).eq, c0_prime_bound,
    mul_assoc _ (v' g), this, mul_assoc, mul_assoc, triangular_det_product_mul (Or.inl (ul g)), triangular_det_product_mul (Or.inl (weight_div_mul_left g)), triangular_det_product_mul (Or.inr (coprime_integer_valuation_unit g)),
    triangular_det_product_mul (Or.inl (ul g)), triangular_det_product_mul (Or.inl (weight_div_mul_left g))]
  ring

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.filtration_structure_filtration_weight_decomposition
