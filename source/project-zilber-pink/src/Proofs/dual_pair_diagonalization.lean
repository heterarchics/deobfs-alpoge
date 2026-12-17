import Proofs.eigenvalue_trace_bounds
import Proofs.intertwining_definiteness
import Proofs.matrix_rat_cast_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms Polynomial
open Lie (commutator_x)
open scoped ComplexOrder
def sc_reaches_class (c c' : ℕ) (t : ℂ) : Prop := ∃ a : ℕ, a ≤ c' ∧ c * t = a
theorem scale_bounded_rational_multiple {c c' d e : ℕ} {t : ℂ} (h : sc_reaches_class c c' (t * d)) (d0 : 0 < d) (d1 : d ≤ e) : sc_reaches_class (c * e.factorial) (c' * e.factorial) t := by
  obtain ⟨a, a1, a2⟩ := h
  obtain ⟨j, k⟩ := Nat.dvd_factorial d0 d1
  exact ⟨a * j, Nat.mul_le_mul a1 (k ▸ Nat.le_mul_of_pos_left j d0), by rw [k]; push_cast; linear_combination j * a2⟩
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c c' : ℕ}
theorem trace_is_bounded_rational_multiple {s : Matrix ι ι ℂ} (h : ∀ (t : ℂ) v, v ≠ 0 → s *ᵥ v = t • v → sc_reaches_class c c' t) (c0 : 0 < c) :
    sc_reaches_class c (Fintype.card ι * c') s.trace := by
  have k : ∀ (t : ℂ) v, v ≠ 0 → ((c : ℂ) • s) *ᵥ v = t • v → ∃ a : ℕ, a ≤ c' ∧ (a : ℂ) = t := fun t v v0 e => by
    have f_i_nonzero : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    obtain ⟨l, rfl⟩ : ∃ l, t = c * l := ⟨_, (mul_inv_cancel_left₀ f_i_nonzero t).symm⟩
    rw [smul_mulVec, mul_smul] at e
    exact (h l v v0 (smul_right_injective _ f_i_nonzero e)).imp fun a b => ⟨b.1, b.2.symm⟩
  obtain ⟨a, e⟩ := trace_in_subring (Nat.castRingHom ℂ).rangeS.toAddSubmonoid fun t v a b => (k t v a b).imp fun _ c => c.2
  have := iterate_subset_prev (r := c') fun t v a b => by obtain ⟨a', b', rfl⟩ := k t v a b; simpa using b'
  replace e : (a : ℂ) = _ := e
  rw [← e, Complex.norm_natCast] at this
  exact ⟨a, by exact_mod_cast this, by rw [e, trace_smul, smul_eq_mul]⟩
theorem inverse_p_less_than_one {x : Matrix ι ι ℚ} (h : ∀ (t : ℂ) v, v ≠ 0 → mod_p_map ℂ x *ᵥ v = t • v → sc_reaches_class c c' t) (c0 : 0 < c)
    (n : ∀ w : Matrix ι ι ℚ, x * (x * w) = 0 → x * w = 0) (Γ : Subring ℚ) (m : x ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ c' → (a : ℚ)⁻¹ ∈ Γ) : ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ x * (1 - y * x) = 0 := by
  let S : Submonoid ℚ[X] :=
    { carrier := {p | ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ aeval x p = 1 - y * x}
      one_mem' := ⟨0, zero_mem _, zero_mem _, by simp⟩
      mul_mem' := fun ⟨y, a, b, e⟩ ⟨y', a', b', e'⟩ => ⟨y + y' - y * x * y', sub_mem (add_mem a a') (mul_mem (mul_mem a m) a'),
        sub_mem (add_mem b b') (mul_mem (mul_mem b (Algebra.self_mem_adjoin_singleton _ _)) b'), by
          rw [map_mul, e, e']; noncomm_ring⟩ }
  obtain ⟨p, p1, p2⟩ : ∃ p ∈ S, ∀ t, sc_reaches_class c c' t → aeval t (X * p) = 0 := by
    refine ⟨∏ a ∈ Finset.range (c' + 1), (1 - C ((c : ℚ) * (a : ℚ)⁻¹) * X), S.prod_mem fun a k =>
      ⟨algebraMap ℚ _ ((c : ℚ) * (a : ℚ)⁻¹), fun i j => ?_, algebraMap_mem _ _, by rw [map_sub, map_mul, aeval_C, aeval_X, map_one]⟩,
      fun t ⟨a, a1, a2⟩ => ?_⟩
    · rw [algebraMap_matrix_apply]; split_ifs
      exacts [Γ.mul_mem (natCast_mem Γ c) (u a (Nat.le_of_lt_succ (Finset.mem_range.1 k))), zero_mem _]
    rw [map_mul, aeval_X, map_prod]
    by_cases z : t = 0
    · rw [z, zero_mul]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le a1)) ?_)
    have : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_one, map_inv₀, map_natCast, ← a2]; field_simp; ring
  obtain ⟨y, a, b, e⟩ := S.pow_mem p1 (Fintype.card ι)
  refine ⟨y, a, b, ?_⟩
  have := aeval_pow_card_eq_zero (X := mod_p_map ℂ x) (p := (X * p).map (algebraMap ℚ ℂ)) fun t v v0 k => by rw [eval_map_algebraMap, p2 t (h t v v0 k)]
  rw [← Polynomial.map_pow, aeval_map_algebraMap] at this
  replace this := (map_eq_zero_iff _ (Matrix.map_injective (algebraMap ℚ ℂ).injective)).1
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix x _).symm.trans this)
  rw [mul_pow, map_mul, e, aeval_X_pow] at this
  generalize 1 - y * x = w, Fintype.card ι = k at this
  induction k generalizing w with
  | zero => rw [pow_zero, one_mul] at this; rw [this, mul_zero]
  | succ k ih => exact n w (ih _ (by rw [← mul_assoc, ← pow_succ, this]))
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n}
structure frobenius_good_structure (U : nat_le_mul_class D.n) {κ : Type} [Fintype κ] (x x' : κ → vec_2 D.n ℂ) : Prop where
  m : ∀ j, x j ∈ cons_bit U ∧ x' j ∈ cons_bit U
  e : ∀ a ∈ cons_bit U, ∑ j, (a ⬝ᵥ transpose_relation D.L ℂ *ᵥ x' j) • x j = a ∧ ∑ j, (a ⬝ᵥ transpose_relation D.L ℂ *ᵥ x j) • x' j = a
theorem frobenius_good_structure.swap_flag {κ κ' N : Type} [Fintype κ] [Fintype κ'] [AddCommGroup N] [Module ℂ N] {x x' : κ → vec_2 D.n ℂ} {u u' : κ' → vec_2 D.n ℂ}
    (f : frobenius_good_structure U x x') (g : frobenius_good_structure U u u') (φ : vec_2 D.n ℂ →ₗ[ℂ] vec_2 D.n ℂ →ₗ[ℂ] N) {A B : vec_2 D.n ℂ → vec_2 D.n ℂ}
    (h : ∀ a ∈ cons_bit U, A a ∈ cons_bit U ∧ B a ∈ cons_bit U) (k : ∀ a b, A a ⬝ᵥ transpose_relation D.L ℂ *ᵥ b = B b ⬝ᵥ transpose_relation D.L ℂ *ᵥ a) :
    ∑ j, φ (A (x j)) (x' j) = ∑ j, φ (u j) (B (u' j)) := by
  have h1 : ∀ j, φ (A (x j)) (x' j) = ∑ l, (A (x j) ⬝ᵥ transpose_relation D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun j => by
    conv_lhs => rw [← (g.e _ (h _ (f.m j).1).1).1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∀ l, φ (u l) (B (u' l)) = ∑ j, (A (x j) ⬝ᵥ transpose_relation D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun l => by
    conv_lhs => rw [← (f.e _ (h _ (g.m l).2).2).2]
    simp only [map_sum, map_smul, k]
  simp only [h1, h2]; exact Finset.sum_comm
theorem atom_c_in_tight_set (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.stewart_theorem_identity U y) {W : Submodule ℂ (vec_2 D.n ℂ)}
    (w : Lie.Sub D.L W) (s : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ W, τ ∘ x ∈ W) (p : ∀ x ∈ real_span_lie U ⊓ D.pp y, unit_conjugate x ∈ W) : cons_bit U ≤ W := by
  obtain ⟨U', u⟩ : ∃ U' : nat_le_mul_class D.n, ∀ x, x ∈ U' ↔ unit_conjugate (int_to_rat_coe x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [cast_hom_composition]; rfl⟩
  have d : W ≤ cons_bit U' := hensel_lemma_style fx s fun q a => by rw [← cast_hom_composition] at a ⊢; exact maps_into.2 (coe_mem_real_span ((u q).2 a))
  refine span_le_iff fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => maps_into.1 (d (p x a))) a)
  rw [← ad_real_mulVec_coe, adjoint_action_complex_compat]; exact w _ ((u x).1 a) _ ((u z).1 b)
def real_to_complex_linear_map_simultaneous_diagonalization_lie (n : ℕ) : vec_2 n ℝ →ₗ[ℝ] vec_2 n ℂ := ofRealAm.toLinearMap.compLeft _
theorem linear_map_range_in_submodule (d : D.shift_deriv U = U) {M : Type} [AddCommGroup M] [Module ℂ M] (f : vec_2 D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M}
    (h : ∀ x ∈ cons_bit U, ∀ z ∈ cons_bit U, f (commutator_x D.L ℂ x z) ∈ W) : ∀ x ∈ cons_bit U, f x ∈ W := fun _ a =>
  span_le_iff (W := W.comap f) (fun x b => derived_set_subset_original d (real_to_complex_linear_map_simultaneous_diagonalization_lie _) (W := W.comap f)
    (fun x b z c => (congrArg (f · ∈ W) (adjoint_action_complex_compat x z)).mpr (h _ (maps_into.2 b) _ (maps_into.2 c))) _ (coe_mem_real_span b)) a
theorem hermitian_form_extension (t : D.compatible_tau_lie U y) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (R : vec_2 D.n ℂ →ₗ[ℂ] Matrix ι κ ℂ)
    (R' : vec_2 D.n ℂ →ₗ[ℂ] Matrix κ ι ℂ) {H : Matrix ι ι ℂ}
    (h : ∀ x ∈ real_span_lie U, (R (unit_conjugate x))ᴴ * H = R' (unit_conjugate (left_mult_conjugation D.L y *ᵥ x))) : ∀ x ∈ cons_bit U, ∃ z ∈ cons_bit U, (R x)ᴴ * H = R' z := fun x b => by
  induction b using Submodule.span_induction with
  | mem _ b => obtain ⟨x, b, rfl⟩ := b; exact ⟨_, maps_into.2 (ad_L_preserves_subspace t _ (coe_mem_real_span b)), h _ (coe_mem_real_span b)⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨Y, p, p'⟩ := p
    obtain ⟨Z, q, q'⟩ := q
    exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, Matrix.add_mul, p', q', map_add]⟩
  | smul c _ _ p =>
    obtain ⟨Y, p, p'⟩ := p
    exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, Matrix.smul_mul, p', map_smul]⟩
theorem adjoint_negation_identity (h : y ∈ D.X) (x : vec_2 D.n ℝ) : (ad D.L ℝ x)ᵀ * D.real_quadratic_operator y = -(D.real_quadratic_operator y * ad D.L ℝ (left_mult_conjugation D.L y *ᵥ x)) := by
  have h_zero_set_cover := (pt_maps_omega_to_X h).1
  change _ * -(_ * left_mult_conjugation D.L y) = -(-(_ * left_mult_conjugation D.L y) * _)
  rw [mul_neg, ← mul_assoc, ad_transpose_anti_commute, neg_mul, neg_mul, mul_assoc, mul_assoc, left_mult_matrix_is_invertible h_zero_set_cover, mulVec_mulVec, left_mult_involution h_zero_set_cover, one_mulVec]
section
variable (t : D.compatible_tau_lie U y) (d : D.shift_deriv U = U) {κ : Type} [Fintype κ] {x x' : κ → vec_2 D.n ℂ} (f : frobenius_good_structure U x x')
include f
theorem frobenius_good_structure.Q_to_B {a b : vec_2 D.n ℂ} (m : a ∈ cons_bit U) (m' : b ∈ cons_bit U) (h : ∀ z ∈ cons_bit U, a ⬝ᵥ transpose_relation D.L ℂ *ᵥ z = b ⬝ᵥ transpose_relation D.L ℂ *ᵥ z) :
    a = b := by
  rw [← (f.e a m).1, ← (f.e b m').1]; simp only [(f.e b m').1, h _ (f.m _).2]
include t d
theorem abelian_ideal_trivial_integer_matrix_properties {I : Set (vec_2 D.n ℂ)} (i_two_ge_one : I ⊆ cons_bit U) (inv_gamma_mul_eq_one : ∀ z ∈ cons_bit U, ∀ a ∈ I, ad D.L ℂ z *ᵥ a ∈ I)
    (iterate_three_eq_compose : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0) {a : vec_2 D.n ℂ} (m : a ∈ I) : a = 0 := by
  have p := posdef_preserved_by_transform (pt_maps_omega_to_X t.1).2
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := hermitian_form_extension t (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) (-LinearMap.mulLeft ℂ (real_to_complex_matrix_algebra_map_integer_matrix_properties (D.real_quadratic_operator y)) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) (H := real_to_complex_matrix_algebra_map_integer_matrix_properties (D.real_quadratic_operator y)) (fun x _ => by
    change (ad D.L ℂ _)ᴴ * _ = -(_ * ad D.L ℂ _)
    rw [ad_complex_lifts_real, ad_complex_lifts_real]
    exact (congrArg (· * _) (hermitian_conjugate_equals_conjugate_transpose (ad D.L ℝ x))).trans (by rw [← map_mul, adjoint_negation_identity t.1, map_neg, map_mul]; rfl)) a (i_two_ge_one m)
  change (ad D.L ℂ a)ᴴ * _ = -(_ * ad D.L ℂ b) at k_leq_R_bound
  change (real_to_complex_matrix_algebra_map_integer_matrix_properties (D.real_quadratic_operator y)).PosDef at p
  generalize real_to_complex_matrix_algebra_map_integer_matrix_properties (D.real_quadratic_operator y) = H at p k_leq_R_bound
  have k : ∀ {A B : sq_matrix D.n ℂ} {u}, Aᴴ * H = -(H * B) → B *ᵥ A *ᵥ u = 0 → A *ᵥ u = 0 := fun e z => by_contra fun n =>
    (p.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e, neg_mulVec, ← mulVec_mulVec, z]; simp)
  have card_le_two_pow_T : (ad D.L ℂ b)ᴴ * H = -(H * ad D.L ℂ a) := by
    simpa [p.1.eq, neg_eq_iff_eq_neg] using (congrArg conjTranspose k_leq_R_bound).symm
  refine f.Q_to_B (i_two_ge_one m) (zero_mem _) fun z c => ?_
  rw [zero_dotProduct]
  refine linear_map_range_in_submodule d ((dotProductBilin ℂ ℂ a) ∘ₗ (transpose_relation D.L ℂ).mulVecLin) (W := ⊥) (fun z c w _ => ?_) z c
  have : ad D.L ℂ a *ᵥ z = 0 := k k_leq_R_bound (k card_le_two_pow_T (by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie a z, mulVec_neg, mulVec_neg, iterate_three_eq_compose a m _ (inv_gamma_mul_eq_one b bound_iterated _ (inv_gamma_mul_eq_one z c a m)), neg_zero]))
  change a ⬝ᵥ transpose_relation D.L ℂ *ᵥ ad D.L ℂ z *ᵥ w = 0
  rw [← neg_eq_zero, ← ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, this]; simp
end
variable (U) in
def local_chart_structure_nonvanishing_interpolation : Subalgebra ℂ (sq_matrix D.n ℂ) where
  carrier := {s | ∀ x ∈ cons_bit U, s *ᵥ x ∈ cons_bit U ∧ ∀ z ∈ cons_bit U, s *ᵥ ad D.L ℂ z *ᵥ x = ad D.L ℂ z *ᵥ s *ᵥ x}
  mul_mem' a b x m := by
    simp only [← mulVec_mulVec]; exact ⟨(a _ (b x m).1).1, fun z c => by rw [(b x m).2 z c, (a _ (b x m).1).2 z c]⟩
  add_mem' a b x m := by
    simp only [add_mulVec, mulVec_add]; exact ⟨add_mem (a x m).1 (b x m).1, fun z c => by rw [(b x m).2 z c, (a x m).2 z c]⟩
  algebraMap_mem' c x m := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, mulVec_smul]
    exact ⟨Submodule.smul_mem _ _ m, fun _ _ => trivial⟩
theorem stabilizer_adjoint_commute {s : sq_matrix D.n ℂ} (h : s ∈ local_chart_structure_nonvanishing_interpolation U) {x z : vec_2 D.n ℂ} (a : x ∈ cons_bit U) (b : z ∈ cons_bit U) :
    ad D.L ℂ (s *ᵥ x) *ᵥ z = s *ᵥ ad D.L ℂ x *ᵥ z := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← (h x a).2 z b, ad_antisymmetric_simultaneous_diagonalization_lie x, mulVec_neg]
def c_n_le_D_n (n : ℕ) := n ^ 5 * n.factorial ^ 2

variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.stewart_theorem_identity U y) (d : D.shift_deriv U = U) {a : vec_2 D.n ℝ}
  (a1 : a ∈ real_span_lie U) (a2 : ∀ x ∈ real_span_lie U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {x x' : κ → vec_2 D.n ℂ} (f : frobenius_good_structure U x x') {R : vec_2 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
  (r : ∀ x ∈ cons_bit U, ∀ z ∈ cons_bit U, R (commutator_x D.L ℂ x z) = R x * R z - R z * R x)
include d t r in
theorem trace_nilpotency_bound {ν : vec_2 D.n ℂ} (m : ν ∈ cons_bit U) (h : ∀ x ∈ cons_bit U, commutator_x D.L ℂ ν (commutator_x D.L ℂ ν (commutator_x D.L ℂ ν x)) = commutator_x D.L ℂ ν x) :
    ∃ k : ℕ, k ≤ c_n_le_D_n (Fintype.card ι) ∧ (Fintype.card ι).factorial ^ 2 * (R ν * R ν).trace = k ∧
      (k = 0 → ∀ (l : ℂ) v, v ≠ 0 → R ν *ᵥ v = l • v → l = 0) := by
  have s := lie_sub_of_sub t.1.2.1 ν m
  refine trace_of_square_bounded_integer (𝒴 := R '' cons_bit U) (linear_map_range_in_submodule d R (fun x b z c => Submodule.subset_span ?_) ν m) ?_
  · exact ⟨_, ⟨x, b, rfl⟩, _, ⟨z, c, rfl⟩, (r x b z c).symm⟩
  · rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
    rw [← r ν m x b, ← r ν m _ (s x b), ← r ν m _ (s _ (s x b)), h x b]
include fx t a1 a2 in
theorem nonunit_iff_valuation_lt_one {e : sq_matrix D.n ℂ} (e1 : e ∈ local_chart_structure_nonvanishing_interpolation U) (e2 : e * e = e) {v : vec_2 D.n ℂ} (v1 : v ∈ cons_bit U) (v0 : e *ᵥ v ≠ 0) :
    ∃ ν ∈ cons_bit U, e *ᵥ ν = ν ∧ (∀ x ∈ cons_bit U, commutator_x D.L ℂ ν (commutator_x D.L ℂ ν (commutator_x D.L ℂ ν x)) = commutator_x D.L ℂ ν x) ∧
      ∃ x ∈ cons_bit U, commutator_x D.L ℂ ν x ≠ 0 := by
  have s := lie_sub_of_sub t.1.2.1
  have action_preserves_C := Submodule.smul_mem _ I (maps_into.2 a1)
  have a3 : ∀ z ∈ cons_bit U, commutator_x D.L ℂ (I • unit_conjugate a) z = I • D.embed_right_real y *ᵥ z := fun z b => by
    rw [commutator_x, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]
    exact congrArg _ (span_le_iff (W := LinearMap.eqLocus (ad D.L ℂ (unit_conjugate a)).mulVecLin (D.embed_right_real y).mulVecLin)
      (fun x b => (adjoint_action_complex_compat _ _).symm.trans ((congrArg unit_conjugate (a2 _ (coe_mem_real_span b))).trans (adjoint_action_complex_compat _ _))) b)
  have abs_le_one_cases : ∀ x ∈ cons_bit U, commutator_x D.L ℂ (I • unit_conjugate a) (commutator_x D.L ℂ (I • unit_conjugate a) (commutator_x D.L ℂ (I • unit_conjugate a) x)) = commutator_x D.L ℂ (I • unit_conjugate a) x := fun x b => by
    rw [a3 _ (s _ action_preserves_C _ (s _ action_preserves_C x b)), a3 _ (s _ action_preserves_C x b), a3 x b, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_mulVec,
      mulVec_mulVec, ← pow_three', data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_left_cubed_is_neg_self (pt_maps_omega_to_X t.1.1), neg_mulVec]
    match_scalars; linear_combination -I * I_mul_I
  generalize I • unit_conjugate a = μ at action_preserves_C a3 abs_le_one_cases
  by_contra! z
  replace z : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ cons_bit U, e *ᵥ (τ ∘ commutator_x D.L ℂ μ x) = 0 := fun τ x b => by
    have m := ring_equiv_preserves_span_integer_matrix_properties τ action_preserves_C
    rw [group_action_preserves_bracket, commutator_x, ← stabilizer_adjoint_commute e1 m (ring_equiv_preserves_span_integer_matrix_properties τ b)]
    refine z _ (e1 _ m).1 (by rw [mulVec_mulVec, e2]) (fun x b => ?_) _ (ring_equiv_preserves_span_integer_matrix_properties τ b)
    have := congrArg (τ ∘ ·) (abs_le_one_cases _ (ring_equiv_preserves_span_integer_matrix_properties τ.symm b))
    simp only [group_action_preserves_bracket, show τ ∘ τ.symm ∘ x = x from funext fun _ => τ.apply_symm_apply _] at this
    have k : ∀ x ∈ cons_bit U, commutator_x D.L ℂ (e *ᵥ (τ ∘ μ)) (e *ᵥ x) = e *ᵥ commutator_x D.L ℂ (τ ∘ μ) x := fun x b => by
      rw [commutator_x, commutator_x, stabilizer_adjoint_commute e1 m (e1 x b).1, ← (e1 x b).2 _ m, mulVec_mulVec, e2]
    rw [show commutator_x D.L ℂ _ x = e *ᵥ commutator_x D.L ℂ (τ ∘ μ) x from stabilizer_adjoint_commute e1 m b, k _ (s _ m x b), k _ (s _ m _ (s _ m x b)), this]
  let K : Submodule ℂ (vec_2 D.n ℂ) :=
    { carrier := {x | x ∈ cons_bit U ∧ ∀ τ : ℂ ≃+* ℂ, e *ᵥ (τ ∘ x) = 0}
      zero_mem' := ⟨zero_mem _, fun τ => by rw [show τ ∘ (0 : vec_2 D.n ℂ) = 0 from funext fun _ => map_zero τ, mulVec_zero]⟩
      add_mem' := fun {x z} a b => ⟨add_mem a.1 b.1, fun τ => by
        rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, mulVec_add, a.2, b.2, add_zero]⟩
      smul_mem' := fun c x a => ⟨Submodule.smul_mem _ _ a.1, fun τ => by
        rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, mulVec_smul, a.2, smul_zero]⟩ }
  refine v0 ((atom_c_in_tight_set fx t (W := K) (fun x b w c => ⟨s x b.1 w c.1, fun τ => ?_⟩)
    (fun τ x b => ⟨ring_equiv_preserves_span_integer_matrix_properties τ b.1, fun τ' => b.2 (τ.trans τ')⟩) (fun x b => ⟨maps_into.2 b.1, fun τ => ?_⟩) v1).2 (.refl ℂ))
  · rw [group_action_preserves_bracket, commutator_x, (e1 _ (ring_equiv_preserves_span_integer_matrix_properties τ c.1)).2 _ (ring_equiv_preserves_span_integer_matrix_properties τ b.1), c.2, mulVec_zero]
  · have o := Submodule.smul_mem _ I (maps_into.2 (ad_real_span_closure t.1.2.2 x b.1))
    rw [← z τ _ o, a3 _ o, mulVec_smul, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, ad_y_squared_neg_one t.1.1 b.2, smul_smul, I_mul_I,
      show unit_conjugate (-x) = -unit_conjugate x from funext fun _ => ofReal_neg _, neg_smul_neg, one_smul]
include fx t d a1 a2 f r
theorem trace_divisibility_bound : sc_reaches_class ((Fintype.card ι).factorial ^ 2 * (c_n_le_D_n D.n).factorial)
    (D.n * (c_n_le_D_n (Fintype.card ι) * D.n.factorial ^ 2 * (c_n_le_D_n D.n).factorial)) (∑ j, R (x j) * R (x' j)).trace := by
  have block_extract_lower_right := lie_sub_of_sub t.1.2.1
  obtain ⟨s, s1, s2⟩ : ∃ s : sq_matrix D.n ℂ, (∀ v, s *ᵥ v = ∑ j, (R (x j) * R v).trace • x' j) ∧
      s.trace = (∑ j, R (x j) * R (x' j)).trace := ⟨LinearMap.toMatrix' (∑ j, (traceLinearMap ι ℂ ℂ ∘ₗ
        LinearMap.mulLeft ℂ (R (x j)) ∘ₗ R).smulRight (x' j)), fun v => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; simp, by
      rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']; simp [LinearMap.trace_smulRight]⟩
  have submatrix_2 : ∀ v, s *ᵥ v ∈ cons_bit U := fun v => s1 v ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (f.m j).2
  have sk : ∀ v, ∀ z ∈ cons_bit U, (s *ᵥ v) ⬝ᵥ transpose_relation D.L ℂ *ᵥ z = (R z * R v).trace := fun v z c => by
    conv_rhs => rw [← (f.e z c).1]
    simp only [s1, sum_dotProduct, smul_dotProduct, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul,
      smul_eq_mul, dot_product_symmetry z, mul_comm (trace _)]
  have sc : s ∈ local_chart_structure_nonvanishing_interpolation U := fun v b => ⟨submatrix_2 v, fun z c => f.Q_to_B (submatrix_2 _) (block_extract_lower_right z c _ (submatrix_2 v)) fun w e => by
    rw [sk _ w e, ad_skew_orthogonality, sk v (ad D.L ℂ z *ᵥ w) (block_extract_lower_right z c w e), show R (_ *ᵥ v) = _ from r z c v b, show R (_ *ᵥ w) = _ from r z c w e,
      ← trace_scaling_relation, ← trace_neg, ← neg_mul, neg_sub]⟩
  rw [← s2]
  simpa only [Fintype.card_fin] using trace_is_bounded_rational_multiple (s := s) (c := (Fintype.card ι).factorial ^ 2 * (c_n_le_D_n D.n).factorial)
    (c' := c_n_le_D_n (Fintype.card ι) * D.n.factorial ^ 2 * (c_n_le_D_n D.n).factorial) (fun l v v0 h => by
    by_cases p_adic_prime_nonzero : l = 0
    · exact ⟨0, Nat.zero_le _, by simp [p_adic_prime_nonzero]⟩
    have v1 : v ∈ cons_bit U := (Submodule.smul_mem_iff _ p_adic_prime_nonzero).1 (h ▸ submatrix_2 v)
    have n1 := sub_mem sc ((local_chart_structure_nonvanishing_interpolation U).smul_mem (one_mem _) l)
    have shift_two : ∀ v, (s - l • 1) *ᵥ v = 0 ↔ s *ᵥ v = l • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    generalize s - l • 1 = n at n1 shift_two
    obtain ⟨e, e1, e2, g_inverse_lipschitz, w, -, eventually_property_c_at_top⟩ := nilpotent_vector_in_span n
    replace e1 : e ∈ local_chart_structure_nonvanishing_interpolation U := Algebra.adjoin_le (Set.singleton_subset_iff.2 n1) e1
    obtain ⟨ν, m, matrix_right_inverse, matrix_left_inverse, u, u1, double_submodule_via_product⟩ := nonunit_iff_valuation_lt_one fx t a1 a2 e1 e2 v1 (by
      rwa [eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 eventually_property_c_at_top), sub_mulVec, one_mulVec, ← mulVec_mulVec, (shift_two v).2 h, mulVec_zero, sub_zero])
    have degree_triple : ∀ k, (∀ v ∈ cons_bit U, (n ^ (k + 1) * e) *ᵥ v = 0) → n *ᵥ ν = 0 := fun k => by
      induction k with
      | zero => exact fun z => by rw [← matrix_right_inverse, mulVec_mulVec, ← z ν m, zero_add, pow_one]
      | succ k ih =>
        have o := mul_mem (pow_mem n1 (k + 1)) e1
        refine fun z => ih fun v b => abelian_ideal_trivial_integer_matrix_properties t.1 d f (I := (n ^ (k + 1) * e).mulVec '' cons_bit U) ?_ ?_ ?_ ⟨v, b, rfl⟩
        · rintro _ ⟨v, b, rfl⟩; exact (o v b).1
        · rintro w c _ ⟨v, b, rfl⟩; exact ⟨_, block_extract_lower_right w c v b, (o v b).2 w c⟩
        · rintro _ ⟨v, b, rfl⟩ _ ⟨w, c, rfl⟩
          have o' := (mul_mem (pow_mem n1 k) e1 v b).1
          nth_rw 1 [pow_succ']
          rw [mul_assoc, ← mulVec_mulVec v n, stabilizer_adjoint_commute n1 o' (o w c).1, (n1 _ (o w c).1).2 _ o', mulVec_mulVec w n, ← mul_assoc,
            ← pow_succ', z w c, mulVec_zero]
    obtain ⟨i, i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := trace_nilpotency_bound t d r m matrix_left_inverse
    obtain ⟨j, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := trace_nilpotency_bound t d (R := ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) (fun x _ z _ => ad_antisymmetry_lie_algebra_adjoint_properties x z) m matrix_left_inverse
    rw [Fintype.card_fin] at delta_x_expansion_sum delta_eq_difference
    refine scale_bounded_rational_multiple ⟨i * D.n.factorial ^ 2, Nat.mul_le_mul_right _ i_two_ge_one, ?_⟩ (Nat.pos_of_ne_zero fun ring_int_embedding => double_submodule_via_product ?_) delta_x_expansion_sum
    · rw [← sk ν ν m, (shift_two ν).1 (degree_triple _ fun v _ => by rw [pow_succ', mul_assoc, g_inverse_lipschitz, mul_zero, zero_mulVec]), smul_dotProduct, ad_trace_bilinear_form,
        smul_eq_mul] at inv_gamma_mul_eq_one
      rw [← ad_eq_linear_map] at delta_eq_difference
      push_cast; linear_combination (D.n.factorial : ℂ) ^ 2 * inv_gamma_mul_eq_one - (Fintype.card ι).factorial ^ 2 * l * delta_eq_difference
    · have q := matrix_left_inverse u u1
      generalize commutator_x D.L ℂ ν u = Y at q
      have q_bracket_bound : commutator_x D.L ℂ ν Y + Y = 0 := by_contra fun o => one_ne_zero (h_main_implication ring_int_embedding 1 _ o (by
        rw [mulVec_add, one_smul, add_comm]; exact congrArg _ q))
      exact by_contra fun o => neg_ne_zero.2 one_ne_zero (h_main_implication ring_int_embedding (-1) Y o (by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left q_bracket_bound))) (by positivity)

end almost_complex_lattice_automorphic.integer_matrix_properties
