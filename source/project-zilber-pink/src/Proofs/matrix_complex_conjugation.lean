import Mathlib

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.galois_descent_framework
open Matrix Complex Module

def matrix_conjugate {m n : Type} (A : Matrix m n ℂ) : Matrix m n ℂ := A.map (starRingEnd ℂ)

section
variable {l m n : Type}
theorem conjugate_add_theta_function_analytic_deformation (A B : Matrix m n ℂ) : matrix_conjugate (A + B) = matrix_conjugate A + matrix_conjugate B := by ext; simp [matrix_conjugate]
theorem conjugate_sub (A B : Matrix m n ℂ) : matrix_conjugate (A - B) = matrix_conjugate A - matrix_conjugate B := by ext; simp [matrix_conjugate]
theorem trivial_power : matrix_conjugate (0 : Matrix m n ℂ) = 0 := by ext; simp [matrix_conjugate]
theorem ad_action_mul (A : Matrix m n ℂ) : matrix_conjugate (matrix_conjugate A) = A := by ext; simp [matrix_conjugate]
theorem conjugate_smul_complex (t : ℂ) (A : Matrix m n ℂ) : matrix_conjugate (t • A) = (starRingEnd ℂ t) • matrix_conjugate A := by ext; simp [matrix_conjugate]
theorem conjugate_real_imag_smul (t : ℝ) (A : Matrix m n ℂ) : matrix_conjugate ((t * I) • A) = -(t * I) • matrix_conjugate A := by ext; simp [matrix_conjugate]
theorem conj_map_sylvester [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) : matrix_conjugate (A * B) = matrix_conjugate A * matrix_conjugate B := Matrix.map_mul

def conjugate_tau (K : Submodule ℂ (Matrix m n ℂ)) : Submodule ℂ (Matrix m n ℂ) where
  carrier := {A | matrix_conjugate A ∈ K}
  add_mem' a b := by rw [Set.mem_setOf_eq, conjugate_add_theta_function_analytic_deformation]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, trivial_power]; exact zero_mem K
  smul_mem' t A a := by rw [Set.mem_setOf_eq, conjugate_smul_complex]; exact K.smul_mem _ a

theorem conjugate_preimage_finrank_eq (K : Submodule ℂ (Matrix m n ℂ)) : finrank ℂ (conjugate_tau K) = finrank ℂ K := by
  let e : conjugate_tau K ≃+ K :=
    { toFun := fun A => ⟨matrix_conjugate A.1, A.2⟩
      invFun := fun A => ⟨matrix_conjugate A.1, show matrix_conjugate (matrix_conjugate A.1) ∈ K by rw [ad_action_mul]; exact A.2⟩
      left_inv := fun A => Subtype.ext (ad_action_mul _)
      right_inv := fun A => Subtype.ext (ad_action_mul _)
      map_add' := fun A B => Subtype.ext (conjugate_add_theta_function_analytic_deformation _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e
    (starRingEnd_self_apply (R := ℂ) |> Function.Involutive.bijective) fun t A => Subtype.ext (conjugate_smul_complex _ _))
end

def ad {n : Type} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) : End ℂ (Matrix n n ℂ) :=
  LinearMap.mulLeft ℂ J - LinearMap.mulRight ℂ J

theorem ad_map_apply {n : Type} [Fintype n] [DecidableEq n] (J A : Matrix n n ℂ) : ad J A = J * A - A * J := rfl

theorem ad_cubed_identity {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} (h : J * J = -1) (A : Matrix n n ℂ) :
    ad J (ad J (ad J A)) = (-4 : ℂ) • ad J A := by
  have : (-4 : ℂ) • ad J A = -(ad J A + ad J A + ad J A + ad J A) := by module
  rw [this]
  simp only [ad_map_apply]
  linear_combination (norm := noncomm_ring) h * (J * A) - 3 * (h * (A * J)) + 3 * ((J * A) * h) - (A * J) * h

theorem of_stab {V : Type} [AddCommGroup V] [Module ℂ V] {t : ℂ} {x : V} (ht : t ≠ 0) (h : t • x = 0) : x = 0 :=
  (smul_eq_zero.1 h).resolve_left ht

theorem finrank_sup_of_trivial_intersection {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (s t : Submodule ℂ V)
    (h : ∀ A ∈ s, A ∈ t → A = 0) : finrank ℂ ↥(s ⊔ t) = finrank ℂ s + finrank ℂ t := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.disjoint_def.2 h).eq_bot, finrank_bot, add_zero]

variable {n m r : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

structure growth_data_sorting_network_permutation_bounds (n m r : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] where
  el : (ℂ × Matrix m m ℂ × Matrix m r ℂ × Matrix r r ℂ) →ₗ[ℂ] Matrix n n ℂ
  make_tuple : Matrix m r ℂ →ₗ[ℂ] Matrix m r ℂ →ₗ[ℂ] Matrix r r ℂ
  sp : Submodule ℂ (Matrix m m ℂ)
  h : Submodule ℂ (Matrix n n ℂ)
  alt : ∀ p, make_tuple p p = 0
  inj : ∀ c a b S, el (c, a, b, S) = 0 → a = 0 ∧ b = 0 ∧ S = 0
  commutator_x : ∀ c a b S c' a' b' S', a ∈ sp → a' ∈ sp → ad (el (c, a, b, S)) (el (c', a', b', S')) =
    el (0, ad a a', a * b' - a' * b + c' • b - c • b', make_tuple b b' + (2 * c') • S - (2 * c) • S')
  conj : ∀ c a b S, matrix_conjugate (el (c, a, b, S)) = el (starRingEnd ℂ c, matrix_conjugate a, matrix_conjugate b, matrix_conjugate S)
  ad_closed_on_sp : ∀ a ∈ sp, ∀ a' ∈ sp, ad a a' ∈ sp
  par : ∀ A ∈ h, ∃ c a b S, a ∈ sp ∧ A = el (c, a, b, S)
  hb : ∀ A ∈ h, ∀ B ∈ h, ad A B ∈ h
  hc : ∀ A ∈ h, matrix_conjugate A ∈ h

namespace growth_data_sorting_network_permutation_bounds
variable (X : growth_data_sorting_network_permutation_bounds n m r)

structure complex_structure_data (J : Matrix n n ℂ) (j : Matrix m m ℂ) (x : Matrix m r ℂ) (y : Matrix r r ℂ) : Prop where
  eq : J = X.el (I, j, x, y)
  sq : J * J = -1
  double_bracket_vanishes : j * j = -1
  re : matrix_conjugate j = j
  sp : j ∈ X.sp
  ev : j * x = -I • x

def kernel_sub (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J * ad J - (2 * I) • ad J)
def adjoin_range_T (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J - (2 * I) • 1)
def height_bound_implications : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def range_el_three_inr : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def tree_edge (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.kernel_sub J ⊔ X.height_bound_implications ⊔ conjugate_tau (X.adjoin_range_T J)
def differential_order (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.kernel_sub J ⊓ X.height_bound_implications ⊔ X.range_el_three_inr ⊔ conjugate_tau (X.kernel_sub J ⊓ X.height_bound_implications)

variable {X} {J : Matrix n n ℂ} {j : Matrix m m ℂ} {x : Matrix m r ℂ} {y : Matrix r r ℂ}

theorem mem_eigenspace_minus_2i_double_iff {A : Matrix n n ℂ} : A ∈ X.kernel_sub J ↔ A ∈ X.h ∧ ad J (ad J A) - (2 * I) • ad J A = 0 := Iff.rfl
theorem mem_eigenspace_minus_2i_iff {A : Matrix n n ℂ} : A ∈ X.adjoin_range_T J ↔ A ∈ X.h ∧ ad J A - (2 * I) • A = 0 := Iff.rfl
theorem mem_range_el_two_inr_iff {A : Matrix n n ℂ} : A ∈ X.height_bound_implications ↔ A ∈ X.h ∧ ∃ b S, X.el (0, 0, b, S) = A :=
  and_congr_right fun _ => ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e⟩, fun ⟨b, S, e⟩ => ⟨(b, S), e⟩⟩
theorem mem_range_el_three_inr_iff {A : Matrix n n ℂ} : A ∈ X.range_el_three_inr ↔ A ∈ X.h ∧ ∃ S, X.el (0, 0, 0, S) = A := Iff.rfl

theorem inj' {c c' : ℂ} {a a' : Matrix m m ℂ} {b b' : Matrix m r ℂ} {S S' : Matrix r r ℂ}
    (e : X.el (c, a, b, S) = X.el (c', a', b', S')) : a = a' ∧ b = b' ∧ S = S' := by
  rw [← sub_eq_zero, ← map_sub] at e
  simpa only [sub_eq_zero] using X.inj _ _ _ _ e

theorem complex_structure_data.D (P : X.complex_structure_data J j x y) (c : ℂ) {a : Matrix m m ℂ} (ha : a ∈ X.sp) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ∃ b' S', ad J (X.el (c, a, b, S)) = X.el (0, ad j a, b', S') := ⟨_, _, by rw [P.eq, X.commutator_x _ _ _ _ _ _ _ _ P.sp ha]⟩

theorem complex_structure_data.D_one_le_D (P : X.complex_structure_data J j x y) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ad J (X.el (0, 0, b, S)) = X.el (0, 0, j * b - I • b, X.make_tuple x b - (2 * I) • S) := by
  rw [P.eq, X.commutator_x _ _ _ _ _ _ _ _ P.sp (zero_mem _)]
  simp

theorem complex_structure_data.pair_element (P : X.complex_structure_data J j x y) (b : Matrix m r ℂ) : j * (j * b) = -b := by
  rw [← Matrix.mul_assoc, P.double_bracket_vanishes, Matrix.neg_mul, Matrix.one_mul]

theorem complex_structure_data.ad_mulVec_eq_mul_ad (P : X.complex_structure_data J j x y) (a : Matrix m m ℂ) : matrix_conjugate (ad j a) = ad j (matrix_conjugate a) := by
  rw [ad_map_apply, conjugate_sub, conj_map_sylvester, conj_map_sylvester, P.re, ad_map_apply]

theorem complex_structure_data.zeta_eval_pair (P : X.complex_structure_data J j x y) {c : ℂ} {a : Matrix m m ℂ} (ha : a ∈ X.sp) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.kernel_sub J) : ad j (ad j a) - (2 * I) • ad j a = 0 := by
  have := (mem_eigenspace_minus_2i_double_iff.1 h).2
  obtain ⟨bound_iterated, S1, e1⟩ := P.D c ha b S
  obtain ⟨k_leq_R_bound, extended_structure_polynomial_ring_hom_triangulation, e2⟩ := P.D 0 (X.ad_closed_on_sp _ P.sp _ ha) bound_iterated S1
  rw [e1, e2, ← map_smul, ← map_sub] at this
  exact (X.inj _ _ _ _ this).1

theorem complex_structure_data.poly_q_is (P : X.complex_structure_data J j x y) {A : Matrix n n ℂ} (h : A ∈ conjugate_tau (X.adjoin_range_T J)) :
    A ∈ X.h ∧ ∃ a b S, A = X.el (0, a, b, S) ∧ ad j a = -(2 * I) • a ∧ (a = 0 → A = 0) := by
  obtain ⟨h1, h2⟩ := mem_eigenspace_minus_2i_iff.1 h
  refine ⟨ad_action_mul A ▸ X.hc _ h1, ?_⟩
  obtain ⟨c, a, b, S, ha, e⟩ := X.par _ h1
  obtain ⟨bound_iterated, S1, e1⟩ := P.D c ha b S
  have h3 := h2
  rw [e, e1, sub_eq_zero, ← map_smul] at h3
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := inj' h3
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have e2 : matrix_conjugate A = X.el (0, a, b, S) := by
    refine sub_eq_zero.1 (of_stab i0 ?_)
    rw [smul_sub, e, ← map_smul, ← h3, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, ← map_smul]
    simp
  refine ⟨matrix_conjugate a, matrix_conjugate b, matrix_conjugate S, by rw [← ad_action_mul A, e2, X.conj, map_zero], ?_, fun a0 => ?_⟩
  · rw [← P.ad_mulVec_eq_mul_ad, matrix_right_inverse]
    simpa using conjugate_real_imag_smul 2 a
  · have a1 : a = 0 := by rw [← ad_action_mul a, a0, trivial_power]
    rw [e2, a1, P.D_one_le_D, ← map_smul, ← map_sub] at h2
    obtain ⟨-, l1, choice_q_H_pi_bound⟩ := X.inj _ _ _ _ h2
    have h_one_le_l_2 : j * b = (3 * I) • b := by
      have : j * b - I • b - (2 * I) • b = 0 := l1
      linear_combination (norm := module) this
    have index_three : b = 0 := by
      have := P.pair_element b
      rw [h_one_le_l_2, Matrix.mul_smul, h_one_le_l_2] at this
      exact of_stab (t := 8) (by norm_num) (by linear_combination (norm := module) (9 * I_mul_I) • b - this)
    have order_preserved : X.make_tuple x b - (2 * I) • S - (2 * I) • S = 0 := choice_q_H_pi_bound
    rw [index_three, map_zero] at order_preserved
    have S0 : S = 0 := of_stab (t := 4 * I) (by simp) (by linear_combination (norm := module) -order_preserved)
    rw [← ad_action_mul A, e2, a1, index_three, S0, show X.el (0, 0, 0, 0) = 0 from map_zero _, trivial_power]

theorem complex_structure_data.projection_matrix (P : X.complex_structure_data J j x y) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S)) = 0) :
    j * b = I • b ∧ X.make_tuple x b = (2 * I) • S := by
  rw [P.D_one_le_D, P.D_one_le_D, ← map_smul, ← map_sub] at h
  obtain ⟨-, l1, choice_q_H_pi_bound⟩ := X.inj _ _ _ _ h
  have h_one_le_l_2 : j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b) = 0 := l1
  have order_preserved : X.make_tuple x (j * b - I • b) - (2 * I) • (X.make_tuple x b - (2 * I) • S) -
    (2 * I) • (X.make_tuple x b - (2 * I) • S) = 0 := choice_q_H_pi_bound
  rw [Matrix.mul_sub, Matrix.mul_smul, P.pair_element] at h_one_le_l_2
  have k : j * b - I • b = 0 :=
    of_stab (t := 4 * I) (by simp) (by linear_combination (norm := module) -h_one_le_l_2 - I_mul_I • b)
  rw [k, map_zero] at order_preserved
  exact ⟨sub_eq_zero.1 k, sub_eq_zero.1 (of_stab (t := 4 * I) (by simp)
    (by linear_combination (norm := module) -order_preserved))⟩

theorem map_complement {a : Matrix m m ℂ} (h1 : ad j (ad j a) - (2 * I) • ad j a = 0) (h2 : ad j a = -(2 * I) • a) : a = 0 := by
  rw [h2, map_smul, h2] at h1
  exact of_stab (t := 8) (by norm_num) (by linear_combination (norm := module) (8 * I_mul_I) • a - h1)

theorem complex_structure_data.c_vertex_element (P : X.complex_structure_data J j x y) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.kernel_sub J ⊔ X.height_bound_implications) :
    ad j (ad j a) - (2 * I) • ad j a = 0 ∧ ∃ b' S', X.el (c, a, b', S') ∈ X.kernel_sub J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨-, bound_iterated, S1, rfl⟩ := mem_range_el_two_inr_iff.1 hq
  have e1 : p = X.el (c, a, b - bound_iterated, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨c2, a2, k_leq_R_bound, extended_structure_polynomial_ring_hom_triangulation, ha, e2⟩ := X.par p hp.1
  have := (inj' (e1.symm.trans e2)).1
  subst this
  exact ⟨P.zeta_eval_pair ha (e2 ▸ hp), _, _, e1 ▸ hp⟩

theorem complex_structure_data.dimension_formula_complex_structure_eigenspace_decomposition_2 (P : X.complex_structure_data J j x y) : X.tree_edge J ≤ X.h ∧ finrank ℂ (X.tree_edge J) + finrank ℂ ↥(X.kernel_sub J ⊓ X.height_bound_implications) =
    finrank ℂ (X.kernel_sub J) + finrank ℂ X.height_bound_implications + finrank ℂ (X.adjoin_range_T J) := by
  refine ⟨sup_le (sup_le inf_le_left inf_le_left) fun A h => (P.poly_q_is h).1, ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X.kernel_sub J) X.height_bound_implications
  have h2 := finrank_sup_of_trivial_intersection (X.kernel_sub J ⊔ X.height_bound_implications) (conjugate_tau (X.adjoin_range_T J)) (by
    intro A a b
    obtain ⟨-, a', b', S', rfl, matrix_right_inverse, matrix_left_inverse⟩ := P.poly_q_is b
    exact matrix_left_inverse (map_complement (P.c_vertex_element a).1 matrix_right_inverse))
  rw [conjugate_preimage_finrank_eq] at h2
  unfold tree_edge
  omega

theorem complex_structure_data.dimension_formula_complex_structure_eigenspace_decomposition_3 (P : X.complex_structure_data J j x y) : X.differential_order J ≤ X.height_bound_implications ∧ finrank ℂ (X.differential_order J) =
    2 * finrank ℂ ↥(X.kernel_sub J ⊓ X.height_bound_implications) + finrank ℂ X.range_el_three_inr := by
  have z : ∀ S, X.el (0, 0, 0, S) ∈ X.kernel_sub J → X.el (0, 0, 0, S) = 0 := fun S h => by
    have := (P.projection_matrix h.2).2
    rw [map_zero] at this
    rw [of_stab (by simp) this.symm]
    exact map_zero _
  refine ⟨sup_le (sup_le inf_le_right fun A ⟨a, S, e⟩ => mem_range_el_two_inr_iff.2 ⟨a, 0, S, e⟩) fun A h => ?_, ?_⟩
  · obtain ⟨a, b, S, e⟩ := mem_range_el_two_inr_iff.1 h.2
    exact mem_range_el_two_inr_iff.2 ⟨ad_action_mul A ▸ X.hc _ a, matrix_conjugate b, matrix_conjugate S, by rw [← ad_action_mul A, ← e, X.conj, map_zero, trivial_power]⟩
  have h1 := finrank_sup_of_trivial_intersection (X.kernel_sub J ⊓ X.height_bound_implications) X.range_el_three_inr (by
    rintro _ a ⟨-, S, rfl⟩
    exact z S a.1)
  have h2 := finrank_sup_of_trivial_intersection (X.kernel_sub J ⊓ X.height_bound_implications ⊔ X.range_el_three_inr) (conjugate_tau (X.kernel_sub J ⊓ X.height_bound_implications)) (by
    intro A a b
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨-, bound_iterated, S1, rfl⟩ := mem_range_el_two_inr_iff.1 hp.2
    obtain ⟨-, extended_structure_polynomial_ring_hom_triangulation, rfl⟩ := mem_range_el_three_inr_iff.1 hq
    have b' : matrix_conjugate (X.el (0, 0, bound_iterated, S1) + X.el (0, 0, 0, extended_structure_polynomial_ring_hom_triangulation)) ∈ X.kernel_sub J := b.1
    have e : matrix_conjugate (X.el (0, 0, bound_iterated, S1) + X.el (0, 0, 0, extended_structure_polynomial_ring_hom_triangulation)) = X.el (0, 0, matrix_conjugate bound_iterated, matrix_conjugate (S1 + extended_structure_polynomial_ring_hom_triangulation)) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, X.conj, map_zero, trivial_power]
    rw [e] at b'
    have matrix_right_inverse := congrArg matrix_conjugate (P.projection_matrix hp.1.2).1
    rw [conj_map_sylvester, P.re, conjugate_smul_complex, conj_I, (P.projection_matrix b'.2).1] at matrix_right_inverse
    have matrix_left_inverse : matrix_conjugate bound_iterated = 0 := of_stab (t := 2 * I) (by simp) (by linear_combination (norm := module) matrix_right_inverse)
    rw [matrix_left_inverse] at b' e
    rw [← ad_action_mul (_ + _), e, z _ b', trivial_power])
  rw [conjugate_preimage_finrank_eq] at h2
  unfold differential_order
  omega

theorem complex_structure_data.int_valuation (P : X.complex_structure_data J j x y) (left_kernel_of_one_minus_eps : J ∈ X.h) : X.h ≤ X.tree_edge J ∧ X.height_bound_implications ≤ X.differential_order J := by
  have hm : ∀ (t : ℂ), ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - t • ad J A) ∈ X.h := fun t A h =>
    X.h.smul_mem _ (sub_mem (X.hb _ left_kernel_of_one_minus_eps _ (X.hb _ left_kernel_of_one_minus_eps _ h)) (X.h.smul_mem _ (X.hb _ left_kernel_of_one_minus_eps _ h)))
  have kappa_injective : ∀ A ∈ X.h, A + (8 : ℂ)⁻¹ • (ad J (ad J A) - (2 * I) • ad J A) ∈ X.kernel_sub J := fun A h =>
    mem_eigenspace_minus_2i_double_iff.2 ⟨add_mem h (hm _ A h), by
      simp only [map_add, map_smul, map_sub, ad_cubed_identity P.sq]
      linear_combination (norm := module) ((2 : ℂ)⁻¹ * I_mul_I) • ad J (ad J A)⟩
  have matrix_right_inverse : ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - -(2 * I) • ad J A) ∈ X.adjoin_range_T J := fun A h =>
    mem_eigenspace_minus_2i_iff.2 ⟨hm _ A h, by
      simp only [map_smul, map_sub, ad_cubed_identity P.sq]
      linear_combination (norm := module) -(((2 : ℂ)⁻¹ * I_mul_I) • ad J A)⟩
  have sh : ∀ (t : ℂ) c a b S, a ∈ X.sp → ∃ b' S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (c, a, b, S))) -
      t • ad J (X.el (c, a, b, S))) = X.el (0, (8 : ℂ)⁻¹ • (ad j (ad j a) - t • ad j a), b', S') := by
    intro t c a b S ha
    obtain ⟨bound_iterated, S1, e1⟩ := P.D c ha b S
    obtain ⟨k_leq_R_bound, extended_structure_polynomial_ring_hom_triangulation, e2⟩ := P.D 0 (X.ad_closed_on_sp _ P.sp _ ha) bound_iterated S1
    refine ⟨(8 : ℂ)⁻¹ • (k_leq_R_bound - t • bound_iterated), (8 : ℂ)⁻¹ • (extended_structure_polynomial_ring_hom_triangulation - t • S1), ?_⟩
    rw [e1, e2, ← map_smul, ← map_sub, ← map_smul]
    simp
  have snoc_extend : ∀ b S, ∃ S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S))) =
      X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') := by
    intro b S
    rw [P.D_one_le_D, P.D_one_le_D, ← map_smul, ← map_sub, ← map_smul]
    refine ⟨_, congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ rfl)))⟩
    show (8 : ℂ)⁻¹ • (j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b)) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, P.pair_element]
    linear_combination (norm := module) -(((8 : ℂ)⁻¹ * I_mul_I) • b)
  refine ⟨fun A h => ?_, fun A h => ?_⟩
  · obtain ⟨c, a, b, S, ha, e⟩ := X.par A h
    obtain ⟨c', a', b', S', ha', e'⟩ := X.par _ (X.hc A h)
    have g_inverse_lipschitz : matrix_conjugate a' = a := by
      have := congrArg matrix_conjugate e'
      rw [ad_action_mul, e, X.conj] at this
      exact (inj' this).1.symm
    obtain ⟨bound_iterated, S1, e1⟩ := sh (2 * I) c a b S ha
    obtain ⟨k_leq_R_bound, extended_structure_polynomial_ring_hom_triangulation, e2⟩ := sh (-(2 * I)) c' a' b' S' ha'
    rw [← e] at e1
    rw [← e'] at e2
    have m1 := kappa_injective A h
    have double_poly_map := matrix_right_inverse _ (X.hc A h)
    have ad_J_is_idempotent_cubed := hm (2 * I) A h
    rw [e1] at m1 ad_J_is_idempotent_cubed
    rw [e2] at double_poly_map
    have galois_division_valuation : matrix_conjugate _ ∈ conjugate_tau (X.adjoin_range_T J) := show matrix_conjugate (matrix_conjugate _) ∈ X.adjoin_range_T J by rw [ad_action_mul]; exact double_poly_map
    have transfer_integral_closure := sub_mem (X.hc _ double_poly_map.1) ad_J_is_idempotent_cubed
    have galois_analytic_div := mem_range_el_two_inr_iff.2 ⟨transfer_integral_closure, matrix_conjugate k_leq_R_bound - bound_iterated, matrix_conjugate extended_structure_polynomial_ring_hom_triangulation - S1, by
      rw [X.conj, ← map_sub, conjugate_smul_complex, conjugate_sub, conjugate_smul_complex, P.ad_mulVec_eq_mul_ad, P.ad_mulVec_eq_mul_ad, g_inverse_lipschitz]
      simp [map_ofNat]⟩
    have := sub_mem (Submodule.mem_sup_left (T := conjugate_tau (X.adjoin_range_T J)) (Submodule.add_mem_sup m1 galois_analytic_div))
      (Submodule.mem_sup_right galois_division_valuation)
    unfold tree_edge
    convert this using 1
    abel
  · obtain ⟨a, b, S, rfl⟩ := mem_range_el_two_inr_iff.1 h
    have ceil_t_pow : ∀ b S, X.el (0, 0, b, S) ∈ X.h → ∃ S', X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.h ∧
        X.el (0, 0, b, S) + X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.kernel_sub J ⊓ X.height_bound_implications := by
      intro b S a
      obtain ⟨S', e⟩ := snoc_extend b S
      have m1 := hm (2 * I) _ a
      have double_poly_map := kappa_injective _ a
      rw [e] at m1 double_poly_map
      exact ⟨S', m1, double_poly_map, add_mem (mem_range_el_two_inr_iff.2 ⟨a, _, _, rfl⟩) (mem_range_el_two_inr_iff.2 ⟨m1, _, _, rfl⟩)⟩
    obtain ⟨S1, m1, double_poly_map⟩ := ceil_t_pow b S a
    have ad_J_is_idempotent_cubed := X.hc _ m1
    have e0 := X.conj 0 0 (-(2⁻¹ * I) • (j * b - I • b)) S1
    rw [map_zero, trivial_power] at e0
    obtain ⟨extended_structure_polynomial_ring_hom_triangulation, galois_division_valuation, transfer_integral_closure⟩ := ceil_t_pow _ _ (e0 ▸ ad_J_is_idempotent_cubed)
    have e1 : j * matrix_conjugate (-(2⁻¹ * I) • (j * b - I • b)) - I • matrix_conjugate (-(2⁻¹ * I) • (j * b - I • b)) = 0 := by
      rw [conjugate_smul_complex, conjugate_sub, conj_map_sylvester, P.re, conjugate_smul_complex, conj_I, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, P.pair_element]
      generalize starRingEnd ℂ _ = t
      linear_combination (norm := module) -((t * I_mul_I) • matrix_conjugate b)
    rw [e1, smul_zero] at galois_division_valuation transfer_integral_closure
    rw [← e0] at transfer_integral_closure
    have galois_analytic_div : matrix_conjugate _ ∈ conjugate_tau (X.kernel_sub J ⊓ X.height_bound_implications) := show matrix_conjugate (matrix_conjugate _) ∈ X.kernel_sub J ⊓ X.height_bound_implications by rw [ad_action_mul]; exact transfer_integral_closure
    have stabilizer_axioms : matrix_conjugate (X.el (0, 0, 0, extended_structure_polynomial_ring_hom_triangulation)) ∈ X.range_el_three_inr :=
      mem_range_el_three_inr_iff.2 ⟨X.hc _ galois_division_valuation, matrix_conjugate extended_structure_polynomial_ring_hom_triangulation, by rw [X.conj, map_zero, trivial_power, trivial_power]⟩
    have := sub_mem (Submodule.mem_sup_left (T := conjugate_tau (X.kernel_sub J ⊓ X.height_bound_implications)) (Submodule.add_mem_sup double_poly_map stabilizer_axioms))
      (Submodule.mem_sup_right galois_analytic_div)
    rw [conjugate_add_theta_function_analytic_deformation, ad_action_mul] at this
    unfold differential_order
    convert this using 1
    abel

theorem complex_structure_data.split (P : X.complex_structure_data J j x y) (hf : X.h ≤ X.tree_edge J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ z bound_iterated S1 k_leq_R_bound extended_structure_polynomial_ring_hom_triangulation, X.el (0, z, bound_iterated, S1) ∈ X.h ∧
      ad j z = -(2 * I) • z ∧ ad j (ad j (a - z)) - (2 * I) • ad j (a - z) = 0 ∧
      X.el (c, a - z, k_leq_R_bound, extended_structure_polynomial_ring_hom_triangulation) ∈ X.kernel_sub J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 (hf h)
  obtain ⟨kappa_injective, z, bound_iterated, S1, rfl, matrix_right_inverse, -⟩ := P.poly_q_is hq
  have e1 : p = X.el (c, a - z, b - bound_iterated, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨matrix_left_inverse, k_leq_R_bound, extended_structure_polynomial_ring_hom_triangulation, unit_shift_lemma⟩ := P.c_vertex_element (e1 ▸ hp)
  exact ⟨z, bound_iterated, S1, k_leq_R_bound, extended_structure_polynomial_ring_hom_triangulation, kappa_injective, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩

theorem complex_structure_data.norm (P : X.complex_structure_data J j x y) (hf : X.h ≤ X.tree_edge J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ b' S', X.el (0, ad j a, b', S') ∈ X.h := by
  obtain ⟨z, bound_iterated, S1, k_leq_R_bound, extended_structure_polynomial_ring_hom_triangulation, kappa_injective, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := P.split hf h
  obtain ⟨z', card_le_two_pow_T, sl2_triple_structure_matrix_determinant_diophantine_approximation, -, -, p_adic_prime_nonzero, l1, choice_q_H_pi_bound, -⟩ := P.split hf (X.conj _ _ _ _ ▸ X.hc _ unit_shift_lemma.1)
  have h_l_exists_4 := X.hc _ p_adic_prime_nonzero
  have h_one_le_l_2 := congrArg matrix_conjugate l1
  have order_preserved := congrArg matrix_conjugate choice_q_H_pi_bound
  rw [X.conj, map_zero] at h_l_exists_4
  simp only [conjugate_sub, conjugate_smul_complex, P.ad_mulVec_eq_mul_ad, ad_action_mul, trivial_power, map_neg, map_mul, conj_I, map_ofNat] at h_one_le_l_2 order_preserved
  simp only [map_sub, h_one_le_l_2, matrix_right_inverse, map_smul] at matrix_left_inverse order_preserved
  have e : ad j a = (2 * I) • (matrix_conjugate z' - z) := sub_eq_zero.1 (of_stab (t := 4 * I) (by simp)
    (by linear_combination (norm := module) order_preserved - matrix_left_inverse))
  refine ⟨(2 * I) • (matrix_conjugate card_le_two_pow_T - bound_iterated), (2 * I) • (matrix_conjugate sl2_triple_structure_matrix_determinant_diophantine_approximation - S1), ?_⟩
  convert X.h.smul_mem (2 * I) (sub_mem h_l_exists_4 kappa_injective) using 1
  rw [e, ← map_sub, ← map_smul]
  simp

theorem complex_structure_data.lift_zero_mem (P : X.complex_structure_data J j x y) (hf : X.h ≤ X.tree_edge J) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (I, j, b, S) ∈ X.h) : J ∈ X.h := by
  obtain ⟨z, -, -, k_leq_R_bound, extended_structure_polynomial_ring_hom_triangulation, -, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := P.split hf h
  have pair_element : ad j j = 0 := sub_self _
  have z0 : z = 0 := map_complement (by
    simp only [map_sub, pair_element, map_zero] at matrix_left_inverse
    linear_combination (norm := module) -matrix_left_inverse) matrix_right_inverse
  rw [z0, sub_zero] at unit_shift_lemma
  obtain ⟨f, rfl⟩ : ∃ f, k_leq_R_bound = x - f := ⟨x - k_leq_R_bound, by abel⟩
  have e : X.el (0, 0, f, y - extended_structure_polynomial_ring_hom_triangulation) = J - X.el (I, j, x - f, extended_structure_polynomial_ring_hom_triangulation) := by
    rw [P.eq, ← map_sub]
    simp
  obtain ⟨f1, f2⟩ := P.projection_matrix (b := f) (S := y - extended_structure_polynomial_ring_hom_triangulation) (by
    have flat_up_to_order : ad J J = 0 := sub_self _
    rw [e]
    simp only [map_sub, flat_up_to_order, map_zero]
    linear_combination (norm := module) -(mem_eigenspace_minus_2i_double_iff.1 unit_shift_lemma).2)
  have x1 := congrArg matrix_conjugate P.ev
  have l_fixes_vector_c := congrArg matrix_conjugate f1
  simp only [conj_map_sylvester, P.re, conjugate_smul_complex, map_neg, conj_I] at x1 l_fixes_vector_c
  have u1 := X.hb _ unit_shift_lemma.1 _ (X.hb _ unit_shift_lemma.1 _ (X.hc _ unit_shift_lemma.1))
  rw [X.conj, P.re, X.commutator_x _ _ _ _ _ _ _ _ P.sp P.sp, pair_element, X.commutator_x _ _ _ _ _ _ _ _ P.sp (zero_mem _)] at u1
  obtain ⟨sl2_triple_structure_matrix_determinant_diophantine_approximation, double_submodule_via_product⟩ : ∃ sl2_triple_structure_matrix_determinant_diophantine_approximation, X.el (0, 0, (4 : ℂ) • matrix_conjugate f, sl2_triple_structure_matrix_determinant_diophantine_approximation) ∈ X.h := ⟨_, by
    convert u1 using 5
    · simp
    · simp only [conjugate_sub, conj_I, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, x1, l_fixes_vector_c, f1, P.ev, Matrix.zero_mul]
      linear_combination (norm := module) (4 * I_mul_I) • matrix_conjugate f⟩
  obtain ⟨group_element_matrix_bound, triple_product_of_t_minus_one_is_zero⟩ : ∃ group_element_matrix_bound, X.el (0, 0, f, group_element_matrix_bound) ∈ X.h := ⟨(4 : ℂ)⁻¹ • matrix_conjugate sl2_triple_structure_matrix_determinant_diophantine_approximation, by
    convert X.h.smul_mem (4 : ℂ)⁻¹ (X.hc _ double_submodule_via_product) using 1
    rw [X.conj, ← map_smul]
    simp [conjugate_smul_complex, ad_action_mul, trivial_power, smul_smul, map_ofNat]⟩
  have u4 := X.h.smul_mem (-(2⁻¹ * I)) (X.hb _ unit_shift_lemma.1 _ triple_product_of_t_minus_one_is_zero)
  rw [X.commutator_x _ _ _ _ _ _ _ _ P.sp (zero_mem _), ← map_smul] at u4
  convert add_mem (add_mem unit_shift_lemma.1 triple_product_of_t_minus_one_is_zero) u4 using 1
  rw [P.eq, ← map_add, ← map_add]
  refine congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp [f1]) ?_)))
  show y = extended_structure_polynomial_ring_hom_triangulation + group_element_matrix_bound + -(2⁻¹ * I) • (X.make_tuple (x - f) f + (2 * (0 : ℂ)) • extended_structure_polynomial_ring_hom_triangulation - (2 * I) • group_element_matrix_bound)
  rw [map_sub, LinearMap.sub_apply, X.alt, f2]
  linear_combination (norm := module) I_mul_I • (y - extended_structure_polynomial_ring_hom_triangulation - group_element_matrix_bound)

theorem complex_structure_data.swap_sum_components (P : X.complex_structure_data J j x y) {J' : Matrix n n ℂ} {j' : Matrix m m ℂ} {x' : Matrix m r ℂ} {y' : Matrix r r ℂ}
    (P' : X.complex_structure_data J' j' x' y') (left_kernel_of_one_minus_eps : J' ∈ X.h) :
    finrank ℂ (X.kernel_sub J) + finrank ℂ (X.adjoin_range_T J) ≤ finrank ℂ (X.kernel_sub J') + finrank ℂ (X.adjoin_range_T J') ∧
    (finrank ℂ (X.kernel_sub J') + finrank ℂ (X.adjoin_range_T J') ≤ finrank ℂ (X.kernel_sub J) + finrank ℂ (X.adjoin_range_T J) → X.h ≤ X.tree_edge J) := by
  have a1 := Submodule.finrank_mono P.dimension_formula_complex_structure_eigenspace_decomposition_2.1
  have a2 := Submodule.finrank_mono P.dimension_formula_complex_structure_eigenspace_decomposition_3.1
  have bound_iterated := Submodule.finrank_mono (P'.int_valuation left_kernel_of_one_minus_eps).1
  have k_leq_R_bound := Submodule.finrank_mono (P'.int_valuation left_kernel_of_one_minus_eps).2
  have c1 := P.dimension_formula_complex_structure_eigenspace_decomposition_2.2
  have c2 := P.dimension_formula_complex_structure_eigenspace_decomposition_3.2
  have d1 := P'.dimension_formula_complex_structure_eigenspace_decomposition_2.2
  have d2 := P'.dimension_formula_complex_structure_eigenspace_decomposition_3.2
  exact ⟨by omega, fun h => (Submodule.eq_of_le_of_finrank_le P.dimension_formula_complex_structure_eigenspace_decomposition_2.1 (by omega)).ge⟩

end growth_data_sorting_network_permutation_bounds
end theta_series_lie_algebra.galois_descent_framework
