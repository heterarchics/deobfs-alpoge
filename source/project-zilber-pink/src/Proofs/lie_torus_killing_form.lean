import Proofs.lie_algebra_nilpotent_trace
import Proofs.reflection_group_bilinear

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.R
open LieAlgebra LieModule Module
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H 𝔥 : LieSubalgebra ℂ 𝔤} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

variable (H ι κ) in
structure triangular_group_structure where
  w : (ι → ℤ) →+ 𝔤 →ₗ[ℂ] ℂ
  el : (ι → ℂ) →ₗ[ℂ] 𝔤
  B : Basis κ ℂ 𝔤
  ω : κ → ι → ℤ
  height_range_card : ∀ x, x ∈ H ↔ ∃ y, el y = x
  main_resolution_conclusion : ∀ v y, w v (el y) = ∑ i, v i * y i
  wt : ∀ k, ∀ x ∈ H, ⁅x, B k⁆ = w (ω k) x • B k
  ad_orthogonality : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0
  zero : ∀ k, ω k = 0 → B k ∈ H
  inj : ∀ k k', ω k = ω k' → ω k ≠ 0 → k = k'
  rank_condition_gives_homomorphism : ∀ i, ∃ k, ω k = Pi.single i 1
def cast_vec_int_to_rat (S : Set 𝔤) : LieSubalgebra ℂ 𝔤 where
  carrier := {z | ∀ s ∈ S, ⁅s, z⁆ = 0}
  add_mem' u v s a := by rw [lie_add, u s a, v s a, add_zero]
  zero_mem' s _ := lie_zero s
  smul_mem' c _ u s a := by rw [lie_smul, u s a, smul_zero]
  lie_mem' u v s a := by rw [leibniz_lie, u s a, v s a, zero_lie, lie_zero, add_zero]
def of_lb_and (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, End.eigenspace (ad ℂ 𝔤 x) k
def torus_condition (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop :=
  ∃ x ∈ 𝔥 ⊓ H, of_lb_and x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ of_lb_and x
def ad_invariant_submodule_filtration_weight_decomposition (𝔥 : LieSubalgebra ℂ 𝔤) (N : Submodule ℂ 𝔤) : Prop := ∀ x ∈ 𝔥, ∀ z ∈ N, ⁅x, z⁆ ∈ N
def irreducible_weight_def (𝔥 : LieSubalgebra ℂ 𝔤) : Prop := ∀ I ≤ 𝔥.toSubmodule, ad_invariant_submodule_filtration_weight_decomposition 𝔥 I → I = ⊥ ∨ 𝔥.toSubmodule ≤ I
theorem star_preserves_lie_bracket : ad_invariant_submodule_filtration_weight_decomposition 𝔥 𝔥.toSubmodule := fun _ a _ b => 𝔥.lie_mem a b
local notation "κ⟮" x ", " y "⟯" => killingForm ℂ _ x y
theorem preserves_mem (x y z : 𝔤) : κ⟮⁅x, y⁆, z⟯ = κ⟮x, ⁅y, z⁆⟯ := traceForm_apply_lie_apply ..
theorem bound_composed (x y z : 𝔤) : κ⟮⁅x, y⁆, z⟯ = -κ⟮y, ⁅x, z⁆⟯ := traceForm_apply_lie_apply' ..
theorem derivation_vanishes_on_k0 (x y : 𝔤) : κ⟮x, y⟯ = κ⟮y, x⟯ := traceForm_comm ..
theorem ad_scaling_real_extended [FiniteDimensional ℂ 𝔤] {N : Submodule ℂ 𝔤} (n : ∀ x ∈ N, (∀ y ∈ N, κ⟮x, y⟯ = 0) → x = 0) (φ : 𝔤 →ₗ[ℂ] ℂ) :
    ∃ t ∈ N, ∀ x ∈ N, κ⟮t, x⟯ = φ x := by
  obtain ⟨t, e⟩ := (((killingForm ℂ 𝔤).restrict N).toDual ⟨fun x a => Subtype.ext (n x x.2 fun y m => a ⟨y, m⟩),
    fun x a => Subtype.ext (n x x.2 fun y m => (derivation_vanishes_on_k0 _ _).trans (a ⟨y, m⟩))⟩).surjective (φ ∘ₗ N.subtype)
  exact ⟨t, t.2, fun x m => LinearMap.congr_fun e ⟨x, m⟩⟩
theorem ad_injective_via_dot_product [FiniteDimensional ℂ 𝔤] {N I : Submodule ℂ 𝔤} (l : I ≤ N) (n : ∀ x ∈ N, (∀ y ∈ I, κ⟮x, y⟯ = 0) → x = 0) : N ≤ I :=
  fun x m => by
  by_contra c
  obtain ⟨φ, p, q⟩ := I.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨t, a, b⟩ := ad_scaling_real_extended (fun x m a => n x m fun y k => a y (l k)) φ
  exact p (by rw [← b x m, n t a fun y k => (b y (l k)).trans (q.le ⟨y, k, rfl⟩)]; simp)

namespace triangular_group_structure
variable (R : triangular_group_structure H ι κ) {x z e f e' : 𝔤} {u v y : ι → ℤ} {k : κ}
def int_weight_to_lie : (ι → ℤ) →+ 𝔤 := R.el.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft ι)
def p_adic_condition (𝔥 : LieSubalgebra ℂ 𝔤) (v : ι → ℤ) (z : 𝔤) : Prop := ∀ x ∈ 𝔥 ⊓ H, ⁅x, z⁆ = R.w v x • z
structure principal_element_conditions (𝔥 : LieSubalgebra ℂ 𝔤) (v y : ι → ℤ) (e f : 𝔤) : Prop where
  t : IsSl2Triple (R.int_weight_to_lie y) e f
  spectral_sum_mul_e : e ∈ 𝔥
  auxiliary_complex_matrix_G_result : f ∈ 𝔥
  holds_quadratic_form_packing_bounds : R.p_adic_condition 𝔥 v e
  wf : R.p_adic_condition 𝔥 (-v) f
def evaluated_function (𝔥 : LieSubalgebra ℂ 𝔤) (v y : ι → ℤ) : Prop := ∃ e f, R.principal_element_conditions 𝔥 v y e f
def T (𝔥 : LieSubalgebra ℂ 𝔤) : AddSubgroup (ι → ℤ) := 𝔥.toSubmodule.toAddSubgroup.comap R.int_weight_to_lie
theorem int_weight_in_H (y : ι → ℤ) : R.int_weight_to_lie y ∈ H := (R.height_range_card _).2 ⟨_, rfl⟩
theorem weight_dot_product (v y : ι → ℤ) : R.w v (R.int_weight_to_lie y) = (v ⬝ᵥ y : ℤ) := (R.main_resolution_conclusion _ _).trans (by simp [dotProduct])
theorem int (m : x ∈ H) (h : ∀ k, ∃ n : ℤ, R.w (R.ω k) x = n) : ∃ y, R.int_weight_to_lie y = x := by
  obtain ⟨y, rfl⟩ := (R.height_range_card x).1 m
  choose k e using R.rank_condition_gives_homomorphism
  choose n a using h
  exact ⟨fun i => n (k i), congrArg R.el (funext fun i => by simpa [e, R.main_resolution_conclusion, Pi.single_apply] using (a (k i)).symm)⟩
theorem spectrum_ncard (m : x ∈ H) (h : ∀ k, R.w (R.ω k) x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := (R.height_range_card x).1 m
  rw [show y = 0 from funext fun i => let ⟨k, e⟩ := R.rank_condition_gives_homomorphism i; by simpa [e, R.main_resolution_conclusion, Pi.single_apply] using h k, map_zero]
theorem co (m : x ∈ H) (z : 𝔤) (k : κ) : R.B.repr ⁅x, z⁆ k = R.w (R.ω k) x * R.B.repr z k :=
  LinearMap.congr_fun (R.B.ext (f₁ := R.B.coord k ∘ₗ ad ℂ 𝔤 x) (f₂ := R.w (R.ω k) x • R.B.coord k) fun j => by
    classical
    rcases eq_or_ne j k with rfl | d
    · simp [R.wt j x m]
    simp [R.wt j x m, Finsupp.single_eq_of_ne d.symm]) z
theorem fixed_subfield_def (m : x ∈ H) (n : z ∈ H) : κ⟮x, z⟯ = ∑ k, R.w (R.ω k) x * R.w (R.ω k) z := by
  classical
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ R.B]
  exact Finset.sum_congr rfl fun k _ => by simp [LinearMap.toMatrix_apply, R.co m, R.co n]
theorem real_inner_product_compatibility (x y : ι → ℤ) : κ⟮R.int_weight_to_lie x, R.int_weight_to_lie y⟯ = Q R.ω x y := by
  rw [R.fixed_subfield_def (R.int_weight_in_H x) (R.int_weight_in_H y)]
  simp [weight_dot_product, Q]
theorem bound_n_H (k : κ) : R.p_adic_condition 𝔥 (R.ω k) (R.B k) := fun x m => R.wt k x m.2
variable {R}
theorem p_adic_condition.height_sup_le_bounded_arithmetic_instances_3 (h : R.p_adic_condition 𝔥 v z) (d : R.B.repr z k ≠ 0) (x : 𝔤) (m : x ∈ 𝔥 ⊓ H) : R.w (R.ω k) x = R.w v x :=
  mul_right_cancel₀ d ((R.co m.2 z k).symm.trans (by simp [h x m]))
theorem p_adic_condition.ex (h : R.p_adic_condition 𝔥 v z) (d : z ≠ 0) : ∃ k, ∀ x ∈ 𝔥 ⊓ H, R.w (R.ω k) x = R.w v x := by
  by_contra c
  exact d (R.B.forall_coord_eq_zero_iff.1 fun k => by_contra fun q => c ⟨k, h.height_sup_le_bounded_arithmetic_instances_3 q⟩)
omit [Fintype κ] in
theorem p_adic_condition.of_exists_and_bound (h : R.p_adic_condition 𝔥 v z) (a : ∀ x ∈ 𝔥 ⊓ H, R.w u x = R.w v x) : R.p_adic_condition 𝔥 u z := fun x m => a x m ▸ h x m
omit [Fintype κ] in
theorem p_adic_condition.p_adic_span_submodule (h : R.p_adic_condition 𝔥 v z) (a : R.p_adic_condition 𝔥 u e) : R.p_adic_condition 𝔥 (u + v) ⁅e, z⁆ := fun x m => by
  rw [leibniz_lie, h x m, a x m, smul_lie, lie_smul, map_add, LinearMap.add_apply, add_smul]
omit [Fintype κ] in
theorem p_adic_condition.weight_equiv_negation (h : R.p_adic_condition 𝔥 v z) (a : R.p_adic_condition 𝔥 u e) (d : κ⟮e, z⟯ ≠ 0) : R.p_adic_condition 𝔥 (-u) z := h.of_exists_and_bound fun x m => by
  have := bound_composed x e z
  simp only [h x m, a x m, map_smul, LinearMap.smul_apply, smul_eq_mul, ← neg_mul] at this
  simp [mul_right_cancel₀ d this]
variable (R) in
theorem c_vertex_element {N p : Submodule ℂ 𝔤} (s : ad_invariant_submodule_filtration_weight_decomposition (𝔥 ⊓ H) N) (h : ∀ k, ∀ z ∈ N, z ≠ 0 → R.p_adic_condition 𝔥 (R.ω k) z → z ∈ p) : N ≤ p := fun z m => by
  classical
  induction n : (R.B.repr z).support.card using Nat.strong_induction_on generalizing z with | _ n i =>
  rcases eq_or_ne z 0 with rfl | d
  · exact zero_mem _
  obtain ⟨k, a⟩ := not_forall.1 (mt R.B.forall_coord_eq_zero_iff.1 d)
  by_contra c
  refine c (h k z m d fun x b => R.B.ext_elem fun j => by_contra fun q => c ?_)
  rw [R.co b.2, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_mul_right_iff, not_or] at q
  have : ∀ j, R.B.repr z j ≠ 0 → ⁅x, z⁆ - R.w (R.ω j) x • z ∈ p := fun j a => i _ (n ▸ Finset.card_lt_card ⟨fun l b' =>
    Finsupp.mem_support_iff.2 fun z => by simp [R.co b.2, z] at b', fun l => by
      simpa [R.co b.2] using l (Finsupp.mem_support_iff.2 a)⟩) _ (sub_mem (s x b z m) (N.smul_mem _ m)) rfl
  refine (p.smul_mem_iff (sub_ne_zero.2 q.1)).1 ?_
  convert sub_mem (this k a) (this j q.2) using 1
  module
theorem _root_.almost_complex_lattice_automorphic.LT.R.ad_invariant_submodule_filtration_weight_decomposition.t {N : Submodule ℂ 𝔤} (s : ad_invariant_submodule_filtration_weight_decomposition 𝔥 N) : ad_invariant_submodule_filtration_weight_decomposition (𝔥 ⊓ H) N := fun x a => s x a.1
section
variable (t : R.principal_element_conditions 𝔥 v y e f)
include t
theorem principal_element_conditions.lift_zero_mem : R.int_weight_to_lie y ∈ 𝔥 ⊓ H := ⟨t.t.lie_e_f ▸ 𝔥.lie_mem t.spectral_sum_mul_e t.auxiliary_complex_matrix_G_result, R.int_weight_in_H y⟩
theorem principal_element_conditions.symm : R.principal_element_conditions 𝔥 (-v) (-y) f e := ⟨map_neg R.int_weight_to_lie y ▸ t.t.symm, t.auxiliary_complex_matrix_G_result, t.spectral_sum_mul_e, t.wf, (neg_neg v).symm ▸ t.holds_quadratic_form_packing_bounds⟩
theorem principal_element_conditions.iterate_R_ge_two : v ⬝ᵥ y = 2 := by
  have := smul_left_injective ℂ t.t.e_ne_zero ((t.holds_quadratic_form_packing_bounds _ t.lift_zero_mem).symm.trans (t.t.lie_h_e_smul ℂ))
  rw [weight_dot_product] at this
  exact_mod_cast this
theorem principal_element_conditions.matrix_right_inverse (m : x ∈ 𝔥 ⊓ H) : κ⟮R.int_weight_to_lie y, x⟯ = R.w v x * κ⟮e, f⟯ := by
  rw [← t.t.lie_e_f, preserves_mem, ← lie_skew, t.wf x m]; simp
end
theorem principal_element_conditions.matrix_left_inverse (t : R.principal_element_conditions 𝔥 v y e f) : 2 * κ⟮e, f⟯ = Q R.ω y y := by rw [← real_inner_product_compatibility, t.matrix_right_inverse t.lift_zero_mem, weight_dot_product, t.iterate_R_ge_two]; simp
theorem principal_element_conditions.omega_T_property (t : R.principal_element_conditions 𝔥 v y e f) : dual_basis_pair_for_submodule R.ω (R.T 𝔥) v y := ⟨t.lift_zero_mem.1, t.iterate_R_ge_two, fun x m => by
  have := t.matrix_right_inverse ⟨m, R.int_weight_in_H x⟩
  rw [real_inner_product_compatibility, weight_dot_product] at this
  exact_mod_cast (by rw [this, ← t.matrix_left_inverse]; ring : (2 * Q R.ω y x : ℂ) = Q R.ω y y * (v ⬝ᵥ x : ℤ))⟩
theorem principal_element_conditions.kappa_injective (t : R.principal_element_conditions 𝔥 v y e f) : κ⟮e, f⟯ ≠ 0 := fun z => (t.omega_T_property.to_nat_primrec R.rank_condition_gives_homomorphism).ne' (by simpa [z] using t.matrix_left_inverse.symm)
variable [FiniteDimensional ℂ 𝔤]
theorem principal_element_conditions.identity_2 (t : R.principal_element_conditions 𝔥 v y e f) {N : Submodule ℂ 𝔤} (s : ad_invariant_submodule_filtration_weight_decomposition 𝔥 N) (m : z ∈ N) (d : z ≠ 0) (a : R.p_adic_condition 𝔥 u z) :
    ∃ z' ∈ N, z' ≠ 0 ∧ R.p_adic_condition 𝔥 (u - (u ⬝ᵥ y) • v) z' := by
  obtain ⟨n, p, z', q, r⟩ := sl2_weight_integer t.t (fun j => {z ∈ N | R.p_adic_condition 𝔥 (u + j • v) z}) (fun j z b => ⟨s _ t.spectral_sum_mul_e _ b.1, by
    convert b.2.p_adic_span_submodule t.holds_quadratic_form_packing_bounds using 1; module⟩) (fun j z b => ⟨s _ t.auxiliary_complex_matrix_G_result _ b.1, by convert b.2.p_adic_span_submodule t.wf using 1; module⟩)
    ⟨m, by simpa using a⟩ d (a _ t.lift_zero_mem)
  obtain rfl : u ⬝ᵥ y = n := by rw [weight_dot_product] at p; exact_mod_cast p
  exact ⟨z', q.1, r, by convert q.2 using 1; module⟩
theorem use (m : x ∈ 𝔥 ⊓ H) (n : ∀ j : ℤ, R.w (R.ω k) x ≠ j) {𝔯 : LieSubalgebra ℂ 𝔤} (d : state_type_bounded_approximation_arrays 𝔯) (a : e ∈ 𝔯) (b : f ∈ 𝔯)
    (c : ⁅e, f⁆ ≠ 0) (l : ad_invariant_submodule_filtration_weight_decomposition 𝔥 𝔯.toSubmodule) (q : 𝔯.toSubmodule ≤ of_lb_and x) : torus_condition H 𝔥 := by
  obtain ⟨𝔰, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := transpose_relation d a b c
  refine ⟨x, m, fun z => ?_, 𝔰, s1, s2, fun y a => cancellation_mod_three ((𝔯.mem_normalizer_iff y).2 (l y a)), fun _ a => q (existence_bound_nat_param a)⟩
  refine absurd ((iSup_le fun j y a => ?_ : of_lb_and x ≤ LinearMap.ker (R.B.coord k)) (z.ge (Submodule.mem_top (x := R.B k)))) (by simp)
  have := R.co m.2 y k
  rw [show ⁅x, y⁆ = _ from End.mem_eigenspace_iff.1 a] at this
  simpa [(n j).symm] using this
include R in
theorem central_element_implies_property (m : x ∈ 𝔥 ⊓ H) (n : x ≠ 0) {𝔯 : LieSubalgebra ℂ 𝔤} (d : state_type_bounded_approximation_arrays 𝔯) (a : e ∈ 𝔯) (b : f ∈ 𝔯)
    (c : ⁅e, f⁆ ≠ 0) (l : ad_invariant_submodule_filtration_weight_decomposition 𝔥 𝔯.toSubmodule) (q : ∀ z ∈ 𝔯, ⁅x, z⁆ = 0) : torus_condition H 𝔥 := by
  obtain ⟨k, p⟩ := not_forall.1 (mt (R.spectrum_ncard m.2) n)
  refine use (R := R) (k := k) (LieSubalgebra.smul_mem _ (2 * R.w (R.ω k) x)⁻¹ m) (fun j z => ?_) d a b c l fun z a =>
    Submodule.mem_iSup_of_mem 0 (End.mem_eigenspace_iff.2 (by simp [q z a]))
  rw [map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero p)] at z
  have : (1 : ℤ) = 2 * j := by exact_mod_cast mul_left_cancel₀ p (by linear_combination z : _ * (1 : ℂ) = _ * (2 * j))
  omega
omit [FiniteDimensional ℂ 𝔤] in
theorem gen (s : irreducible_weight_def 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) (m : x ∈ 𝔥 ⊓ H) (d : x ≠ 0) {K : LieSubalgebra ℂ 𝔤}
    (h : ∀ k, ∀ z ∈ 𝔥, z ≠ 0 → R.p_adic_condition 𝔥 (R.ω k) z → R.w (R.ω k) x ≠ 0 → z ∈ K) : 𝔥 ≤ K := by
  let S := LieSubalgebra.lieSpan ℂ 𝔤 {z ∈ 𝔥 | ∃ v, R.p_adic_condition 𝔥 v z ∧ R.w v x ≠ 0}
  have l : S ≤ K := LieSubalgebra.lieSpan_le.2 fun z ⟨a, v, b, c⟩ => by
    rcases eq_or_ne z 0 with rfl | d
    · exact zero_mem _
    obtain ⟨k, q⟩ := b.ex d
    exact h k z a d (b.of_exists_and_bound q) (q x m ▸ c)
  refine fun _ q => l (((s S.toSubmodule (LieSubalgebra.lieSpan_le.2 fun _ a => a.1)
    fun z a => (S.mem_normalizer_iff z).1 (R.c_vertex_element (p := S.normalizer.toSubmodule) star_preserves_lie_bracket.t (fun k z a _ b => ?_) a)).resolve_left
    fun z => d (c x m (R.c_vertex_element (p := LinearMap.ker (ad ℂ 𝔤 x)) star_preserves_lie_bracket.t fun k e e1 e2 g_inverse_lipschitz => by_contra fun eventually_property_c_at_top => e2 (z.le
      (LieSubalgebra.subset_lieSpan ⟨e1, _, g_inverse_lipschitz, fun z => eventually_property_c_at_top ((g_inverse_lipschitz x m).trans (by rw [z, zero_smul]))⟩))))) q)
  rcases eq_or_ne (R.w (R.ω k) x) 0 with q | q
  · refine (S.mem_normalizer_iff z).2 fun y m => ?_
    induction m using LieSubalgebra.lieSpan_induction with
    | zero => rw [lie_zero]; exact zero_mem _
    | add _ _ _ _ u v => rw [lie_add]; exact add_mem u v
    | smul _ _ _ u => rw [lie_smul]; exact S.smul_mem _ u
    | lie _ _ s t u v => rw [leibniz_lie]; exact add_mem (S.lie_mem u t) (S.lie_mem s v)
    | mem y m => exact LieSubalgebra.subset_lieSpan ⟨𝔥.lie_mem a m.1, m.2.elim fun v c => ⟨_, c.1.p_adic_span_submodule b, by simpa [q] using c.2⟩⟩
  exact S.le_normalizer (LieSubalgebra.subset_lieSpan ⟨a, _, b, q⟩)

variable (nd : state_type_bounded_approximation_arrays 𝔥) (sc : ∀ z ∈ 𝔥, (∀ x ∈ 𝔥 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H)
include nd sc
omit [FiniteDimensional ℂ 𝔤] in
include R in
theorem killing_form_nondegenerate_on_intersection (x : 𝔤) (m : x ∈ 𝔥 ⊓ H) (h : ∀ y ∈ 𝔥 ⊓ H, κ⟮x, y⟯ = 0) : x = 0 :=
  nd x m.1 (R.c_vertex_element (p := LinearMap.ker (killingForm ℂ 𝔤 x)) star_preserves_lie_bracket.t fun _ z a _ b => by_contra fun c => c (h z ⟨a, sc z a fun y k => by
    simpa using b.weight_equiv_negation (u := 0) (fun y k => by simpa using R.ad_orthogonality y k.2 x m.2) c y k⟩))
theorem three_way_shifted_sum (a : e ∈ 𝔥) (d : e ≠ 0) (b : R.p_adic_condition 𝔥 v e) (c : R.w v x ≠ 0) (m : x ∈ 𝔥 ⊓ H) : ∃ y f, R.principal_element_conditions 𝔥 v y e f := by
  obtain ⟨f, f1, f2, l_fixes_vector_c⟩ : ∃ f ∈ 𝔥, R.p_adic_condition 𝔥 (-v) f ∧ κ⟮e, f⟯ ≠ 0 := by_contra fun q =>
    d (nd e a (R.c_vertex_element (p := LinearMap.ker (killingForm ℂ 𝔤 e)) star_preserves_lie_bracket.t fun _ z a _ w => by_contra fun c => q ⟨z, a, w.weight_equiv_negation b c, c⟩))
  have t : ⁅e, f⁆ ∈ 𝔥 ⊓ H := ⟨𝔥.lie_mem a f1, sc _ (𝔥.lie_mem a f1) fun y k => by simpa using f2.p_adic_span_submodule b y k⟩
  have n : R.w v ⁅e, f⁆ ≠ 0 := fun z => by
    obtain ⟨j, q⟩ := nilpotent_lower_central_series (L := cast_vec_int_to_rat {⁅e, f⁆}) (M := 𝔤) (n := ⁅(⟨e, by rintro _ rfl; simp [b _ t, z]⟩ : cast_vec_int_to_rat {⁅e, f⁆}),
      (⟨f, by rintro _ rfl; simp [f2 _ t, z]⟩ : cast_vec_int_to_rat {⁅e, f⁆})⁆) (LieSubmodule.lie_mem_lie trivial trivial)
      fun y => Subtype.ext (Subtype.prop (p := (· ∈ cast_vec_int_to_rat {⁅e, f⁆})) _ _ rfl)
    have := preserves_mem e f x
    rw [R.spectrum_ncard t.2 fun k => eq_zero_of_pow_eq_zero (n := j) ((smul_eq_zero.1 ((End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2
      (R.wt k _ t.2), R.B.ne_zero k⟩ j).symm.trans (LinearMap.congr_fun q _))).resolve_right (R.B.ne_zero k)), ← lie_skew, f2 x m] at this
    simp [c, l_fixes_vector_c] at this
  have s : IsSl2Triple ((2 / R.w v ⁅e, f⁆) • ⁅e, f⁆) e ((2 / R.w v ⁅e, f⁆) • f) :=
    ⟨smul_ne_zero (div_ne_zero two_ne_zero n) fun z => n (by rw [z, map_zero]), lie_smul .., by
      rw [smul_lie, b _ t, smul_smul, div_mul_cancel₀ _ n, two_smul, two_smul], by
      rw [smul_lie, lie_smul, f2 _ t, smul_comm (2 / _) (R.w _ _), smul_smul, map_neg, LinearMap.neg_apply, mul_neg,
        div_mul_cancel₀ _ n, neg_smul, two_smul, two_smul]⟩
  obtain ⟨y, q⟩ := R.int (H.smul_mem _ t.2) fun k => (sl2_weight_integer s (fun _ => Set.univ) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    trivial (R.B.ne_zero k) (R.wt k _ (H.smul_mem _ t.2))).imp fun _ a => a.1
  exact ⟨y, _, q ▸ s, a, 𝔥.smul_mem _ f1, b, fun x m => by rw [lie_smul, f2 x m, smul_comm]⟩
theorem principal_element_conditions.row_update_single (t : R.principal_element_conditions 𝔥 v y e f) (a : e' ∈ 𝔥) (b : R.p_adic_condition 𝔥 v e') : ∃ c : ℂ, e' = c • e := by
  have m := sub_mem a (𝔥.smul_mem (κ⟮e', f⟯ / κ⟮e, f⟯) t.spectral_sum_mul_e)
  have w : R.p_adic_condition 𝔥 v (e' - (κ⟮e', f⟯ / κ⟮e, f⟯) • e) := fun x k => by rw [lie_sub, lie_smul, b x k, t.holds_quadratic_form_packing_bounds x k]; module
  refine ⟨_, sub_eq_zero.1 (low t.t (k := 2) (by rw [w _ t.lift_zero_mem, weight_dot_product, t.iterate_R_ge_two]) (R.killing_form_nondegenerate_on_intersection nd sc _ ⟨𝔥.lie_mem t.auxiliary_complex_matrix_G_result m,
    sc _ (𝔥.lie_mem t.auxiliary_complex_matrix_G_result m) fun y k => by simpa using w.p_adic_span_submodule t.wf y k⟩ fun x k => ?_) two_pos)⟩
  rw [preserves_mem, ← lie_skew, w x k]
  simp [derivation_vanishes_on_k0 f, t.kappa_injective]
theorem divisor_x_is_variable (s : irreducible_weight_def 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) {U : Submodule ℂ 𝔤} (l : U ≤ (𝔥 ⊓ H).toSubmodule)
    (m : x ∈ U) (d : x ≠ 0) (h : ∀ v y, R.evaluated_function 𝔥 v y → R.w v x ≠ 0 → R.int_weight_to_lie y ∈ U) : (𝔥 ⊓ H).toSubmodule ≤ U := by
  refine ad_injective_via_dot_product l fun t a b => c t a fun z q => gen (R := R) (K := cast_vec_int_to_rat {t}) s c (l m) d (fun k z integer_matrix_one total_scale power_p_minus_one_in_closure four_vector_interleave => ?_) q t rfl
  rintro _ rfl
  obtain ⟨y, f, p⟩ := three_way_shifted_sum nd sc integer_matrix_one total_scale power_p_minus_one_in_closure four_vector_interleave (l m)
  rw [power_p_minus_one_in_closure _ a, (mul_eq_zero.1 ((p.matrix_right_inverse a).symm.trans ((derivation_vanishes_on_k0 _ _).trans (b _ (h _ y ⟨_, _, p⟩ four_vector_interleave))))).resolve_right p.kappa_injective, zero_smul]
theorem block_extract_lower_right (s : irreducible_weight_def 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) {Y : Set (ι → ℤ)} (l : Y ⊆ R.T 𝔥) (m : y ∈ Y) (d : y ≠ 0)
    (h : ∀ v y, R.evaluated_function 𝔥 v y → ∀ x ∈ Y, x - (v ⬝ᵥ x) • y ∈ Y) : (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ (R.int_weight_to_lie '' Y) := by
  have p := Submodule.subset_span (R := ℂ) (Set.mem_image_of_mem R.int_weight_to_lie m)
  refine divisor_x_is_variable (R := R) nd sc s c (Submodule.span_le.2 (by rintro _ ⟨x, a, rfl⟩; exact ⟨l a, R.int_weight_in_H x⟩)) p
    (fun z => d (restricted_subring_def R.rank_condition_gives_homomorphism (by simpa [z] using (R.real_inner_product_compatibility y y).symm : _ = _).le)) fun v y' a n => (Submodule.smul_mem_iff _ n).1 ?_
  convert sub_mem p (Submodule.subset_span (Set.mem_image_of_mem R.int_weight_to_lie (h v y' a y m))) using 1
  rw [map_sub, map_zsmul, weight_dot_product, sub_sub_cancel, Int.cast_smul_eq_zsmul]
theorem nondegenerate_implies_weight_decomposition (g : ¬ torus_condition H 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) (R : triangular_group_structure H ι κ) : irreducible_weight_def 𝔥 := fun I l s => by
  have p : ∀ I ≤ 𝔥.toSubmodule, ad_invariant_submodule_filtration_weight_decomposition 𝔥 I → I ≠ ⊥ → ∃ t ∈ I, t ∈ H ∧ ∃ e ∈ I, ⁅t, e⁆ ≠ 0 := fun I l s d => by
    by_contra! q
    refine d (eq_bot_iff.2 (R.c_vertex_element s.t fun k z a b w => ?_))
    by_cases n : ∀ x ∈ 𝔥 ⊓ H, R.w (R.ω k) x = 0
    · have m := sc z (l a) fun x m => by rw [w x m, n x m, zero_smul]
      refine c z ⟨l a, m⟩ (R.c_vertex_element (p := LinearMap.ker (ad ℂ 𝔤 z)) star_preserves_lie_bracket.t fun k e e1 e2 g_inverse_lipschitz => ?_)
      have := q z a m _ (s e e1 z a)
      rw [← lie_skew e, g_inverse_lipschitz z ⟨l a, m⟩, lie_neg, lie_smul, neg_eq_zero, smul_eq_zero] at this
      exact this.elim (fun o => (g_inverse_lipschitz z ⟨l a, m⟩).trans (by rw [o, zero_smul])) id
    push Not at n
    obtain ⟨x, m, n⟩ := n
    obtain ⟨y, f, t⟩ := three_way_shifted_sum nd sc (l a) b w n m
    have := q _ (t.symm.t.lie_e_f ▸ s f t.auxiliary_complex_matrix_G_result z a) (R.int_weight_in_H _) z a
    rw [w _ t.symm.lift_zero_mem, weight_dot_product, dotProduct_neg, t.iterate_R_ge_two] at this
    simpa using this
  refine or_iff_not_imp_left.2 fun d => ad_injective_via_dot_product l fun x m o => by_contra fun n => g ?_
  let J := 𝔥.toSubmodule ⊓ (killingForm ℂ 𝔤).orthogonal I
  have j : ad_invariant_submodule_filtration_weight_decomposition 𝔥 J := fun x a z b => ⟨𝔥.lie_mem a b.1, fun y k => (preserves_mem y x z).symm.trans (b.2 _ (lie_skew y x ▸ neg_mem (s x a y k)))⟩
  have cm : ∀ x ∈ J, ∀ y ∈ I, ⁅x, y⁆ = 0 := fun x a y b => nd _ (𝔥.lie_mem a.1 (l b)) fun z k =>
    (preserves_mem ..).trans ((derivation_vanishes_on_k0 _ _).trans (a.2 _ (lie_skew y z ▸ neg_mem (s z k y b))))
  obtain ⟨t, t1, t2, e, -, sum_bounded_by_next_growth⟩ := p J inf_le_left j fun z => n (z.le ⟨m, fun y k => (derivation_vanishes_on_k0 _ _).trans (o y k)⟩)
  obtain ⟨u, u1, -, f, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := p I l s d
  refine R.central_element_implies_property ⟨t1.1, t2⟩ (fun z => sum_bounded_by_next_growth (by rw [z, zero_lie])) (𝔯 := ⟨I, fun a b => s _ (l a) _ b⟩) (fun z a b => by_contra fun n => ?_)
    u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero s (cm t t1)
  obtain ⟨t, t1, -, e, e1, sum_bounded_by_next_growth⟩ := p (I ⊓ J) (inf_le_left.trans l) (fun x a z b => ⟨s x a z b.1, j x a z b.2⟩)
    fun q => n (q.le ⟨a, l a, fun y k => (derivation_vanishes_on_k0 _ _).trans (b y k)⟩)
  exact sum_bounded_by_next_growth (cm t t1.2 e e1.1)

end triangular_group_structure
end almost_complex_lattice_automorphic.LT.R
