import Proofs.weighted_nilpotent_decomposition
import Proofs.galois_ring_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.LT.A
open frobenius_lift_framework (graded_structure)
open differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius graded_hopf_algebra_structure)
variable {n N l l₀ : ℕ}

section
variable {L : structure_alt_jac n} {π : sq_matrix n ℂ} {x : vec_2 n ℂ}
def local_chart_structure_nonvanishing_interpolation (L : structure_alt_jac n) (π : sq_matrix n ℂ) : Prop := ∀ y, Commute π (ad L ℂ y)
def is_ad_invariant (L : structure_alt_jac n) (W : Submodule ℂ (vec_2 n ℂ)) : Prop := ∀ x, ∀ y ∈ W, B L x y ∈ W
theorem local_chart_structure_nonvanishing_interpolation.r (h : local_chart_structure_nonvanishing_interpolation L π) (x y) : π *ᵥ B L x y = B L x (π *ᵥ y) := by rw [b_eq_ad_mul_vec, b_eq_ad_mul_vec, mulVec_mulVec, mulVec_mulVec, (h x).eq]
theorem local_chart_structure_nonvanishing_interpolation.p_lifts_to_ring (h : local_chart_structure_nonvanishing_interpolation L π) (x y) : π *ᵥ B L x y = B L (π *ᵥ x) y := by rw [b_antisymmetric x, mulVec_neg, h.r, ← b_antisymmetric]
variable (k : (transpose_relation L ℂ).det ≠ 0)
include k
theorem faithfulness_of_pairing (h : ∀ z, z ⬝ᵥ transpose_relation L ℂ *ᵥ x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero k (funext fun i => (single_one_dotProduct i _).symm.trans (h _))
theorem double_bracket_vanishes (h : ∀ z y, B L x (B L z (B L x y)) = 0) : x = 0 := faithfulness_of_pairing k fun z => (ad_trace_bilinear_form _ _).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun y => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact (congrArg (B L z) (h z y)).trans (map_zero _)⟩).eq_zero
theorem local_chart_structure_nonvanishing_interpolation.integrable_zero_2 (h : local_chart_structure_nonvanishing_interpolation L π) (e : π * π = 0) : π = 0 := ext_iff_mulVec.2 fun x => (double_bracket_vanishes k fun z y => by
  rw [← h.p_lifts_to_ring x y, ← h.r, ← h.r, ← h.p_lifts_to_ring, mulVec_mulVec, e, zero_mulVec]).trans (zero_mulVec x).symm
theorem existence_of_commuting_projection {W : Submodule ℂ (vec_2 n ℂ)} (w : is_ad_invariant L W) : ∃ π, local_chart_structure_nonvanishing_interpolation L π ∧ (∀ x, π *ᵥ x ∈ W) ∧ (∀ y ∈ W, π *ᵥ y = y) ∧
    ∀ y, (∀ z ∈ W, B L y z = 0) → π *ᵥ y = 0 := by
  have o : ∀ {y}, y ∈ (toBilin' (transpose_relation L ℂ)).orthogonal W ↔ ∀ z ∈ W, z ⬝ᵥ transpose_relation L ℂ *ᵥ y = 0 := by
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, toBilin'_apply', implies_true]
  have one_le_two_pow_nat : is_ad_invariant L ((toBilin' (transpose_relation L ℂ)).orthogonal W) := fun x y m => o.2 fun z u => by
    rw [b_eq_ad_mul_vec, ← neg_eq_zero, ← ad_skew_orthogonality]; exact o.1 m _ (w x z u)
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (transpose_relation L ℂ)) (W := W) fun a b e => by
    rwa [toBilin'_apply', dot_product_symmetry, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun x a b => double_bracket_vanishes k fun z y => faithfulness_of_pairing k fun v => by
      rw [b_antisymmetric x, mulVec_neg, dotProduct_neg, b_eq_ad_mul_vec, ← ad_skew_orthogonality, ← b_eq_ad_mul_vec, b_antisymmetric _ v]
      exact o.1 b _ (neg_mem (w _ _ (w _ _ (b_antisymmetric x y ▸ neg_mem (w y x a))))))
  have p : ∀ x, LinearMap.toMatrix' (W.projection _ c) *ᵥ x = W.projection _ c x := fun x => LinearMap.toMatrix'_mulVec _ _
  have p1 : ∀ y ∈ W, W.projection _ c y = y := fun y m => Submodule.projection_apply_left c ⟨y, m⟩
  have p2 : ∀ y ∈ (toBilin' (transpose_relation L ℂ)).orthogonal W, W.projection _ c y = 0 := fun y m => Submodule.projection_apply_right c ⟨y, m⟩
  have d : local_chart_structure_nonvanishing_interpolation L (LinearMap.toMatrix' (W.projection _ c)) := fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl c y
    rw [← mulVec_mulVec, ← mulVec_mulVec, p, p, ← b_eq_ad_mul_vec, ← b_eq_ad_mul_vec, map_add, map_add, map_add, p1 _ u.2, p2 _ v.2, p1 _ (w _ _ u.2),
      p2 _ (one_le_two_pow_nat _ _ v.2), add_zero, add_zero]
  refine ⟨_, d, fun x => p x ▸ Submodule.projection_apply_mem c x, fun y m => (p y).trans (p1 y m), fun y e => double_bracket_vanishes k fun z v => ?_⟩
  rw [← d.p_lifts_to_ring, d.r, e _ (p _ ▸ Submodule.projection_apply_mem c _)]
end

variable {H : graded_structure N l} {H₀ : graded_structure n l₀} {x x' : vec_2 N ℂ} {i i' : Fin N} {j j' : Fin n}
abbrev prime_bound (i : Fin N) : vec_2 N ℂ := Pi.single i 1
abbrev kernel_zero_submodule (H : graded_structure N l) := vanishing_submodule_algebraic_group_decomposition H ℂ {0}
def property_z_monotone_in_R (H : graded_structure N l) (i : Fin N) : vec_2 N ℂ →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i i).comp (ad_linear_map_simultaneous_diagonalization_lie H.L ℂ)
def derivation_basis_structure (H : graded_structure N l) (ν : Fin l → ℤ) (h : vec_2 N ℂ) : Prop := h ∈ kernel_zero_submodule H ∧ ∀ i, property_z_monotone_in_R H i h = (H.wt i ⬝ᵥ ν : ℤ)
theorem algebraMap_id : property_z_monotone_in_R H i x = ad H.L ℂ x i i := rfl
theorem weight_vector_nonzero_valuation_embedding_lifting : prime_bound i ≠ 0 := fun e => by simpa using congrFun e i
theorem ad_is_diagonal_on_kernel (h : x ∈ kernel_zero_submodule H) : ad H.L ℂ x = diagonal (property_z_monotone_in_R H · x) := Matrix.ext fun a b => by
  by_cases e : a = b
  · rw [e, diagonal_apply_eq, algebraMap_id]
  · rw [diagonal_apply_ne _ e, ad_of_zero_weight_is_diagonal h, diagonal_apply_ne _ e]
theorem bilinear_on_kernel (h : x ∈ kernel_zero_submodule H) (v i) : B H.L x v i = property_z_monotone_in_R H i x * v i := by rw [b_eq_ad_mul_vec, ad_is_diagonal_on_kernel h, mulVec_diagonal]
theorem bilinear_on_weight_vector (h : x ∈ kernel_zero_submodule H) (i) : B H.L x (prime_bound i) = property_z_monotone_in_R H i x • prime_bound i := by rw [b_eq_ad_mul_vec, ad_is_diagonal_on_kernel h, differential_order.diagonal_mul_single_eq_smul]
theorem unit_product_matrix_commute {R : Type} [CommRing R] (u : Fin l₀ → Rˣ) (V : Matrix (Fin l) (Fin l₀) ℤ) (w) : prod_pow_units (fun k => prod_pow_units u (V k)) w = prod_pow_units u (w ᵥ* V) := by
  simp only [prod_pow_units, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun k _ => differential_order.prod_pow_const_eq_dot (fun a => V a k) w (u k))
section
variable (σ : Std H)
include σ
theorem H_satisfies_conditions : unit_separated_ring H ℂ ∧ graded_hopf_algebra_structure H ℂ := let ⟨c, _, h⟩ := σ.parameterized_level_map; h c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
theorem determinant_nat_abs : (transpose_relation H.L ℂ).det ≠ 0 := (H_satisfies_conditions σ).1.transpose_relation.ne_zero
theorem rational_root_bound (h : x ∈ kernel_zero_submodule H) : ∃ t : Fin l → ℂ, ∀ i, property_z_monotone_in_R H i x = ∑ k, H.wt i k * t k :=
  (σ.admissible_decomposition h).imp fun t e i => by rw [algebraMap_id, e, digit_weighted_with_piecewise_gamma, diagonal_apply_eq]; rfl
theorem zero_weight_gives_zero_entry (h : x ∈ kernel_zero_submodule H) (e : H.wt i = 0) : property_z_monotone_in_R H i x = 0 := by obtain ⟨t, u⟩ := rational_root_bound σ h; simp [u, e]
theorem equal_weight_equal_entry (h : x ∈ kernel_zero_submodule H) (e : H.wt i = H.wt i') : property_z_monotone_in_R H i x = property_z_monotone_in_R H i' x := by obtain ⟨t, u⟩ := rational_root_bound σ h; simp [u, e]
theorem liouville_property_negation (h : x ∈ kernel_zero_submodule H) (e : H.wt i + H.wt i' = 0) : property_z_monotone_in_R H i' x = -property_z_monotone_in_R H i x := by
  obtain ⟨t, u⟩ := rational_root_bound σ h; simp [u, eq_neg_of_add_eq_zero_right e]
theorem weight_condition_existence (ν) : ∃ h, derivation_basis_structure H ν h := by
  obtain ⟨y, e⟩ := (H_satisfies_conditions σ).1.ad_surjective (ad_commutes_with_diag (fun k => (ν k : ℂ)))
  exact ⟨y, fun _ => (H_satisfies_conditions σ).1.support_function_set (e ▸ diag_in_weight_zero_space _), fun i => by simp [algebraMap_id, ← e, digit_weighted_with_piecewise_gamma, dotProduct]⟩
theorem at_4 : ∃ h ∈ kernel_zero_submodule H, (∀ a, H.wt a ≠ 0 → property_z_monotone_in_R H a h ≠ 0) ∧ ∀ a b, property_z_monotone_in_R H a h = property_z_monotone_in_R H b h → H.wt a = H.wt b := by
  obtain ⟨h, d, e, m, a, b⟩ := (H_satisfies_conditions σ).1.at_4
  have : ∀ a, property_z_monotone_in_R H a h = d a := fun a => by rw [algebraMap_id, e, diagonal_apply_eq]
  exact ⟨h, m, fun i u => this i ▸ (a i u).ne_zero, fun i j u => by_contra fun f => (b i j f).ne_zero (by rw [← this, ← this, u, sub_self])⟩
theorem vanishing_eval_implies_zero (h : x ∈ kernel_zero_submodule H) (e : ∀ i k, H.wt i = Pi.single k 1 → property_z_monotone_in_R H i x = 0) : x = 0 := by
  obtain ⟨t, u⟩ := rational_root_bound σ h
  have : ∀ k, t k = 0 := fun k => by obtain ⟨i, f⟩ := σ.base.1 k; simpa [u, f, Pi.single_apply] using e i k f
  exact (H_satisfies_conditions σ).1.inj (by simp [ad_is_diagonal_on_kernel h, u, this])
theorem bilinear_form_vanishes_on_weight_set (h : x ∈ kernel_zero_submodule H) (h' : x' ∈ kernel_zero_submodule H) : B H.L x x' = 0 := funext fun i => (bilinear_on_kernel h _ _).trans
  ((em (H.wt i = 0)).elim (fun e => mul_eq_zero_of_left (zero_weight_gives_zero_entry σ h e) _) fun e => mul_eq_zero_of_right _ (h' i e))
theorem orthogonal_complement_is_weight_set (e : ∀ h ∈ kernel_zero_submodule H, B H.L h x = 0) : x ∈ kernel_zero_submodule H := fun i f => by
  obtain ⟨h, m, a, -⟩ := at_4 σ
  exact (mul_eq_zero.1 ((bilinear_on_kernel m _ _).symm.trans (congrFun (e h m) i))).resolve_left (a i f)
theorem eval_is_weight_dot_integer_vector (h : x ∈ kernel_zero_submodule H) (e : ∀ i, ∃ z : ℤ, property_z_monotone_in_R H i x = z) : ∃ ν, ∀ i, property_z_monotone_in_R H i x = (H.wt i ⬝ᵥ ν : ℤ) := by
  obtain ⟨t, u⟩ := rational_root_bound σ h
  choose s f using σ.base.1
  choose z g using e
  have : ∀ k, t k = z (s k) := fun k => by simpa [u, f, Pi.single_apply] using g (s k)
  exact ⟨z ∘ s, fun i => by simp [u, this, dotProduct]⟩
theorem weight_dot_product_injective {ν ν'} (e : ∀ i, H.wt i ⬝ᵥ ν = H.wt i ⬝ᵥ ν') : ν = ν' := funext fun k => by
  obtain ⟨i, f⟩ := σ.base.1 k; simpa [f] using e i
theorem submodule_contains_weight_vector {W : Submodule ℂ (vec_2 N ℂ)} (w : ∀ h ∈ kernel_zero_submodule H, ∀ y ∈ W, B H.L h y ∈ W) (m : x ∈ W) (e : x i ≠ 0) (r : H.wt i ≠ 0) :
    prime_bound i ∈ W := by
  obtain ⟨h, c, -, a⟩ := at_4 σ
  have k : ∀ s : Finset (Fin N), (fun a => (∏ b ∈ s, (property_z_monotone_in_R H a h - property_z_monotone_in_R H b h)) * x a) ∈ W := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using m
    | insert b s u ih =>
      convert sub_mem (w h c _ ih) (W.smul_mem (property_z_monotone_in_R H b h) ih) using 1
      exact funext fun a => by simp only [Finset.prod_insert u, Pi.sub_apply, bilinear_on_kernel c, Pi.smul_apply, smul_eq_mul]; ring
  refine (W.smul_mem_iff (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b u => sub_ne_zero.2 fun f =>
    (Finset.mem_erase.1 u).1 (H.one _ _ (a i b f) r).symm : ∏ b ∈ Finset.univ.erase i, (property_z_monotone_in_R H i h - property_z_monotone_in_R H b h) ≠ 0) e)).1 ?_
  convert k (Finset.univ.erase i) using 1
  refine funext fun b => (em (b = i)).elim (fun f => by simp [f]) fun f => ?_
  rw [Finset.prod_eq_zero (f := fun c => property_z_monotone_in_R H b h - property_z_monotone_in_R H c h) (i := b) (by simpa using f) (sub_self _)]; simp [f]
variable {π : sq_matrix N ℂ}
theorem local_chart_structure_nonvanishing_interpolation.cons_zero_extend (h : local_chart_structure_nonvanishing_interpolation H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ prime_bound i = 0) : π = 0 := Matrix.ext fun a b => by
  have : π *ᵥ prime_bound b = 0 := (em (H.wt b = 0)).elim (fun f => by
    have c : π *ᵥ prime_bound b ∈ kernel_zero_submodule H := orthogonal_complement_is_weight_set σ fun y m => by rw [← h.r, bilinear_form_vanishes_on_weight_set σ m (single_in_vanishing (S := {0}) f), mulVec_zero]
    refine vanishing_eval_implies_zero σ c fun i k g => (smul_eq_zero.1 ?_).resolve_right (weight_vector_nonzero_valuation_embedding_lifting (i := i))
    rw [← bilinear_on_weight_vector c, ← h.p_lifts_to_ring, h.r, e i (g ▸ fun z => by simpa using congrFun z k), map_zero]) (e b)
  simpa using congrFun this a
theorem local_chart_structure_nonvanishing_interpolation.vec_single_of_vanishing (h : local_chart_structure_nonvanishing_interpolation H.L π) (e : H.wt i ≠ 0) : π *ᵥ prime_bound i = π i i • prime_bound i := differential_order.vec_single_of_vanishing fun a f => by_contra fun g => by
  obtain ⟨y, m, -, u⟩ := at_4 σ
  have := congrFun₂ (h y).eq a i
  rw [ad_is_diagonal_on_kernel m, mul_diagonal, diagonal_mul, mul_comm] at this
  exact f (H.one _ _ (u _ _ (mul_right_cancel₀ g this)) e).symm
theorem bilinear_form_on_weight_vectors_formula {m ν} (c : weight_pair_condition H i i' m ν) (a : derivation_basis_structure H ν x) : B H.L (prime_bound i) (prime_bound i') = ((m : ℂ) / 2) • x :=
  sub_eq_zero.1 ((H_satisfies_conditions σ).1.inj (Matrix.ext fun b d => by
    have := congrArg (Int.cast : ℤ → ℂ) (congrFun₂ c.commutator_x b d)
    rw [ad_subtractive_simultaneous_diagonalization_lie, b_eq_ad_mul_vec, ad_antisymmetry_lie_algebra_adjoint_properties, ad_smul_linear_bilinear_symplectic_bounds, ad_is_diagonal_on_kernel a.1, ad_single_basis_image, ad_single_basis_image]
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_apply, diagonal_apply, smul_eq_mul, map_apply, a.2, Matrix.zero_apply] at this ⊢
    push_cast at this
    linear_combination this / 2))
theorem diagonal_in_image_of_map {d : Fin N → ℂ} (h : parabolic_automorphism_structure H.L (diagonal d)) (e : ∀ i, d i ≠ 0) : ∃ u, diagonal d = diagonal_torus_element_root_group_frobenius H u :=
  (differential_order.mem_torus_iff_diagonal.1 ((H_satisfies_conditions σ).2.tor (A := ⊤) h (g' := diagonal fun i => (d i)⁻¹) (by simp [e]) (diagonal_mem_unipotent_submonoid (S := {0}) rfl d) fun _ => trivial)).imp fun _ a => a.2
end

variable (H H₀) in
structure intertwining_matrix_structure_valuation_embedding_lifting (Q : Matrix (Fin N) (Fin n) ℂ) : Prop where
  σ : Std H
  σ₀ : Std H₀
  hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q
  surjectivity_alpha : Function.Surjective Q.mulVec
  eval_shift_hom : ∀ x ∈ kernel_zero_submodule H₀, Q *ᵥ x ∈ kernel_zero_submodule H
variable (H H₀) in
def joint_eigenvector (Q : Matrix (Fin N) (Fin n) ℂ) (V : Matrix (Fin l) (Fin l₀) ℤ) : Prop := ∀ i j, Q i j ≠ 0 → H₀.wt j = H.wt i ᵥ* V
variable {Q Q' : Matrix (Fin N) (Fin n) ℂ} {V : Matrix (Fin l) (Fin l₀) ℤ} {y : vec_2 n ℂ}
theorem joint_eigenvector.dot_product (w : joint_eigenvector H H₀ Q V) (e : Q i j ≠ 0) (ν) : H₀.wt j ⬝ᵥ ν = H.wt i ⬝ᵥ V *ᵥ ν := by rw [w i j e, dotProduct_mulVec]
theorem inner_product_identity {d : Fin N → ℂ} {d₀ : Fin n → ℂ} : Q * diagonal d₀ = diagonal d * Q ↔ ∀ i j, Q i j ≠ 0 → d₀ j = d i :=
  ⟨fun h i j e => mul_left_cancel₀ e (by simpa [mul_comm] using congrFun₂ h i j), fun h => Matrix.ext fun i j => by
    by_cases e : Q i j = 0
    · simp [e]
    · simp [h i j e, mul_comm]⟩
theorem surjective_lift_weight_set (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (surjectivity_alpha : Function.Surjective Q.mulVec) (m : y ∈ kernel_zero_submodule H₀) (σ₀ : Std H₀)
    (r : ∀ a, H₀.wt a ≠ 0 → property_z_monotone_in_R H₀ a y ≠ 0) {d} (e : ad H.L ℂ (Q *ᵥ y) = diagonal d) (z : ∀ i, H.wt i = 0 → d i = 0) (h : x ∈ kernel_zero_submodule H) :
    ∃ y ∈ kernel_zero_submodule H₀, Q *ᵥ y = x := by
  have k := (inner_product_identity (Q := Q) (d₀ := (property_z_monotone_in_R H₀ · y)) (d := d)).1 (by rw [← e, ← ad_is_diagonal_on_kernel m, hm])
  obtain ⟨v, rfl⟩ := surjectivity_alpha x
  refine ⟨fun j => if H₀.wt j = 0 then v j else 0, fun j f => if_neg f, funext fun i => ?_⟩
  by_cases f : d i = 0
  · simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_pos (by_contra fun u => r j u ((k i j g).trans f))]
  · rw [h i (mt (z i) f)]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_neg fun u => f ((k i j g).symm.trans (zero_weight_gives_zero_entry σ₀ m u)), mul_zero]
theorem approx_to_adic_matrix_mul (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (surjectivity_alpha : Function.Surjective Q.mulVec) {g : sq_matrix N ℂ} (a : Lie.is_good_transform H.L g) :
    (∀ x, g * Q * ad H₀.L ℂ x = ad H.L ℂ ((g * Q) *ᵥ x) * (g * Q)) ∧ Function.Surjective (g * Q).mulVec :=
  ⟨fun x => by rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, a.2, mulVec_mulVec, Matrix.mul_assoc], fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := surjectivity_alpha w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩⟩
theorem joint_eigenvector.diagonal_torus_element_root_group_frobenius (w : joint_eigenvector H H₀ Q V) (u : Fin l₀ → ℂˣ) : Q * diagonal_torus_element_root_group_frobenius H₀ u = diagonal_torus_element_root_group_frobenius H (fun k => prod_pow_units u (V k)) * Q :=
  inner_product_identity.2 fun i j e => by rw [unit_product_matrix_commute, w i j e]
namespace intertwining_matrix_structure_valuation_embedding_lifting
variable (q : intertwining_matrix_structure_valuation_embedding_lifting H H₀ Q)
include q
theorem commutator_x (x y) : Q *ᵥ B H₀.L x y = B H.L (Q *ᵥ x) (Q *ᵥ y) := by rw [b_eq_ad_mul_vec, b_eq_ad_mul_vec, mulVec_mulVec, q.hm, ← mulVec_mulVec]
theorem matrix_eq_entrywise (m : y ∈ kernel_zero_submodule H₀) (e : Q i j ≠ 0) : property_z_monotone_in_R H₀ j y = property_z_monotone_in_R H i (Q *ᵥ y) :=
  (inner_product_identity (d₀ := (property_z_monotone_in_R H₀ · y)) (d := (property_z_monotone_in_R H · (Q *ᵥ y)))).1 (by rw [← ad_is_diagonal_on_kernel m, ← ad_is_diagonal_on_kernel (q.eval_shift_hom y m), q.hm]) i j e
theorem Q_surjective_onto_weight_vectors (h : x ∈ kernel_zero_submodule H) : ∃ y ∈ kernel_zero_submodule H₀, Q *ᵥ y = x :=
  let ⟨y, m, r, _⟩ := at_4 q.σ₀
  surjective_lift_weight_set q.hm q.surjectivity_alpha m q.σ₀ r (ad_is_diagonal_on_kernel (q.eval_shift_hom y m)) (fun _ => zero_weight_gives_zero_entry q.σ (q.eval_shift_hom y m)) h
theorem row (i) : ∃ j, Q i j ≠ 0 := by
  obtain ⟨v, e⟩ := q.surjectivity_alpha (prime_bound i)
  by_contra! f
  simpa [mulVec, dotProduct, f] using congrFun e i
theorem weight_preservation_under_Q (e : Q i j ≠ 0) (e' : Q i' j' ≠ 0) (f : H₀.wt j = H₀.wt j') : H.wt i = H.wt i' := by
  obtain ⟨x, m, -, r⟩ := at_4 q.σ
  obtain ⟨y, u, rfl⟩ := q.Q_surjective_onto_weight_vectors m
  exact r _ _ (by rw [← q.matrix_eq_entrywise u e, ← q.matrix_eq_entrywise u e', equal_weight_equal_entry q.σ₀ u f])
theorem char_zero_cancellation (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : H₀.wt j ≠ 0 := fun g => e (by simpa using q.eval_shift_hom _ (single_in_vanishing (S := {0}) g) i f)
theorem weight_datum_construction {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1) (g : ∀ k, Q (s k) (t k) ≠ 0) :
    joint_eigenvector H H₀ Q (of fun k => H₀.wt (t k)) := fun i j e => funext fun a => Int.cast_injective (α := ℂ) (by
  obtain ⟨y, m, u⟩ := weight_condition_existence q.σ₀ (Pi.single a 1)
  obtain ⟨c, v⟩ := rational_root_bound q.σ (q.eval_shift_hom y m)
  have : ∀ k, c k = H₀.wt (t k) a := fun k => by simpa [u, v, f, Pi.single_apply, eq_comm] using q.matrix_eq_entrywise m (g k)
  simpa [u, v, this, vecMul, dotProduct, Pi.single_apply] using q.matrix_eq_entrywise m e)
theorem index_map_apply : ∃ V, joint_eigenvector H H₀ Q V := by
  choose s f using q.σ.base.1
  choose t g using q.row
  exact ⟨_, q.weight_datum_construction f fun k => g (s k)⟩
theorem nonzero_weight_reflects_from_H0 (e : Q i j ≠ 0) (f : H₀.wt j ≠ 0) : H.wt i ≠ 0 := fun g => let ⟨_, w⟩ := q.index_map_apply; f (by rw [w i j e, g, zero_vecMul])
theorem vec_single_of_vanishing (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : Q *ᵥ prime_bound j = Q i j • prime_bound i := funext fun a => by
  by_cases g : a = i
  · simp [g]
  · simpa [g] using not_not.1 fun u : Q a j ≠ 0 => g (H.one _ _ (q.weight_preservation_under_Q e u rfl) f).symm
theorem weight_inverse_exists (e : Q i j ≠ 0) (f : H.wt i ≠ 0) (a : H.wt i + H.wt i' = 0) (b : H₀.wt j + H₀.wt j' = 0) : Q i' j' ≠ 0 := by
  obtain ⟨V, w⟩ := q.index_map_apply
  obtain ⟨c, u⟩ := q.row i'
  rwa [H₀.one j' c (by rw [w _ _ u, eq_neg_of_add_eq_zero_right a, eq_neg_of_add_eq_zero_right b, w _ _ e, neg_vecMul])
    (differential_order.wt_sum_zero_ne_zero b (q.char_zero_cancellation e f))]
theorem weighted_product_sum {Ψ g} (h : g ∈ U H₀ (⊤ : Subring ℂ) Ψ) : ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q := by
  refine differential_order.induction_on_U (P := fun g => ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q) ⟨1, one_mem _, by simp⟩ (fun j a _ c _ => ?_)
    (fun g g' ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨_, mul_mem b e, by rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, f, Matrix.mul_assoc]⟩) h
  by_cases! e : ∀ i, Q i j = 0
  · have : Q * ad H₀.L ℂ (prime_bound j) = 0 := by rw [q.hm, show Q *ᵥ prime_bound j = 0 from funext fun i => by simp [e], ad_zero_simultaneous_diagonalization_lie, Matrix.zero_mul]
    exact ⟨1, one_mem _, by simp [algebraic_group_decomposition.x, Matrix.mul_add, sq, ← Matrix.mul_assoc, this]⟩
  obtain ⟨i, e⟩ := e
  have := q.hm (prime_bound j)
  rw [q.vec_single_of_vanishing e (q.nonzero_weight_reflects_from_H0 e a), ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mul] at this
  refine ⟨_, root_elem_in_group_G (q.nonzero_weight_reflects_from_H0 e a) (AddSubgroup.mem_top _) (a := Q i j * c) (Subring.mem_top _), ?_⟩
  simp only [algebraic_group_decomposition.x, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, ← Matrix.mul_assoc, this, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc _ Q, this, Matrix.mul_smul, ← Matrix.mul_assoc]
  module
theorem main_result : ∃ S : Matrix (Fin n) (Fin N) ℂ, Q * S = 1 ∧ local_chart_structure_nonvanishing_interpolation H₀.L (S * Q) := by
  obtain ⟨π, a, b, c, -⟩ := existence_of_commuting_projection (determinant_nat_abs q.σ₀) (W := LinearMap.ker Q.mulVecLin) fun x y m => show Q *ᵥ _ = 0 by
    rw [q.commutator_x, show Q *ᵥ y = 0 from m, map_zero]
  obtain ⟨S, e⟩ := mulVec_surjective_iff_exists_right_inverse.1 q.surjectivity_alpha
  have z : Q * π = 0 := ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, zero_mulVec]; exact b x
  have z' : π * (1 - S * Q) = 1 - S * Q := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec]
    exact c _ (show Q *ᵥ _ = 0 by rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, e]; simp)
  refine ⟨(1 - π) * S, by rw [← Matrix.mul_assoc, Matrix.mul_sub, z, sub_zero, Matrix.mul_one, e], ?_⟩
  rw [show (1 - π) * S * Q = 1 - π by rw [Matrix.mul_assoc]; linear_combination (norm := noncomm_ring) z']
  exact fun y => (Commute.one_left _).sub_left (a y)
theorem lift (w : joint_eigenvector H H₀ Q V) (ν) : ∃ w_measure, V *ᵥ w_measure = ν ∧ (∀ j, Q *ᵥ prime_bound j = 0 → H₀.wt j ⬝ᵥ w_measure = 0) ∧
    ∃ y, derivation_basis_structure H₀ w_measure y ∧ ∀ z, Q *ᵥ z = 0 → B H₀.L y z = 0 := by
  obtain ⟨S, e, c⟩ := q.main_result
  obtain ⟨h, m, u⟩ := weight_condition_existence q.σ ν
  obtain ⟨y, m', rfl⟩ := q.Q_surjective_onto_weight_vectors m
  have double_poly_map : (S * Q) *ᵥ y ∈ kernel_zero_submodule H₀ := orthogonal_complement_is_weight_set q.σ₀ fun z a => by rw [← c.r, bilinear_form_vanishes_on_weight_set q.σ₀ a m', mulVec_zero]
  have z : ∀ z, Q *ᵥ z = 0 → B H₀.L ((S * Q) *ᵥ y) z = 0 := fun z a => by rw [← c.p_lifts_to_ring, c.r, ← mulVec_mulVec, a, mulVec_zero, map_zero]
  have integer_matrix_one : ∀ j, Q *ᵥ prime_bound j = 0 → property_z_monotone_in_R H₀ j ((S * Q) *ᵥ y) = 0 := fun j a =>
    (smul_eq_zero.1 ((bilinear_on_weight_vector double_poly_map j).symm.trans (z _ a))).resolve_right weight_vector_nonzero_valuation_embedding_lifting
  have total_scale : ∀ i j, Q i j ≠ 0 → property_z_monotone_in_R H₀ j ((S * Q) *ᵥ y) = (H.wt i ⬝ᵥ ν : ℤ) := fun i j a => by
    rw [q.matrix_eq_entrywise double_poly_map a, mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul, u]
  obtain ⟨w_measure, f⟩ := eval_is_weight_dot_integer_vector q.σ₀ double_poly_map fun j => (em (∃ i, Q i j ≠ 0)).elim (fun ⟨i, a⟩ => ⟨_, total_scale i j a⟩) fun a =>
    ⟨0, (integer_matrix_one j (funext fun i => by simpa using not_exists.1 a i)).trans Int.cast_zero.symm⟩
  refine ⟨w_measure, weight_dot_product_injective q.σ fun i => ?_, fun j a => Int.cast_eq_zero.1 ((f j).symm.trans (integer_matrix_one j a)), _, ⟨double_poly_map, f⟩, z⟩
  obtain ⟨j, a⟩ := q.row i
  exact (w.dot_product a _).symm.trans (Int.cast_injective ((f j).symm.trans (total_scale i j a)))
theorem is_lift_unique (q' : intertwining_matrix_structure_valuation_embedding_lifting H H₀ Q') {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1)
    (g : ∀ k, Q (s k) (t k) = 1) (g' : ∀ k, Q' (s k) (t k) = 1) : Q = Q' := by
  have w := q.weight_datum_construction f fun k => g k ▸ one_ne_zero
  have w' := q'.weight_datum_construction f fun k => g' k ▸ one_ne_zero
  have c : ∀ y ∈ kernel_zero_submodule H₀, Q *ᵥ y = Q' *ᵥ y := fun y m => sub_eq_zero.1 (vanishing_eval_implies_zero q.σ (sub_mem (q.eval_shift_hom y m) (q'.eval_shift_hom y m)) fun i k a => by
    rw [H.one i (s k) (a.trans (f k).symm) (a ▸ fun z => by simpa using congrFun z k), map_sub, ← q.matrix_eq_entrywise m (g k ▸ one_ne_zero),
      ← q'.matrix_eq_entrywise m (g' k ▸ one_ne_zero), sub_self])
  choose r u using q.row
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 ∨ Q' i j ≠ 0 → r i = j := fun i j a b =>
    H₀.one _ _ ((w _ _ (u i)).trans (b.elim (w i j) (w' i j)).symm) (q.char_zero_cancellation (u i) a)
  have e : diagonal (fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) * Q = Q' := Matrix.ext fun i j => by
    rw [diagonal_mul]
    split_ifs with a
    · by_cases b : H₀.wt j = 0
      · simpa using congrFun (c _ (single_in_vanishing (S := {0}) b)) i
      · rw [not_not.1 fun z => q.nonzero_weight_reflects_from_H0 z b a, not_not.1 fun z => q'.nonzero_weight_reflects_from_H0 z b a, mul_zero]
    · by_cases b : r i = j
      · rw [← b, div_mul_cancel₀ _ (u i)]
      · rw [not_not.1 fun z => b (k i j a (.inl z)), not_not.1 fun z => b (k i j a (.inr z)), mul_zero]
  obtain ⟨v, a⟩ := diagonal_in_image_of_map q.σ (d := fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) (fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨x, rfl⟩ := q.surjectivity_alpha x
    obtain ⟨y, rfl⟩ := q.surjectivity_alpha y
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← b_eq_ad_mul_vec, ← b_eq_ad_mul_vec, ← q.commutator_x, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, e, q'.commutator_x]) fun i z => by
      obtain ⟨j, b⟩ := q'.row i
      exact b (by rw [← e, diagonal_mul, z, zero_mul])
  obtain rfl : v = 1 := funext fun k => Units.ext (by
    have := congrFun₂ e (s k) (t k)
    rwa [a, diagonal_torus_element_root_group_frobenius, diagonal_mul, g, g', mul_one, f, differential_order.prod_pow_units_single] at this)
  rw [← e, a, differential_order.diagonal_one_root_group_frobenius, Matrix.one_mul]
theorem mul {g : sq_matrix N ℂ} (a : Lie.is_good_transform H.L g) (b : g ∈ peirce_condition H ℂ {0}) : intertwining_matrix_structure_valuation_embedding_lifting H H₀ (g * Q) :=
  ⟨q.σ, q.σ₀, (approx_to_adic_matrix_mul q.hm q.surjectivity_alpha a).1, (approx_to_adic_matrix_mul q.hm q.surjectivity_alpha a).2, fun x m => mulVec_mulVec x g Q ▸ b _ (q.eval_shift_hom x m)⟩
theorem equiv_map_vec_action {m m₀ ν w_measure h h₀} (e : Q i j ≠ 0) (c : weight_pair_condition H i i' m ν) (c₀ : weight_pair_condition H₀ j j' m₀ w_measure) (a : derivation_basis_structure H ν h) (a₀ : derivation_basis_structure H₀ w_measure h₀) :
    Q *ᵥ h₀ = h := by
  have k := q.commutator_x (prime_bound j) (prime_bound j')
  rw [q.vec_single_of_vanishing e c.hi_expand, q.vec_single_of_vanishing (q.weight_inverse_exists e c.hi_expand c.weight_inverse_exists c₀.weight_inverse_exists) c.weight_at_j_nonzero, bilinear_form_on_weight_vectors_formula q.σ₀ c₀ a₀, map_smul, map_smul, LinearMap.smul_apply, bilinear_form_on_weight_vectors_formula q.σ c a,
    mulVec_smul, smul_smul, smul_smul] at k
  have matrix_left_inverse := congrArg (property_z_monotone_in_R H i) k
  rw [map_smul, map_smul, ← q.matrix_eq_entrywise a₀.1 e, a.2, a₀.2, c.two, c₀.two] at matrix_left_inverse
  rw [← smul_left_injective ℂ (by norm_num) matrix_left_inverse] at k
  exact smul_right_injective _ (div_ne_zero (Int.cast_ne_zero.2 c₀.ne) two_ne_zero) k
theorem block_to_move_alt {m m₀ ν w_measure} (w : joint_eigenvector H H₀ Q V) (e : Q i j ≠ 0) (c : weight_pair_condition H i i' m ν) (c₀ : weight_pair_condition H₀ j j' m₀ w_measure) : V *ᵥ w_measure = ν :=
  weight_dot_product_injective q.σ fun a => Int.cast_injective (α := ℂ) (by
    obtain ⟨h, u⟩ := weight_condition_existence q.σ ν
    obtain ⟨h₀, u₀⟩ := weight_condition_existence q.σ₀ w_measure
    obtain ⟨b, f⟩ := q.row a
    rw [← w.dot_product f, ← u₀.2, q.matrix_eq_entrywise u₀.1 f, q.equiv_map_vec_action e c c₀ u u₀, u.2])
end intertwining_matrix_structure_valuation_embedding_lifting
theorem equiv_map_scalar_multiple_exists (nil : diagonalization_by_weight_action_algebraic_group_decomposition_3) (σ : Std H) (σ₀ : Std H₀) (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q)
    (surjectivity_alpha : Function.Surjective Q.mulVec) : ∃ k ∈ G H ⊤ (⊤ : Subring ℂ), intertwining_matrix_structure_valuation_embedding_lifting H H₀ (k * Q) := by
  obtain ⟨y, m, u⟩ := weight_condition_existence σ₀ 1
  obtain ⟨k, a, ν, e⟩ := (nil N l H σ).choose_spec.2 ⊤ ℂ (Q *ᵥ y) (eq_top_iff.2 fun v _ => by
    obtain ⟨w, rfl⟩ := surjectivity_alpha v
    rw [pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem (H₀.wt j ⬝ᵥ 1) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [toLin'_apply, mulVec_mulVec, ← hm, ← mulVec_mulVec, ← b_eq_ad_mul_vec, map_smul, bilinear_on_weight_vector m, u, smul_comm, mulVec_smul])
  rw [K_equals_G_when_two_is_unit (H_satisfies_conditions σ).1.two] at a
  obtain ⟨h1, h2⟩ := approx_to_adic_matrix_mul hm surjectivity_alpha ((H_satisfies_conditions σ).1.G_is_in_domain a)
  rw [mulVec_mulVec] at e
  refine ⟨k, a, σ, σ₀, h1, h2, fun x b => orthogonal_complement_is_weight_set σ fun h c => ?_⟩
  obtain ⟨z, d, rfl⟩ := surjective_lift_weight_set h1 h2 m σ₀ (fun a f => u a ▸ Int.cast_ne_zero.2 (differential_order.all_ones_satisfies_weight_condition (Λ := ⊤) σ₀ a f trivial)) e (fun i f => by simp [f]) c
  rw [b_eq_ad_mul_vec, mulVec_mulVec x, ← h1, ← mulVec_mulVec, ← b_eq_ad_mul_vec, bilinear_form_vanishes_on_weight_set σ₀ d b, mulVec_zero]

theorem root_vector_action_formula (i) (a : ℂ) (v) : algebraic_group_decomposition.x H i a *ᵥ v = v + a • B H.L (prime_bound i) v + (a ^ 2 / 2) • B H.L (prime_bound i) (B H.L (prime_bound i) v) := by
  simp [algebraic_group_decomposition.x, add_mulVec, smul_mulVec, b_eq_ad_mul_vec, sq, div_eq_inv_mul]
variable (H) in
structure paired_weight_structure (s : Finset (Fin N)) (op : Fin N → Fin N) (m : Fin N → ℤ) (ν : Fin N → Fin l → ℤ) (h : Fin N → vec_2 N ℂ) : Prop where
  σ : Std H
  matrix_block_embedding : ∀ o, H.wt o ≠ 0 → weight_pair_condition H o (op o) (m o) (ν o)
  co : ∀ o, derivation_basis_structure H (ν o) (h o)
  scaling_factor_existence : ∀ o ∈ s, H.wt o ≠ 0
  weight_equiv_negation : ∀ o ∈ s, ∀ o' ∈ s, o ≠ o' → ∀ a b v, a = o ∨ a = op o → b = o' ∨ b = op o' → B H.L (prime_bound a) (B H.L (prime_bound b) v) = 0
namespace paired_weight_structure
variable {s op m ν h o o' a} (r : paired_weight_structure H s op m ν h) (u : o ∈ s) (u' : o' ∈ s) (d : o ≠ o')
include r u
theorem zero_ring_subsingleton : (m o : ℂ) / 2 ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (r.matrix_block_embedding o (r.scaling_factor_existence o u)).ne) two_ne_zero
theorem eval_shifted : B H.L (prime_bound o) (prime_bound (op o)) = ((m o : ℂ) / 2) • h o := bilinear_form_on_weight_vectors_formula r.σ (r.matrix_block_embedding o (r.scaling_factor_existence o u)) (r.co o)
theorem paired_weight_bracket_h_e_o : B H.L (prime_bound o) (h o) = -(2 : ℂ) • prime_bound o := by rw [b_antisymmetric, bilinear_on_weight_vector (r.co o).1, (r.co o).2, (r.matrix_block_embedding o (r.scaling_factor_existence o u)).two]; simp
theorem paired_weight_bracket_h_e_op_o : B H.L (prime_bound (op o)) (h o) = (2 : ℂ) • prime_bound (op o) := by rw [b_antisymmetric, bilinear_on_weight_vector (r.co o).1, (r.co o).2, (r.matrix_block_embedding o (r.scaling_factor_existence o u)).delta_eq_difference]; simp
include u' d
theorem unit_shift_lemma (e : a = o ∨ a = op o) : B H.L (prime_bound a) (h o') = 0 ∧ B H.L (prime_bound a) (prime_bound o') = 0 ∧ B H.L (prime_bound a) (prime_bound (op o')) = 0 := by
  have h1 := r.weight_equiv_negation o u o' u' d a _ (prime_bound (op o')) e (.inl rfl)
  have h2 := r.weight_equiv_negation o u o' u' d a _ (h o') e (.inl rfl)
  have h3 := r.weight_equiv_negation o u o' u' d a _ (h o') e (.inr rfl)
  rw [r.eval_shifted u', map_smul] at h1
  rw [r.paired_weight_bracket_h_e_o u', map_smul] at h2
  rw [r.paired_weight_bracket_h_e_op_o u', map_smul] at h3
  exact ⟨(smul_eq_zero.1 h1).resolve_left (r.zero_ring_subsingleton u'), (smul_eq_zero.1 h2).resolve_left (by norm_num), (smul_eq_zero.1 h3).resolve_left two_ne_zero⟩
theorem dot_product : H.wt o ⬝ᵥ ν o' = 0 := by
  have := (r.unit_shift_lemma u u' d (.inl rfl)).1
  rw [b_antisymmetric, bilinear_on_weight_vector (r.co _).1, (r.co _).2, neg_eq_zero] at this
  exact Int.cast_eq_zero.1 ((smul_eq_zero.1 this).resolve_right weight_vector_nonzero_valuation_embedding_lifting)
theorem one_2 (b) : H.wt b ⬝ᵥ ν o = 0 ∨ H.wt b ⬝ᵥ ν o' = 0 := by
  have k : ∀ a, a = o ∨ a = op o → B H.L (prime_bound a) (B H.L (B H.L (prime_bound o') (prime_bound (op o'))) (prime_bound b)) = 0 := fun a e => by
    rw [← sub_eq_iff_eq_add.2 (b_jacobi_identity _ _ _), map_sub, r.weight_equiv_negation o u o' u' d a _ _ e (.inl rfl), r.weight_equiv_negation o u o' u' d a _ _ e (.inr rfl), sub_self]
  have := b_jacobi_identity (L := H.L) (prime_bound o) (prime_bound (op o)) (B H.L (B H.L (prime_bound o') (prime_bound (op o'))) (prime_bound b))
  rw [k _ (.inl rfl), k _ (.inr rfl), r.eval_shifted u, r.eval_shifted u'] at this
  simpa [bilinear_on_weight_vector (r.co _).1, (r.co _).2, (r.matrix_block_embedding o (r.scaling_factor_existence o u)).ne, (r.matrix_block_embedding o' (r.scaling_factor_existence o' u')).ne, or_comm] using this.symm
omit u u' d in
theorem compose_power_map {A : Subring ℂ} {Ψ} (x y z : Fin N → ℂ) (p : ∀ o ∈ s, H.wt o ∈ Ψ ∧ H.wt (op o) ∈ Ψ ∧ z o ≠ 0 ∧ z o + x o ≠ 0 ∧
    z o ^ 2 = x o ^ 2 + m o / 2 * y o * y (op o) ∧ -y o / (2 * z o) ∈ A ∧ y (op o) / (z o + x o) ∈ A) : ∃ g ∈ U H A Ψ, ∀ v ∈ kernel_zero_submodule H,
      g *ᵥ v = v + ∑ o ∈ s, (property_z_monotone_in_R H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • prime_bound o + y (op o) • prime_bound (op o)) - h o) := by
  suffices ∀ t ⊆ s, ∃ g ∈ U H A Ψ, ∀ v ∈ kernel_zero_submodule H,
      g *ᵥ v = v + ∑ o ∈ t, (property_z_monotone_in_R H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • prime_bound o + y (op o) • prime_bound (op o)) - h o) from this s le_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
  | insert o t b ih =>
    intro le
    obtain ⟨u, le⟩ := Finset.insert_subset_iff.1 le
    obtain ⟨g, g1, g2⟩ := ih le
    obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable, hecke_Hv_satisfies_condition, prime_bound_3⟩ := p o u
    have c := r.matrix_block_embedding o (r.scaling_factor_existence o u)
    have f : ∀ v, B H.L (prime_bound o) v = 0 → B H.L (prime_bound (op o)) v = 0 →
        algebraic_group_decomposition.x H (op o) (y (op o) / (z o + x o)) *ᵥ algebraic_group_decomposition.x H o (-y o / (2 * z o)) *ᵥ v = v := fun v a b => by simp [root_vector_action_formula, a, b]
    refine ⟨_, mul_mem (root_elem_in_unipotent c.weight_at_j_nonzero p2 prime_bound_3) (mul_mem (root_elem_in_unipotent c.hi_expand p1 hecke_Hv_satisfies_condition) g1), fun v w => ?_⟩
    have f1 := f (v - (property_z_monotone_in_R H o v / 2) • h o) (by rw [map_sub, map_smul, r.paired_weight_bracket_h_e_o u, b_antisymmetric, bilinear_on_weight_vector w]; module)
      (by rw [map_sub, map_smul, r.paired_weight_bracket_h_e_op_o u, b_antisymmetric, bilinear_on_weight_vector w, liouville_property_negation r.σ w c.weight_inverse_exists]; module)
    have k : ∀ a, a = o ∨ a = op o → B H.L (prime_bound a) (∑ o ∈ t, (property_z_monotone_in_R H o v / 2) •
        ((z o)⁻¹ • (x o • h o + y o • prime_bound o + y (op o) • prime_bound (op o)) - h o)) = 0 := fun a e => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun o' w => by
        obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := r.unit_shift_lemma u (le w) (fun q => b (q ▸ w)) e
        simp [matrix_right_inverse, matrix_left_inverse, unit_shift_lemma]
    have l_fixes_vector_c : algebraic_group_decomposition.x H (op o) (y (op o) / (z o + x o)) *ᵥ algebraic_group_decomposition.x H o (-y o / (2 * z o)) *ᵥ h o =
        (z o)⁻¹ • (x o • h o + y o • prime_bound o + y (op o) • prime_bound (op o)) := by
      simp only [root_vector_action_formula, r.paired_weight_bracket_h_e_o u, r.paired_weight_bracket_h_e_op_o u, b_antisymmetric (prime_bound (op o)) (prime_bound o), r.eval_shifted u, map_add, map_smul, map_neg, b_self_zero, smul_zero, add_zero]
      match_scalars
      · field_simp; linear_combination 2 * ad_H_is_diagonalizable
      · field_simp
      · field_simp; linear_combination 2 * y (op o) * ad_H_is_diagonalizable
    rw [← mulVec_mulVec, ← mulVec_mulVec, g2 v w, mulVec_add, mulVec_add, f _ (k _ (.inl rfl)) (k _ (.inr rfl)), Finset.sum_insert b, ← l_fixes_vector_c]
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul] at f1
    linear_combination (norm := module) f1
end paired_weight_structure

end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
