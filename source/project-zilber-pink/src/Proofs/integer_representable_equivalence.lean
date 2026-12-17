module

public import Proofs.sigma_type_weighted_sum
public import Proofs.boolean_function_factorization
import Proofs.kernel_divisibility_rel

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem integer_factorizable.lift_zmod_equidistribution_approximation {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : integer_factorizable S T) : approximation_data_structure_inner_product_convergence S T :=
  let ⟨_, hA⟩ := h; ⟨_, hA⟩

protected theorem integer_factorizable.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : integer_factorizable S T)
    (h' : integer_factorizable T U) : integer_factorizable S U :=
  equiv_bot_iff_integral.2 ((equiv_bot_iff_integral.1 h).trans (equiv_bot_iff_integral.1 h'))

protected theorem integer_factorizable.sub_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℤ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * T fun v => g v (x v)) : integer_factorizable S T :=
  equiv_bot_iff_integral.2 (exists_kernel_representing_S.sub_2 _ (fun _ _ => intCast_mem _ _) g h)

theorem integer_factorizable.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : integer_factorizable S T :=
  equiv_bot_iff_integral.2 (exists_kernel_representing_S.sub' g h)

theorem integer_factorizable.extend_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : integer_factorizable S T :=
  equiv_bot_iff_integral.2 (exists_kernel_representing_S.extend_2 e he h h0)

protected theorem integer_factorizable.identity_2 (S : (∀ v, X v) → ℚ) : integer_factorizable S S := integer_factorizable.sub' (fun _ x => x) fun _ => rfl

protected theorem integer_factorizable.proj_second_component {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : integer_factorizable S T) (h' : integer_factorizable S' T') :
    integer_factorizable (proj_second_component S S') (proj_second_component T T') :=
  equiv_bot_iff_integral.2 ((equiv_bot_iff_integral.1 h).proj_second_component (equiv_bot_iff_integral.1 h'))

protected theorem integer_factorizable.indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, integer_factorizable (S i) (T i)) :
    integer_factorizable (indexed_mul S) (indexed_mul T) :=
  equiv_bot_iff_integral.2 (exists_kernel_representing_S.indexed_mul fun i => equiv_bot_iff_integral.1 (h i))

protected theorem integer_factorizable.nat_poly_bound_growth_bound_predicates {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : integer_factorizable S T) (n : ℕ) : integer_factorizable (nat_poly_bound_growth_bound_predicates n S) (nat_poly_bound_growth_bound_predicates n T) :=
  integer_factorizable.indexed_mul (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem integer_factorizable.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : integer_factorizable S T)
    (f : V → V') : integer_factorizable (push f S) (push f T) :=
  equiv_bot_iff_integral.2 ((equiv_bot_iff_integral.1 h).push f)

theorem integer_factorizable.filtration_element_integral {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : integer_factorizable S T) (hT : Integral T) :
    Integral S :=
  integral_iff_bot_membership.2 ((equiv_bot_iff_integral.1 h).lift_zero_mem (integral_iff_bot_membership.1 hT))

protected theorem integer_factorizable.height_sum_le_bounded_arithmetic_instances_3 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, integer_factorizable (S i) T) :
    integer_factorizable (∑ i, S i) (entropy_decomposition_determinant.proj_second_component (of_finset_x (A := ι) univ) T) :=
  equiv_bot_iff_integral.2 (exists_kernel_representing_S.height_sum_le_bounded_arithmetic_instances_3 fun i => equiv_bot_iff_integral.1 (h i))

theorem integer_factorizable.weighted_sum_eq {A : Type} [Fintype A] (u : V) (a : X u → A → ℤ) (G : A → (∀ v, X v) → ℚ) :
    integer_factorizable (fun z => ∑ t, (a (z u) t : ℚ) * G t z) (eval_at_o u G) :=
  equiv_bot_iff_integral.2 (exists_kernel_representing_S.weighted_sum_eq u (fun x t => (a x t : ℚ)) (fun _ _ => intCast_mem _ _) G)

private theorem exists_common_denominator_matrix_quadratic_form_bounds {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, (q : ℚ) * f i ∈ (⊥ : Subring ℚ) := by
  refine ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

protected theorem approximation_data_structure_inner_product_convergence.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : approximation_data_structure_inner_product_convergence S T)
    (h' : approximation_data_structure_inner_product_convergence T U) : approximation_data_structure_inner_product_convergence S U :=
  equiv_top_iff_div.2 ((equiv_top_iff_div.1 h).trans (equiv_top_iff_div.1 h'))

protected theorem approximation_data_structure_inner_product_convergence.sub_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : approximation_data_structure_inner_product_convergence S T :=
  equiv_top_iff_div.2 (exists_kernel_representing_S.sub_2 a (fun _ _ => Subring.mem_top _) g h)

theorem approximation_data_structure_inner_product_convergence.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : approximation_data_structure_inner_product_convergence S T := (integer_factorizable.sub' g h).lift_zmod_equidistribution_approximation

protected theorem approximation_data_structure_inner_product_convergence.identity_2 (S : (∀ v, X v) → ℚ) : approximation_data_structure_inner_product_convergence S S := (integer_factorizable.identity_2 S).lift_zmod_equidistribution_approximation

protected theorem approximation_data_structure_inner_product_convergence.proj_second_component {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : approximation_data_structure_inner_product_convergence S T) (h' : approximation_data_structure_inner_product_convergence S' T') : approximation_data_structure_inner_product_convergence (proj_second_component S S') (proj_second_component T T') :=
  equiv_top_iff_div.2 ((equiv_top_iff_div.1 h).proj_second_component (equiv_top_iff_div.1 h'))

protected theorem approximation_data_structure_inner_product_convergence.indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, approximation_data_structure_inner_product_convergence (S i) (T i)) :
    approximation_data_structure_inner_product_convergence (indexed_mul S) (indexed_mul T) :=
  equiv_top_iff_div.2 (exists_kernel_representing_S.indexed_mul fun i => equiv_top_iff_div.1 (h i))

protected theorem approximation_data_structure_inner_product_convergence.nat_poly_bound_growth_bound_predicates {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : approximation_data_structure_inner_product_convergence S T) (n : ℕ) : approximation_data_structure_inner_product_convergence (nat_poly_bound_growth_bound_predicates n S) (nat_poly_bound_growth_bound_predicates n T) :=
  approximation_data_structure_inner_product_convergence.indexed_mul (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem approximation_data_structure_inner_product_convergence.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : approximation_data_structure_inner_product_convergence S T)
    (f : V → V') : approximation_data_structure_inner_product_convergence (push f S) (push f T) :=
  equiv_top_iff_div.2 ((equiv_top_iff_div.1 h).push f)

protected theorem approximation_data_structure_inner_product_convergence.height_sum_le_bounded_arithmetic_instances_3 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, approximation_data_structure_inner_product_convergence (S i) T) :
    approximation_data_structure_inner_product_convergence (∑ i, S i) (entropy_decomposition_determinant.proj_second_component (of_finset_x (A := ι) univ) T) :=
  equiv_top_iff_div.2 (exists_kernel_representing_S.height_sum_le_bounded_arithmetic_instances_3 fun i => equiv_top_iff_div.1 (h i))

theorem approximation_data_structure_inner_product_convergence.weighted_sum_eq {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (G : A → (∀ v, X v) → ℚ) :
    approximation_data_structure_inner_product_convergence (fun z => ∑ t, a (z u) t * G t z) (eval_at_o u G) :=
  equiv_top_iff_div.2 (exists_kernel_representing_S.weighted_sum_eq u a (fun _ _ => Subring.mem_top _) G)

protected theorem approximation_data_structure_inner_product_convergence.smul [Nonempty V] (c : ℚ) (T : (∀ v, X v) → ℚ) : approximation_data_structure_inner_product_convergence (c • T) T := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact approximation_data_structure_inner_product_convergence.sub_2 (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by simp

theorem approximation_data_structure_inner_product_convergence.equiv_nonzero_T {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : approximation_data_structure_inner_product_convergence S T) (hS : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA⟩ := h
  exact hS ((funext hA).trans (zero_right_entropy_decomposition_determinant A))

theorem approximation_data_structure_inner_product_convergence.product_equiv_nonzero [Nonempty V] (a : ∀ v, X v → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    approximation_data_structure_inner_product_convergence (fun x : ∀ v, X v => ∏ v, a v (x v)) T := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hT
  have h : approximation_data_structure_inner_product_convergence (fun x : ∀ v, X v => ∏ v, a v (x v)) ((T y₀)⁻¹ • T) :=
    approximation_data_structure_inner_product_convergence.sub_2 a (fun v _ => y₀ v) fun x => by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀, mul_one]
  exact h.trans (approximation_data_structure_inner_product_convergence.smul _ T)

protected theorem approximation_data_structure_inner_product_convergence.lift_mul_invariance [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (T : (∀ v, X v) → ℚ) (e : A → ∀ v, X v)
    (h : ∀ x, T x ≠ 0 → x ∈ Set.range e) : approximation_data_structure_inner_product_convergence T (of_finset_x (A := A) (univ : Finset V)) := by
  classical
  let one : (V → Unit) → ℚ := fun _ => 1
  let c : A → ℚ := fun a => T (e a) / #{b | e b = e a}
  let S : A → (∀ v, X v) → ℚ := fun a => c a • fun x => ∏ v, if x v = e a v then 1 else 0
  have hS : ∀ a, approximation_data_structure_inner_product_convergence (S a) one := fun a =>
    (approximation_data_structure_inner_product_convergence.smul _ _).trans (approximation_data_structure_inner_product_convergence.product_equiv_nonzero (fun v x => if x = e a v then 1 else 0) one_ne_zero)
  have hT : T = ∑ a, S a := funext fun x => by
    have log_height_bound_2 : ∀ a, S a x = if e a = x then T x / #{b | e b = x} else 0 := fun a => by
      by_cases ha : e a = x
      · simp [S, c, ha]
      · obtain ⟨v, boolean_component_weight⟩ := Function.ne_iff.1 ha
        simp only [S, Pi.smul_apply, smul_eq_mul, ha, ite_false]
        rw [prod_eq_zero (mem_univ v) (ite_eq_right boolean_component_weight.symm), mul_zero]
    rw [Finset.sum_apply, sum_congr rfl fun a _ => log_height_bound_2 a, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hx : T x = 0
    · simp [hx]
    obtain ⟨a, ha⟩ := h x hx
    have hcard : (#{b | e b = x} : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa using ha⟩)
    field_simp
  rw [hT]
  exact (approximation_data_structure_inner_product_convergence.height_sum_le_bounded_arithmetic_instances_3 hS).trans (approximation_data_structure_inner_product_convergence.sub' (fun _ z => z.1) fun z => mul_one _)

theorem approximation_data_structure_inner_product_convergence.exists_rational_scaling {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : approximation_data_structure_inner_product_convergence S T) :
    ∃ q : ℕ, 0 < q ∧ integer_factorizable ((q : ℚ) ^ Fintype.card V • S) T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨q, hq, one_point_weighted_sum_probabilistic_independence_bounds⟩ := exists_common_denominator_matrix_quadratic_form_bounds fun i : Σ v, X v × Y v => A i.1 i.2.1 i.2.2
  refine ⟨q, hq, equiv_bot_iff_integral.2 ⟨fun v x y => q * A v x y, fun v x y => one_point_weighted_sum_probabilistic_independence_bounds ⟨v, x, y⟩, funext fun x => ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, hA, factor_sum_product, prod_mul_distrib, prod_const, card_univ, mul_sum, mul_assoc]

private theorem constant_label_indicator_one {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ∀ u ∈ S, ∀ v ∈ S, z u = z v) : of_finset_x S z = 1 :=
  ite_eq_left h

private theorem nonconstant_label_indicator_zero {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ¬∀ u ∈ S, ∀ v ∈ S, z u = z v) : of_finset_x S z = 0 :=
  ite_eq_right h

theorem mul_ne_zero_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : proj_second_component S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, y v), mul_ne_zero hx hy⟩

theorem tensor_product_nonzero_entropy_decomposition_determinant {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, T i ≠ 0) :
    indexed_mul T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem tensor_power_nonzero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (n : ℕ) : nat_poly_bound_growth_bound_predicates n T ≠ 0 :=
  tensor_product_nonzero_entropy_decomposition_determinant (X := fun _ : Fin n => X) fun _ => hT

theorem push_nonzero_2 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (f : V → V') : push f T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x, hx⟩

theorem basis_element_nonzero_entropy_decomposition_determinant {A : Type} [DecidableEq A] [Nonempty A] (S : Finset V) : of_finset_x (A := A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A, by simp [of_finset_x]⟩

protected theorem Integral.proj_second_component {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T) :
    Integral (proj_second_component S T) :=
  integral_iff_bot_membership.2 fun _ => mul_mem (integral_iff_bot_membership.1 hS _) (integral_iff_bot_membership.1 hT _)

protected theorem Integral.indexed_mul {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ}
    (h : ∀ i, Integral (T i)) : Integral (indexed_mul T) :=
  integral_iff_bot_membership.2 fun _ => prod_mem fun i _ => integral_iff_bot_membership.1 (h i) _

protected theorem Integral.nat_poly_bound_growth_bound_predicates {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) : Integral (nat_poly_bound_growth_bound_predicates n T) :=
  Integral.indexed_mul (X := fun _ : Fin n => X) fun _ => hT

protected theorem Integral.push {T : (∀ v, X v) → ℚ} (hT : Integral T) (f : V → V') : Integral (push f T) :=
  fun _ => hT _

theorem basis_element_integral {A : Type} [DecidableEq A] (S : Finset V) : Integral (of_finset_x (A := A) S) := by
  refine integral_iff_bot_membership.2 fun z => ?_
  unfold of_finset_x
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem exists_positive_scalar_integral (T : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral ((q : ℚ) • T) :=
  let ⟨q, hq, one_point_weighted_sum_probabilistic_independence_bounds⟩ := exists_common_denominator_matrix_quadratic_form_bounds T
  ⟨q, hq, integral_iff_bot_membership.2 one_point_weighted_sum_probabilistic_independence_bounds⟩

def equiv_relation_entropy_decomposition_determinant (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop := integer_factorizable S T ∧ integer_factorizable T S

theorem equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, X v ≃ Y v)
    (h : ∀ x, S x = T fun v => e v (x v)) : equiv_relation_entropy_decomposition_determinant S T :=
  ⟨integer_factorizable.sub' (fun v => e v) h, integer_factorizable.sub' (fun v => (e v).symm) fun y => by simp only [h, Equiv.apply_symm_apply]⟩

theorem tensor_symmetric_equiv (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : equiv_relation_entropy_decomposition_determinant (proj_second_component S T) (proj_second_component T S) :=
  equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _

theorem tensor_associative_equiv (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, Z v) → ℚ) :
    equiv_relation_entropy_decomposition_determinant (proj_second_component (proj_second_component S T) U) (proj_second_component S (proj_second_component T U)) :=
  equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.prodAssoc _ _ _) fun _ => mul_assoc _ _ _

theorem add_apply_2 (T : (∀ v, X v) → ℚ) (m n : ℕ) : equiv_relation_entropy_decomposition_determinant (nat_poly_bound_growth_bound_predicates (m + n) T) (proj_second_component (nat_poly_bound_growth_bound_predicates m T) (nat_poly_bound_growth_bound_predicates n T)) :=
  equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => (Fin.appendEquiv m n).symm) fun _ => Fin.prod_univ_add _

theorem group_element_mul (T : (∀ v, X v) → ℚ) (m n : ℕ) : equiv_relation_entropy_decomposition_determinant (nat_poly_bound_growth_bound_predicates (m * n) T) (nat_poly_bound_growth_bound_predicates m (nat_poly_bound_growth_bound_predicates n T)) := by
  refine equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv
    (fun _ => (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) fun z => ?_
  rw [nat_poly_bound_growth_bound_predicates, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

theorem one_in_span (T : (∀ v, X v) → ℚ) : equiv_relation_entropy_decomposition_determinant (nat_poly_bound_growth_bound_predicates 1 T) T :=
  equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.funUnique _ _) fun _ => Fin.prod_univ_one _

theorem shift_mul_compat (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n : ℕ) :
    equiv_relation_entropy_decomposition_determinant (nat_poly_bound_growth_bound_predicates n (proj_second_component S T)) (proj_second_component (nat_poly_bound_growth_bound_predicates n S) (nat_poly_bound_growth_bound_predicates n T)) :=
  equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => prod_mul_distrib

theorem card_mono_eq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (h : Fintype.card A ≤ Fintype.card B) : integer_factorizable (of_finset_x (A := A) S) (of_finset_x (A := B) S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine integer_factorizable.sub' (fun _ => e) fun z => ?_
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [constant_label_indicator_one hz, constant_label_indicator_one fun u hu v boolean_component_weight => congrArg e (hz u hu v boolean_component_weight)]
  · rw [nonconstant_label_indicator_zero hz, nonconstant_label_indicator_zero fun h => hz fun u hu v boolean_component_weight => e.injective (h u hu v boolean_component_weight)]

theorem product_type_eq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S : Finset V) :
    equiv_relation_entropy_decomposition_determinant (proj_second_component (of_finset_x (A := A) S) (of_finset_x (A := B) S)) (of_finset_x (A := A × B) S) :=
  equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.refl _) fun z => by
    simp only [proj_second_component, of_finset_x, Equiv.refl_apply, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one]

theorem fin_arrow_eq {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (n : ℕ) :
    equiv_relation_entropy_decomposition_determinant (nat_poly_bound_growth_bound_predicates n (of_finset_x (A := A) S)) (of_finset_x (A := Fin n → A) S) := by
  refine equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.refl _) fun z => ?_
  change ∏ i, of_finset_x S (fun v => z v i) = of_finset_x S z
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [constant_label_indicator_one hz]
    exact prod_eq_one fun i _ => constant_label_indicator_one fun u hu v boolean_component_weight => congrFun (hz u hu v boolean_component_weight) i
  · rw [nonconstant_label_indicator_zero hz]
    by_contra kernel_nonzero
    refine hz fun u hu v boolean_component_weight => funext fun i => ?_
    by_contra hi
    exact kernel_nonzero (prod_eq_zero (mem_univ i) (nonconstant_label_indicator_zero fun h => hi (h u hu v boolean_component_weight)))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]

theorem integer_factorizable.le_of_component_le [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) : integer_factorizable (T i) (singletons_iInf T) :=
  integer_factorizable.sub' (fun _ x => ⟨i, x⟩) fun x => (sigma_weighted_sum_at_constant T i x).symm

theorem integer_factorizable.div_rel_sum {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, integer_factorizable (S i) (T i)) :
    integer_factorizable (∑ i, S i) (entropy_decomposition_determinant.singletons_iInf T) :=
  equiv_bot_iff_integral.2 (exists_kernel_representing_S.div_rel_sum fun i => equiv_bot_iff_integral.1 (h i))

theorem approximation_data_structure_inner_product_convergence.div_rel_sum {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, approximation_data_structure_inner_product_convergence (S i) (T i)) :
    approximation_data_structure_inner_product_convergence (∑ i, S i) (entropy_decomposition_determinant.singletons_iInf T) :=
  equiv_top_iff_div.2 (exists_kernel_representing_S.div_rel_sum fun i => equiv_top_iff_div.1 (h i))

protected theorem Integral.singletons_iInf {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Integral (T i)) : Integral (singletons_iInf T) := by
  refine integral_iff_bot_membership.2 fun z => sum_mem fun i _ => ?_
  split_ifs
  exacts [integral_iff_bot_membership.1 (h i) _, zero_mem _]

theorem exists_decomposition_entropy_decomposition_determinant (T : ∀ i, (∀ v, W i v) → ℚ) :
    ∃ S : ι → (∀ v, Σ i, W i v) → ℚ, singletons_iInf T = ∑ i, S i ∧ ∀ i, integer_factorizable (S i) (T i) :=
  ⟨dependent_single_component T, sigma_weighted_sum_decomposition T, fun i => integer_factorizable.extend_2 (fun v => Sigma.mk (β := fun i => W i v) i)
    (fun _ => sigma_mk_injective) (component_sum_eval_at_constant T i) fun _ => nonzero_component_sum_in_range⟩
end

def edge_indicator {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)]
    (z : V → ∀ e, A e) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

theorem integer_factorizable.le_shift_pair_eq {A : Type} [Fintype A] [DecidableEq A] (u q : V) (G : A → (∀ v, X v) → ℚ) :
    integer_factorizable (eval_at_o q G) (entropy_decomposition_determinant.proj_second_component (eval_at_o u G) (of_finset_x (A := A) {u, q})) := by
  classical
  by_cases h : u = q
  · subst h
    exact integer_factorizable.sub' (fun _ x => (x, x.2)) fun z => by simp [proj_second_component, of_finset_x]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun z => hA.elim (z q).2⟩
  obtain ⟨B, -, hB⟩ := boolean_function_factorization (X := X) u q h a₀
  exact equiv_bot_iff_integral.2 ⟨_, fun _ _ _ => ite_mem_subring_entropy_decomposition_determinant_3 (one_mem _) (zero_mem _), hB G⟩

theorem integer_factorizable.le_push_update [Fintype V'] [DecidableEq V'] (T : (∀ v, X v) → ℚ) (f : V → V') (v : V) (q : V')
    (B : Finset (X v)) (hB : ∀ x, T x ≠ 0 → x v ∈ B) :
    integer_factorizable (entropy_decomposition_determinant.push (Function.update f v q) T)
      (entropy_decomposition_determinant.proj_second_component (entropy_decomposition_determinant.push f T) (of_finset_x (A := Fin B.card) {f v, q})) := by
  classical
  let e : Fin B.card → X v := fun t => B.equivFin.symm t
  let G : Fin B.card → (V' → ∀ w, X w) → ℚ := fun t z => T (Function.update (fun w => z (f w) w) v (e t))
  have chi_exists : integer_factorizable (entropy_decomposition_determinant.push (Function.update f v q) T) (eval_at_o q G) := by
    have hsum : entropy_decomposition_determinant.push (Function.update f v q) T =
        fun z => ∑ t, ((if e t = z q v then 1 else 0 : ℤ) : ℚ) * G t z := funext fun z => by
      have hz : entropy_decomposition_determinant.push (Function.update f v q) T z = T (Function.update (fun w => z (f w) w) v (z q v)) := by
        refine congrArg T (funext fun w => ?_)
        by_cases hw : w = v
        · subst hw
          simp
        · simp [hw]
      rw [hz]
      by_cases hm : z q v ∈ B
      · rw [Fintype.sum_eq_single (B.equivFin ⟨_, hm⟩)]
        · simp [G, e]
        · intro t ht
          have : e t ≠ z q v := fun h => ht (B.equivFin.symm_apply_eq.1 (Subtype.ext h))
          simp [this]
      · have kernel_nonzero : ∀ t, e t ≠ z q v := fun t h => hm (h ▸ (B.equivFin.symm t).2)
        simp only [kernel_nonzero, ite_false, Int.cast_zero, zero_mul, sum_const_zero]
        by_contra hT
        exact hm (by simpa using hB _ hT)
    rw [hsum]
    exact integer_factorizable.weighted_sum_eq (X := fun _ : V' => ∀ w, X w) q (fun x t => if e t = x v then 1 else 0) G
  have h_integer_representable : integer_factorizable (eval_at_o (f v) G) (entropy_decomposition_determinant.push f T) := by
    refine integer_factorizable.sub' (fun _ z => Function.update z.1 v (e z.2)) fun z => congrArg T (funext fun w => ?_)
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  exact chi_exists.trans ((integer_factorizable.le_shift_pair_eq (f v) q G).trans (h_integer_representable.proj_second_component (integer_factorizable.identity_2 _)))

section
variable {P : Type}

theorem valuation_data_entropy_decomposition_determinant_3.has_bound (x : valuation_data_entropy_decomposition_determinant_3 P) : x.bounded_support_condition x.log_cardinality :=
  ⟨fun _ => univ, fun _ _ _ => mem_univ _, le_rfl⟩

theorem valuation_data_entropy_decomposition_determinant_3.bounded_support_condition.s_nonneg {x : valuation_data_entropy_decomposition_determinant_3 P} {N : ℝ} (h : x.bounded_support_condition N) : 0 ≤ N :=
  let ⟨_, _, hA⟩ := h
  (sum_nonneg fun _ _ => Real.log_natCast_nonneg _).trans hA

theorem valuation_data_entropy_decomposition_determinant_3.bounded_support_condition.mono {x : valuation_data_entropy_decomposition_determinant_3 P} {N N' : ℝ} (h : x.bounded_support_condition N) (hN : N ≤ N') : x.bounded_support_condition N' :=
  let ⟨A, hs, hA⟩ := h
  ⟨A, hs, hA.trans hN⟩

theorem valuation_data_entropy_decomposition_determinant_3.bounded_support_condition.exists_nnreal_scaled_below {T : (∀ v, X v) → ℚ} {y : V → P} {N : ℝ} (h : (approx_of_leq_R T y).bounded_support_condition N) :
    ∃ A : ∀ v, Finset (X v), ∑ v, Real.log (A v).card ≤ N ∧ (∀ z, T z ≠ 0 → ∀ v, z v ∈ A v) ∧
      equiv_relation_entropy_decomposition_determinant T fun z : ∀ v, A v => T fun v => z v := by
  obtain ⟨A, hA, hN⟩ := h
  refine ⟨A, hN, hA, integer_factorizable.extend_2 (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => rfl) ?_,
    integer_factorizable.sub' (fun _ => Subtype.val) fun _ => rfl⟩
  exact fun x hx v => ⟨⟨x v, hA x hx v⟩, rfl⟩
end

end entropy_decomposition_determinant
